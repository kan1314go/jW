# Author: K仔
import base64, gzip, re, hashlib, json, math, os, socket, ssl, struct
import select, sys, tempfile, threading, time, urllib.error, urllib.parse, urllib.request
from collections import OrderedDict
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

try:
    from base.spider import Spider as BaseSpider
except Exception:
    class BaseSpider(object):
        pass

# --- crypto shim: pycryptodome, then cryptography, then pure python AES-GCM ---
try:
    from Crypto.Cipher import AES as _PcAES, DES3 as _PcDES3
except Exception:
    _PcAES = None
    _PcDES3 = None

def _des3_ecb_decrypt(key, data):
    if _PcDES3 is not None:
        k = key
        if len(k) == 8:
            k = k * 3
        elif len(k) == 16:
            k = k + k[:8]
        try:
            return _PcDES3.new(k, _PcDES3.MODE_ECB).decrypt(data)
        except ValueError:
            from Crypto.Cipher import DES as _PcDES
            k1, k2, k3 = k[:8], k[8:16], k[16:24]
            step = _PcDES.new(k3, _PcDES.MODE_ECB).decrypt(data)
            step = _PcDES.new(k2, _PcDES.MODE_ECB).encrypt(step)
            return _PcDES.new(k1, _PcDES.MODE_ECB).decrypt(step)
    try:
        from cryptography.hazmat.primitives.ciphers import Cipher, modes
        try:
            from cryptography.hazmat.decrepit.ciphers.algorithms import TripleDES
        except Exception:
            from cryptography.hazmat.primitives.ciphers.algorithms import TripleDES
        d = Cipher(TripleDES(key), modes.ECB()).decryptor()
        return d.update(data) + d.finalize()
    except Exception:
        raise RuntimeError("no 3DES backend (need pycryptodome or cryptography)")

def _aes_gcm_encrypt(key, iv, raw):
    if _PcAES is not None:
        c = _PcAES.new(key, _PcAES.MODE_GCM, nonce=iv)
        ct, tag = c.encrypt_and_digest(raw)
        return ct + tag
    try:
        from cryptography.hazmat.primitives.ciphers.aead import AESGCM
        return AESGCM(key).encrypt(iv, raw, None)
    except Exception:
        return _pure_aes_gcm(key, iv, raw, True)

def _aes_gcm_decrypt(key, iv, data):
    if _PcAES is not None:
        c = _PcAES.new(key, _PcAES.MODE_GCM, nonce=iv)
        return c.decrypt_and_verify(data[:-16], data[-16:])
    try:
        from cryptography.hazmat.primitives.ciphers.aead import AESGCM
        return AESGCM(key).decrypt(iv, data, None)
    except Exception:
        return _pure_aes_gcm(key, iv, data, False)

# pure python AES (encrypt block only) + GCM, fallback when no crypto lib
def _gf_mul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a = ((a << 1) ^ 0x11b) & 0xff if a & 0x80 else a << 1
        b >>= 1
    return r

_SBOX = []
for _i in range(256):
    _inv = 0
    if _i:
        _inv = 1
        for _ in range(254):
            _inv = _gf_mul(_inv, _i)
    _s = _inv
    for _sh in (1, 2, 3, 4):
        _s ^= ((_inv << _sh) | (_inv >> (8 - _sh))) & 0xff
    _SBOX.append((_s ^ 0x63) & 0xff)
_RCON = [1, 2, 4, 8, 16, 32, 64, 128, 27, 54, 108, 216, 171, 77]

def _aes_key_expand(key):
    nk = len(key) // 4
    nr = nk + 6
    w = [list(key[i * 4:i * 4 + 4]) for i in range(nk)]
    for i in range(nk, 4 * (nr + 1)):
        t = list(w[i - 1])
        if i % nk == 0:
            t = [_SBOX[t[1]] ^ _RCON[i // nk - 1], _SBOX[t[2]], _SBOX[t[3]], _SBOX[t[0]]]
        elif nk > 6 and i % nk == 4:
            t = [_SBOX[x] for x in t]
        w.append([w[i - nk][j] ^ t[j] for j in range(4)])
    return w, nr

def _aes_encrypt_block(w, nr, block):
    s = [block[i] ^ w[i // 4][i % 4] for i in range(16)]
    for rnd in range(1, nr + 1):
        s = [_SBOX[x] for x in s]
        s = [s[((i // 4 + i % 4) % 4) * 4 + i % 4] for i in range(16)]
        if rnd < nr:
            out = [0] * 16
            for c in range(4):
                a = s[c * 4:c * 4 + 4]
                out[c * 4 + 0] = _gf_mul(a[0], 2) ^ _gf_mul(a[1], 3) ^ a[2] ^ a[3]
                out[c * 4 + 1] = a[0] ^ _gf_mul(a[1], 2) ^ _gf_mul(a[2], 3) ^ a[3]
                out[c * 4 + 2] = a[0] ^ a[1] ^ _gf_mul(a[2], 2) ^ _gf_mul(a[3], 3)
                out[c * 4 + 3] = _gf_mul(a[0], 3) ^ a[1] ^ a[2] ^ _gf_mul(a[3], 2)
            s = out
        s = [s[i] ^ w[rnd * 4 + i // 4][i % 4] for i in range(16)]
    return bytes(s)

def _ghash(h, data):
    def mul(x, y):
        z = 0
        v = y
        for i in range(128):
            if (x >> (127 - i)) & 1:
                z ^= v
            if v & 1:
                v = (v >> 1) ^ (0xe1 << 120)
            else:
                v >>= 1
        return z
    y = 0
    for i in range(0, len(data), 16):
        blk = data[i:i + 16]
        blk = blk + b"\x00" * (16 - len(blk))
        y = mul(y ^ int.from_bytes(blk, "big"), h)
    return y

def _pure_aes_gcm(key, iv, data, encrypt):
    w, nr = _aes_key_expand(key)
    h = int.from_bytes(_aes_encrypt_block(w, nr, b"\x00" * 16), "big")
    if len(iv) == 12:
        j0 = iv + b"\x00\x00\x00\x01"
    else:
        pad = iv + b"\x00" * ((16 - len(iv) % 16) % 16)
        lens = (0).to_bytes(8, "big") + (len(iv) * 8).to_bytes(8, "big")
        j0 = _ghash(h, pad + lens).to_bytes(16, "big")
    if encrypt:
        plain, tag_in = data, None
    else:
        plain, tag_in = data[:-16], data[-16:]
    out = bytearray()
    ctr = int.from_bytes(j0, "big")
    for i in range(0, len(plain), 16):
        ctr = (ctr & ~0xffffffff) | ((ctr + 1) & 0xffffffff)
        ks = _aes_encrypt_block(w, nr, ctr.to_bytes(16, "big"))
        chunk = plain[i:i + 16]
        out.extend(chunk[j] ^ ks[j] for j in range(len(chunk)))
    ct = bytes(out) if encrypt else plain
    pad = ct + b"\x00" * ((16 - len(ct) % 16) % 16)
    lens = (0).to_bytes(8, "big") + (len(ct) * 8).to_bytes(8, "big")
    s = _ghash(h, pad + lens)
    tag = bytes(a ^ b for a, b in zip(s.to_bytes(16, "big"), _aes_encrypt_block(w, nr, j0)))
    if encrypt:
        return ct + tag
    if tag != tag_in:
        raise RuntimeError("gcm tag mismatch")
    return bytes(out)


class _Self(object):
    def __getattr__(self, k):
        return globals()[k]
A = _Self()
V = _Self()

# ===================== embedded hsj_auth =====================
"""hsj_auth.py - libhsjtv.so NativeAuth reimplementation (from static + unicorn RE)

Verified against libhsjtv.so in Unicorn (see hsj_auth_verify.py).
"""
import hashlib, hmac

KEY = b"huasj:fongmi:auth:v1:20260707:ndk"
KEY_VERSION = "hsj-auth-v1"
BROKER_KEY_VERSION = "hsj-auth-v1.vstc-broker-v1"
DEFAULT_BASE_URL = "https://api.huashijie.tv/api.php/fongmi"
DOMAIN_URL = "https://github.com/lintdd9/SecuritySkills/raw/refs/heads/main/domain.ini"
BROKER_BASE_URL = "https://api.huashijie.tv/vstc-broker"

_CACHE = {}
def _broker_key(domain: bytes) -> bytes:
    k = _CACHE.get(domain)
    if k is None:
        k = hmac.new(KEY, domain, hashlib.sha256).digest()
        _CACHE[domain] = k
    return k

def crypto_key() -> bytes:
    return hashlib.sha256(KEY + b":aes-gcm:v1").digest()

def sign_request(method, path, ts, nonce, body_sha256_hex) -> str:
    msg = b"\n".join([b"hsj-auth-v1", _b(method), _b(path), _b(ts), _b(nonce), _b(body_sha256_hex)])
    return hmac.new(KEY, msg, hashlib.sha256).hexdigest()

def verify_response(body_sha256_hex, ts, nonce, sig) -> bool:
    msg = b"\n".join([b"hsj-auth-v1", _b(ts), _b(nonce), _b(body_sha256_hex)])
    return hmac.compare_digest(hmac.new(KEY, msg, hashlib.sha256).hexdigest(), _s(sig))

def sign_broker_request(method, path, ts, nonce, body_sha256_hex) -> str:
    k = _broker_key(b"vstc-broker/request/v1")
    msg = b"\n".join([b"vstc-broker-request-v1", b"hsj-auth-v1.vstc-broker-v1", _b(method), _b(path), _b(ts), _b(nonce), _b(body_sha256_hex)])
    return hmac.new(k, msg, hashlib.sha256).hexdigest()

def verify_broker_response(payload_sha256_hex, issued_at, nonce, sig) -> bool:
    k = _broker_key(b"vstc-broker/response/v1")
    msg = b"\n".join([b"vstc-broker-response-v1", b"hsj-auth-v1.vstc-broker-v1", _b(issued_at), _b(nonce), _b(payload_sha256_hex)])
    return hmac.compare_digest(hmac.new(k, msg, hashlib.sha256).hexdigest(), _s(sig))

def _b(x): return x if isinstance(x, bytes) else str(x).encode()
def _s(x): return x if isinstance(x, str) else x.decode()

# ===================== embedded hsj_vstc =====================
# -*- coding: utf-8 -*-
"""Pure-Python HSJ/TVBus (VSTC) P2P data-plane protocol.

No helper APK, Frida, native worker, or adb port relay is used here.
"""
import base64, json, os, socket, struct, threading, time, zlib

DEFAULT_RX_XOR = 0x69
MAX_BLOCK_SIZE = 4 * 1024 * 1024


def b64ud(s):
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))


def des_decrypt(data, key):
    return _des3_ecb_decrypt(key, data)


def decode_brk(worker_cfg):
    """Return (startup_dict, brk_dict). BRK is DES-ECB(session_key) + zlib."""
    startup = json.loads(b64ud(worker_cfg["startup_b64"]).decode("utf-8"))
    key = bytes.fromhex(startup["identity"]["session_key"])
    ct = b64ud(worker_cfg["brk_b64"])
    plain = zlib.decompress(des_decrypt(ct, key))
    return startup, json.loads(plain.decode("utf-8"))


def xor_key_for_port(port):
    return sum(int(port).to_bytes(4, "big")) & 0xFF


def pack_frame(body, tx_key):
    body = bytes(body)
    if len(body) + 2 > 0xFFFF:
        raise ValueError("peer frame exceeds 16-bit wire length")
    wire = bytes(v ^ tx_key for v in body)
    return struct.pack(">H", len(body) + 2) + wire


def recv_exact(sock, n):
    out = bytearray()
    while len(out) < n:
        chunk = sock.recv(n - len(out))
        if not chunk:
            raise EOFError("peer closed connection")
        out += chunk
    return bytes(out)


def recv_frame(sock, rx_key=DEFAULT_RX_XOR):
    h = recv_exact(sock, 2)
    n = struct.unpack(">H", h)[0]
    if n < 2 or n > 0xFFFF:
        raise ValueError("invalid peer frame length %d" % n)
    raw = recv_exact(sock, n - 2)
    return bytes(v ^ rx_key for v in raw)


def parse_peers_body(body):
    if len(body) < 12 or body[1] != 0x16:
        return []
    channel = struct.unpack(">I", body[2:6])[0]
    recs = []
    data = body[12:]
    for off in range(0, len(data) - 27, 28):
        r = data[off:off + 28]
        try:
            ext_ip = socket.inet_ntoa(r[8:12])
            int_ip = socket.inet_ntoa(r[14:18])
            sn_ip = socket.inet_ntoa(r[22:26])
        except OSError:
            continue
        recs.append({
            "peer_id": r[:8].hex(),
            "external_ip": ext_ip,
            "external_port": int.from_bytes(r[12:14], "big"),
            "internal_ip": int_ip,
            "internal_port": int.from_bytes(r[18:20], "big"),
            "link_type": int.from_bytes(r[20:22], "big"),
            "sn_ip": sn_ip,
            "sn_port": int.from_bytes(r[26:28], "big"),
            "_channel": channel,
        })
    return recs


def _decode_map_v2(buf, capacity):
    codes = []
    for v in buf:
        codes.extend(((v >> 6) & 3, (v >> 4) & 3, (v >> 2) & 3, v & 3))
    if capacity and capacity > 0:
        codes = codes[:capacity]
    return codes


def _decode_map_v1(buf, capacity):
    codes = []
    for v in buf:
        for bit in range(8):
            codes.append(1 if (v >> bit) & 1 else 0)
    if capacity and capacity > 0:
        codes = codes[:capacity]
    return codes


def parse_block_info(body, capacity=0):
    if len(body) < 10 or body[1] != 0x29:
        raise ValueError("not PUT_BLOCK_INFO")
    ver = body[0]
    if ver == 2:
        if len(body) < 32:
            raise ValueError("short v2 block-info")
        return {
            "version": 2,
            "channel": int.from_bytes(body[2:6], "big"),
            "remote_start": int.from_bytes(body[6:10], "big"),
            "reserved": body[10:12].hex(),
            "f12": int.from_bytes(body[12:14], "big"),
            "stream_id": int.from_bytes(body[14:18], "big"),
            "f18": int.from_bytes(body[18:22], "big"),
            "stream_pos": int.from_bytes(body[22:26], "big"),
            "peer_tag": int.from_bytes(body[26:30], "big"),
            "port": int.from_bytes(body[30:32], "big"),
            "codes": _decode_map_v2(body[32:], capacity),
            "raw_map": body[32:],
        }
    if ver == 1:
        if len(body) < 8:
            raise ValueError("short v1 block-info")
        return {
            "version": 1,
            "channel": 0,
            "remote_start": int.from_bytes(body[2:6], "big"),
            "f12": 0,
            "stream_id": 0,
            "f18": 0,
            "stream_pos": 0,
            "peer_tag": 0,
            "port": 0,
            "codes": _decode_map_v1(body[8:], capacity),
            "raw_map": body[8:],
        }
    raise ValueError("unsupported block-info version %d" % ver)


def parse_stream_header(body):
    if len(body) < 28 or body[1] != 0x1D:
        raise ValueError("not PUT_STREAM_HEADER")
    return {
        "channel": 0,
        "field0": int.from_bytes(body[2:6], "big"),
        "stream_id": int.from_bytes(body[6:10], "big"),
        "field8": int.from_bytes(body[10:14], "big"),
        "block_size": int.from_bytes(body[14:18], "big"),
        "field16": int.from_bytes(body[18:20], "big"),
        "capacity": int.from_bytes(body[20:22], "big"),
        "block_start": int.from_bytes(body[22:26], "big"),
        "resource_header": body[26:].hex(),
    }


def build_connect_body(channel, identity):
    """Exact 52-byte CONNECT body used by NativeVstc."""
    b = bytearray(52)
    b[0:2] = b"\x01\x05"
    b[2:6] = int(channel).to_bytes(4, "big")
    b[6:14] = bytes.fromhex(identity["peer_id"])
    b[14:18] = bytes((10, 0, 2, 15))       # advertised local IPv4
    b[18:20] = (0xD099).to_bytes(2, "big")  # advertised local port
    b[20:24] = bytes((10, 0, 2, 15))       # advertised internal IPv4
    b[24:26] = (0xD099).to_bytes(2, "big")
    b[26:28] = (81).to_bytes(2, "big")      # link_type=81
    b[34:36] = b"\x02\x8b"                  # fixed protocol capability marker
    b[36:44] = bytes.fromhex(identity["user_id"])
    b[44] = 2                               # identity schema/version
    return bytes(b)


def build_get_peers_body(channel):
    return b"\x01\x16" + int(channel).to_bytes(4, "big") + b"\x00" * 6


def build_get_block_info_body():
    return b"\x01\x28"


def build_get_stream_header_body():
    return b"\x01\x1c"


def build_block_info_body(channel, ring_start, stream_id, peer_id, port, map_bytes,
                          f12=8, f18=0, stream_pos=0x2E):
    peer_id = peer_id if isinstance(peer_id, (bytes, bytearray)) else bytes.fromhex(peer_id)
    if map_bytes is None:
        map_bytes = b"\x00" * 28
    return (b"\x02\x29" + int(channel).to_bytes(4, "big") + int(ring_start).to_bytes(4, "big") +
            b"\x00\x00" + int(f12).to_bytes(2, "big") + int(stream_id).to_bytes(4, "big") +
            int(f18).to_bytes(4, "big") + int(stream_pos).to_bytes(4, "big") +
            bytes(peer_id[:4]) + int(port).to_bytes(2, "big") + bytes(map_bytes))


def build_get_block_body(base, ring_start, indices, bitmap_len=14):
    bm = bytearray(bitmap_len)
    for idx in indices:
        if idx < 0 or idx >= bitmap_len * 8:
            raise ValueError("block bitmap index out of range: %d" % idx)
        bm[idx >> 3] |= 1 << (idx & 7)
    return (b"\x01\x3c" + int(base).to_bytes(4, "big") +
            int(ring_start).to_bytes(4, "big") + bytes(bm))


def _is_private_ip(ip):
    try:
        a = [int(x) for x in ip.split(".")]
    except Exception:
        return True
    return (a[0] == 10 or (a[0] == 172 and 16 <= a[1] <= 31) or
            (a[0] == 192 and a[1] == 168) or a[0] in (0, 127))


class PeerSession(object):
    """One direct TCP connection to a TVBus peer."""

    def __init__(self, ip, port, channel, identity, peer_id="", timeout=6.0, log=None):
        self.ip = ip
        self.port = int(port)
        self.channel = int(channel)
        self.identity = identity
        self.expected_peer_id = peer_id or ""
        self.timeout = timeout
        self.log = log or (lambda *a, **k: None)
        self.sock = None
        self.tx_key = xor_key_for_port(self.port)
        self.rx_key = DEFAULT_RX_XOR
        self.accepted = False
        self.accepted_peer_id = ""
        self.stream = None
        self.block_info = None
        self.peers = []
        self.block_info_count = 0
        self._assemblies = {}
        self.completed = {}
        self.unavailable = set()
        self.last_rx = 0.0
        self.last_info = 0.0
        self.last_block_len = 0
        self.bytes_rx = 0
        self._cap_fp = None
        self._rxbuf = bytearray()

    def close(self):
        try:
            if self._cap_fp: self._cap_fp.close()
        except Exception: pass
        self._cap_fp = None
        self._rxbuf = bytearray()
        s, self.sock = self.sock, None
        if s:
            try:
                s.shutdown(socket.SHUT_RDWR)
            except Exception:
                pass
            try:
                s.close()
            except Exception:
                pass

    def connect(self):
        self.close()
        s = socket.create_connection((self.ip, self.port), timeout=self.timeout)
        s.settimeout(self.timeout)
        s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        self.sock = s
        cap = os.environ.get("HSJ_FRAME_CAPTURE")
        if cap:
            try: self._cap_fp = open(cap, "ab", buffering=0)
            except Exception: self._cap_fp = None
        self._send(build_connect_body(self.channel, self.identity))
        self._send(build_get_peers_body(self.channel))
        self._send(build_get_block_info_body())
        self._send(build_get_stream_header_body())
        self.last_rx = time.time()
        return self

    def _send(self, body):
        if not self.sock:
            raise ConnectionError("peer socket is closed")
        self.sock.sendall(pack_frame(body, self.tx_key))

    def recv_frame(self, timeout=None):
        """Return one XOR-decoded frame body, tolerating partial TCP reads.

        Bytes that arrive before the socket timeout fires are kept in
        ``self._rxbuf`` so a slow/fragmented frame can never desynchronise the
        stream (the old recv_exact() implementation discarded partial reads).
        """
        if not self.sock:
            raise ConnectionError("peer socket is closed")
        limit = self.timeout if timeout is None else timeout
        try:
            limit = float(limit)
        except Exception:
            limit = float(self.timeout)
        deadline = time.time() + max(0.0, limit)
        buf = self._rxbuf
        while True:
            if len(buf) >= 2:
                n = struct.unpack(">H", buf[:2])[0]
                if n < 2 or n > 0xFFFF:
                    raise ValueError("invalid peer frame length %d" % n)
                if len(buf) >= n:
                    frame = bytes(buf[:n])
                    del buf[:n]
                    if self._cap_fp:
                        try:
                            self._cap_fp.write(frame)
                        except Exception:
                            pass
                    body = bytes(val ^ self.rx_key for val in frame[2:])
                    self.last_rx = time.time()
                    self.bytes_rx += len(body)
                    return body
            remain = deadline - time.time()
            if remain <= 0:
                raise socket.timeout("timed out")
            self.sock.settimeout(remain)
            chunk = self.sock.recv(65536)
            if not chunk:
                raise EOFError("peer closed connection")
            buf += chunk

    def pump(self, timeout=1.0):
        """Read and process one frame. Returns type string or None on timeout."""
        try:
            body = self.recv_frame(timeout)
        except socket.timeout:
            return None
        if not body:
            return "empty"
        op = body[1] if len(body) > 1 else -1
        if op == 0x01:
            if len(body) == 18 and body[0] == 1:
                pid = body[-8:].hex()
                if self.accepted:
                    self.log("duplicate ACCEPT ignored peer_id=%s" % pid)
                    return "duplicate_accept"
                self.accepted = True
                self.accepted_peer_id = pid
                self.log("ACCEPT peer_id=%s" % self.accepted_peer_id)
                return "accept"
            return "bad_accept:%d" % len(body)
        if op == 0x16:
            recs = parse_peers_body(body)[:256]
            if recs:
                self.peers = recs
            self.log("PUT_PEERS count=%d" % len(recs))
            return "peers"
        if op == 0x1D:
            # Version-1 STREAM_HEADER is 28..~128 bytes.  Some peers also send a
            # large unrelated/extended 0x1d frame; never let it overwrite the
            # validated stream header.
            try:
                sh = parse_stream_header(body)
            except Exception:
                return "bad_stream"
            if (len(body) == 54 and body[0] == 1 and
                    0 < sh["capacity"] <= 1024 and sh["block_start"] != 0 and sh["stream_id"] != 0):
                self.stream = sh
                self.log("STREAM_HEADER capacity=%d block_start=0x%08x stream_id=0x%08x" %
                         (sh["capacity"], sh["block_start"], sh["stream_id"]))
                return "stream"
            return "stream_ext:%d:%02x" % (len(body), body[0] if body else 0)
        if op == 0x29:
            try:
                cap = self.stream["capacity"] if self.stream else 0
                bi = parse_block_info(body, cap)
                if cap:
                    rawlen = len(bi.get("raw_map") or b"")
                    want = (cap + 3) // 4 if bi.get("version") == 2 else (cap + 7) // 8
                    if rawlen != want:
                        self.log("inconsistent block-info map len=%d want=%d" % (rawlen, want))
                        return "bad_info_len"
                if bi.get("version") == 2 and bi.get("channel") not in (0, self.channel):
                    return "bad_info_channel"
            except Exception as e:
                self.log("bad block-info: %s" % e)
                return "bad_info"
            self.block_info = bi
            self.block_info_count += 1
            self.last_info = time.time()
            return "blockinfo"
        if op == 0x3D:
            return self._handle_put_block(body)
        if op == 0x3E:
            return self._handle_put_offset(body)
        return "other:%02x" % (op & 0xFF)

    def _complete_if_ready(self, bid):
        d = self._assemblies.get(bid)
        if not d or d.get("total") is None:
            return
        parts = d["parts"]
        if not parts:
            return
        total = d["total"]
        if sum(len(v) for v in parts.values()) < total:
            return
        pos = 0
        out = bytearray()
        for off in sorted(parts):
            if off != pos:
                return
            p = parts[off]
            out += p
            pos += len(p)
        if pos != total:
            return
        self.completed[bid] = bytes(out)
        self._assemblies.pop(bid, None)
        self.unavailable.discard(bid)

    def _handle_put_block(self, body):
        if len(body) < 11:
            return "short_put_block"
        bid = int.from_bytes(body[2:6], "big")
        total = int.from_bytes(body[6:10], "big")
        flag = body[10]
        if total == 0xFFFFFFFF:
            self.unavailable.add(bid)
            self._assemblies.pop(bid, None)
            return "block_unavailable:%08x" % bid
        if total == 0:
            # A zero-length PUT_BLOCK is a valid "empty" block (observed at
            # GOP boundaries from real peers): it contributes 0 bytes to the
            # stream but completes the request.  Treating it as an error made
            # every GOP boundary time out and resync.
            self._assemblies.pop(bid, None)
            self.completed[bid] = b""
            self.unavailable.discard(bid)
            return "block_complete:%08x" % bid
        if total < 0 or total > MAX_BLOCK_SIZE:
            return "block_bad_size:%08x:%d" % (bid, total)
        d = self._assemblies.setdefault(bid, {"total": total, "parts": {}, "flag": flag})
        if d.get("total") not in (None, total):
            self._assemblies.pop(bid, None)
            return "block_bad_total:%08x" % bid
        d["total"] = total
        self.last_block_len = total
        d["parts"][0] = body[11:]
        self._complete_if_ready(bid)
        if bid in self.completed:
            return "block_complete:%08x" % bid
        return "block_start:%08x:%d" % (bid, total)

    def _handle_put_offset(self, body):
        if len(body) < 10:
            return "short_put_offset"
        bid = int.from_bytes(body[2:6], "big")
        off = int.from_bytes(body[6:9], "big")
        d = self._assemblies.setdefault(bid, {"total": None, "parts": {}})
        d["parts"][off] = body[10:]
        self._complete_if_ready(bid)
        if bid in self.completed:
            return "block_complete:%08x" % bid
        return "block_offset:%08x:%d"

    def wait_ready(self, timeout=8.0, need_accept=True, need_stream=True, need_info=True):
        end = time.time() + timeout
        while time.time() < end:
            if ((not need_accept or self.accepted) and
                    (not need_stream or self.stream) and
                    (not need_info or self.block_info)):
                return True
            remain = max(0.05, min(1.0, end - time.time()))
            self.pump(remain)
        return False

    def send_local_info(self, ring_start):
        self.send_local_info_ex(ring_start, None, 0x2E)

    def send_local_info_ex(self, ring_start, map_bytes=None, stream_pos=0x2E):
        """Send our local ring state (PUT_BLOCK_INFO) to the peer.

        ``map_bytes`` is the 28-byte v2 map relative to ``ring_start`` telling
        the peer which blocks of our ring we already hold (0 = missing,
        1 = present, 3 = keyframe).  The native engine sends its real map;
        an all-zero map is accepted but a populated map matches its behaviour.
        """
        if not self.stream:
            return
        sid = self.stream.get("stream_id", 0)
        pid = self.accepted_peer_id or self.expected_peer_id
        if not pid:
            pid = "00000000"
        f18 = (int(self.last_block_len) << 8) & 0xFFFFFFFF
        if map_bytes is None:
            map_bytes = b"\x00" * 28
        body = build_block_info_body(self.channel, ring_start, sid, pid, self.port, bytes(map_bytes),
                                     f18=f18, stream_pos=stream_pos)
        self._send(body)

    def request_blocks(self, indices, ring_start=None):
        bi = self.block_info
        if not bi:
            raise RuntimeError("block-info is not available")
        base = bi["remote_start"]
        if ring_start is None:
            ring_start = base + min(indices) if indices else base
        self.send_local_info(ring_start)
        self._send(build_get_block_body(base, ring_start, indices))
        return base

    def available_indices(self, keyframes_first=False):
        if not self.block_info:
            return []
        codes = self.block_info.get("codes") or []
        out = []
        for i, code in enumerate(codes):
            present = (code & 1) != 0
            if keyframes_first and code != 3:
                continue
            if present:
                out.append(i)
        return out

    def keyframe_indices(self):
        if not self.block_info:
            return []
        return [i for i, c in enumerate(self.block_info.get("codes") or []) if c == 3]

    def pop_completed(self):
        items = sorted(self.completed.items())
        self.completed.clear()
        return items


def peer_rank(p):
    ip = p.get("external_ip") or p.get("internal_ip") or ""
    port = int(p.get("external_port") or 0)
    lt = int(p.get("link_type") or 0)
    priv = _is_private_ip(ip)
    # Public media/server nodes first. link_type 22/19/84 are the stable server routes.
    lt_rank = {22: 0, 19: 1, 84: 2, 80: 3, 81: 4, 96: 5, 0: 6}.get(lt, 7)
    port_bonus = 0 if port in (6533, 6001, 6201, 6101, 6002, 6102) else 1
    return (1 if priv else 0, lt_rank, port_bonus, ip, port)


def dedupe_peers(peers):
    seen = set()
    out = []
    for p in peers:
        ip = p.get("external_ip") or ""
        port = int(p.get("external_port") or 0)
        pid = p.get("peer_id") or ""
        # peer_id is regenerated per ACCEPT session on many servers; IP+port is the stable node identity.
        key = (ip, port)
        if not ip or not port or key in seen:
            continue
        seen.add(key)
        out.append(p)
    return out


def discover_peers(initial_peers, channel, identity, timeout=5.0, log=None):
    """Ask a scheduler-like peer for a fresh PUT_PEERS list."""
    log = log or (lambda *a, **k: None)
    for p in dedupe_peers(sorted(initial_peers, key=peer_rank)):
        if int(p.get("link_type") or 0) not in (19, 22, 84):
            continue
        ip = p.get("external_ip")
        port = int(p.get("external_port") or 0)
        try:
            s = PeerSession(ip, port, channel, identity, p.get("peer_id", ""), timeout=timeout, log=lambda *a: None)
            s.connect()
            end = time.time() + timeout
            while time.time() < end:
                if s.peers:
                    break
                st = s.pump(min(1.0, max(0.05, end - time.time())))
                if st in ("stream", "blockinfo"):
                    # A media peer may also return a peer list shortly; wait a little more.
                    pass
            s.close()
            if s.peers:
                log("peer discovery via %s:%d -> %d peers" % (ip, port, len(s.peers)))
                return s.peers
        except Exception as e:
            log("discovery peer %s:%d failed: %s" % (ip, port, e))
    return []

A = _Self()


BASE_URL = "https://huashijie.tv/api.php/fongmi"
BROKER_URL = "https://api.huashijie.tv/vstc-broker"
UA = "okhttp/4.12.0"
try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace", line_buffering=True)
except Exception:
    pass


_VERBOSE = [False]
def log(*a):
    if _VERBOSE[0]:
        print(time.strftime("[%H:%M:%S]"), *a, flush=True)


def b64u(b):
    return base64.urlsafe_b64encode(b).rstrip(b"=").decode("ascii")


def b64ud(s):
    return base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))


def atomic_json(path, obj):
    tmp = path + ".tmp.%d" % os.getpid()
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(obj, f, ensure_ascii=False, separators=(",", ":"))
    os.replace(tmp, path)


def load_json(path, default=None):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return default


class HttpResp(object):
    def __init__(self, status, body):
        self.status_code = status
        self.content = body
    @property
    def text(self):
        return self.content.decode("utf-8", "replace")
    def json(self):
        return json.loads(self.content.decode("utf-8"))


class HttpTransport(object):
    def __init__(self, mode="direct", timeout=25, adb_serial=None, verbose=False):
        self.mode = mode; self.timeout = timeout; self.verbose = verbose

    def post(self, url, headers, body, timeout=None):
        if isinstance(body, str): body = body.encode("utf-8")
        hdr = dict(headers); hdr.setdefault("User-Agent", UA)
        if "/vstc-broker" in url:
            hdr.setdefault("Accept-Encoding", "gzip")
        req = urllib.request.Request(url, data=body, headers=hdr, method="POST")
        ctx = ssl._create_unverified_context()
        try:
            with urllib.request.urlopen(req, timeout=timeout or self.timeout, context=ctx) as r:
                chunks = []
                while True:
                    c = r.read(65536)
                    if not c: break
                    chunks.append(c)
                data = b"".join(chunks)
                if r.headers.get("Content-Encoding") == "gzip":
                    import gzip as _gz
                    data = _gz.decompress(data)
                return HttpResp(r.status, data)
        except urllib.error.HTTPError as e:
            return HttpResp(e.code, e.read() or b"")
        except Exception as e:
            partial = getattr(e, "partial", None)
            if partial:
                if hdr.get("Accept-Encoding") == "gzip" and partial[:2] == b"\x1f\x8b":
                    import gzip as _gz
                    try: partial = _gz.decompress(partial)
                    except Exception: pass
                return HttpResp(200, partial)
            raise


def enc_form(form):
    raw = urllib.parse.urlencode(form).encode("utf-8")
    iv = os.urandom(12)
    ct = _aes_gcm_encrypt(A.crypto_key(), iv, raw)
    return ("enc=1&alg=AES-256-GCM&kid=" + A.KEY_VERSION + "&iv=" + b64u(iv) + "&data=" + b64u(ct)).encode("utf-8")


def caps_json():
    return {"abis": ["arm64-v8a"], "snapshot_schema": 1, "worker_api": 2,
            "peer_blob_formats": ["brk-zlib-des-v1"], "requested_peer_count": 5,
            "app_version": "1.1.3", "version_code": 113, "package_name": "huasj.mobile.com",
            "client_mode": "mobile", "native_library": "hsjtv", "native_lease_renewal_v1": True}

class Controller(object):
    def __init__(self, state_dir, transport, verbose=False):
        self.dir = state_dir; os.makedirs(self.dir, exist_ok=True)
        self.t = transport; self.verbose = verbose
        self.sess_path = os.path.join(self.dir, "hsj_gw_session.json")
        self.snap_path = os.path.join(self.dir, "hsj_gw_snapshot.json")
        self.peer_cache_path = os.path.join(self.dir, "hsj_gw_peers.json")
        self.lock = threading.RLock()
        self.sess = load_json(self.sess_path, None)
        self.snap = load_json(self.snap_path, None)

    def _hs_call_once(self, path, form, token=None, devtoken=None):
        body = enc_form(form)
        ts = str(int(time.time())); nonce = os.urandom(16).hex(); bh = hashlib.sha256(body).hexdigest()
        h = {"Accept": "application/json", "Content-Type": "application/x-www-form-urlencoded",
             "X-HSJ-Encrypted": "1", "X-HSJ-Key-Version": A.KEY_VERSION,
             "X-HSJ-Timestamp": ts, "X-HSJ-Nonce": nonce, "X-HSJ-Body-SHA256": bh,
             "X-HSJ-Signature": A.sign_request("POST", path, ts, nonce, bh)}
        if token: h["Authorization"] = "Bearer " + token
        if devtoken: h["X-Device-Token"] = devtoken
        r = self.t.post(BASE_URL + path, h, body, timeout=self.t.timeout)
        if r.status_code != 200:
            raise RuntimeError("API HTTP %s %s" % (r.status_code, r.text[:220]))
        j = r.json()
        if j.get("enc") == 1:
            j = json.loads(_aes_gcm_decrypt(A.crypto_key(), b64ud(j["iv"]), b64ud(j["data"])))
        return j

    def _broker_call_once(self, path, payload, sess):
        raw = json.dumps(payload, separators=(",", ":")).encode("utf-8")
        ts = str(int(time.time())); nonce = os.urandom(16).hex(); bh = hashlib.sha256(raw).hexdigest()
        h = {"Accept": "application/json", "Content-Type": "application/json",
             "X-Device-Token": sess["token"], "X-VSTC-Capability": sess["capability"],
             "X-VSTC-Key-Version": A.BROKER_KEY_VERSION,
             "X-VSTC-Timestamp": ts, "X-VSTC-Nonce": nonce, "X-VSTC-Body-SHA256": bh,
             "X-VSTC-Signature": A.sign_broker_request("POST", path, ts, nonce, bh)}
        r = self.t.post(BROKER_URL + path, h, raw, timeout=self.t.timeout)
        if r.status_code != 200:
            raise RuntimeError("Broker HTTP %s %s" % (r.status_code, r.text[:260]))
        env = r.json()
        if env.get("code") != 1:
            raise RuntimeError("Broker code %s: %s" % (env.get("code"), str(env)[:260]))
        return json.loads(b64ud(env["payload"]).decode("utf-8")), env


    def _hs_call(self, path, form, token=None, devtoken=None):
        last = None
        for _i in range(5):
            try:
                j = self._hs_call_once(path, form, token, devtoken)
                if isinstance(j, dict) and (j.get("code") in (1, 200) or "token" in j or "allow" in j):
                    return j
                last = RuntimeError("api code %s %s" % (j.get("code"), j.get("msg")))
            except Exception as e:
                last = e
        raise last

    def _broker_call(self, path, payload, sess):
        last = None
        for _i in range(6):
            try:
                return self._broker_call_once(path, payload, sess)
            except Exception as e:
                last = e
        raise last

    def _login_and_bootstrap(self):
        import uuid
        du = str(uuid.uuid4())
        login_j = self._hs_call("/device_login", {
            "device_uuid": du, "app_version": "1.1.3", "version_code": "113", "app_mode": "mobile",
            "device_type": "android", "brand": "Redmi", "model": "2211133C", "android_version": "12",
            "package_name": "huasj.mobile.com"})
        tok = login_j["token"]
        pa = self._hs_call("/play_auth", {"device_uuid": du, "device_token": tok}, devtoken=tok)
        sess = {"device_uuid": du, "token": tok, "capability": pa["vstc_capability"],
                "cap_exp": int(pa["vstc_capability_expires_at"]), "live_uid": pa.get("live_uid"),
                "broker": (login_j.get("system") or {}).get("vstc_broker_url") or BROKER_URL}
        atomic_json(self.sess_path, sess); self.sess = sess
        if self.verbose: log("登录完成 device=%s cap_exp=%s" % (du, sess["cap_exp"]))
        pay, env = self._broker_call("/v1/bootstrap", {
            "device_uuid": du, "schema_version": 2, "capabilities": caps_json(),
            "catalog_binding": "content-sha256-v1"}, sess)
        snap_raw = b64ud(pay["snapshot_b64"])
        want_sha = pay.get("snapshot_sha256")
        if want_sha and hashlib.sha256(snap_raw).hexdigest() != want_sha:
            raise RuntimeError("bootstrap snapshot sha256 mismatch")
        snap = json.loads(snap_raw.decode("utf-8"))
        for k in ("snapshot_id", "catalog_binding", "catalog_snapshot_sha256"):
            if pay.get(k) and not snap.get(k): snap[k] = pay[k]
        atomic_json(self.snap_path, snap); self.snap = snap
        if self.verbose:
            log("bootstrap 完成 snapshot=%s channels=%d" % (snap.get("snapshot_id"), len(snap.get("channels") or [])))

    def ensure_session(self, force=False):
        with self.lock:
            ok = (not force and self.sess and self.sess.get("token") and self.sess.get("capability") and
                  self.sess.get("cap_exp", 0) > time.time() + 45 and self.snap and self.snap.get("channels"))
            if not ok: self._login_and_bootstrap()
            return self.sess, self.snap

    def channels(self):
        with self.lock:
            if not self.snap or not self.snap.get("channels"): self.ensure_session()
            return list((self.snap or {}).get("channels") or [])

    def find_channel(self, nid):
        nid = str(nid)
        for c in self.channels():
            if str(c.get("native_id")) == nid: return c
        return None

    def _channel_start_once(self, sess, snap, ch):
        native_id = str(ch["native_id"])
        snap_id = snap.get("snapshot_id") or ""
        cat = snap.get("catalog_binding") or ""
        cat_sha = snap.get("catalog_snapshot_sha256") or ""
        op_src = "/v1/channel/start\n" + sess["device_uuid"] + "\n" + native_id + "\n" + snap_id + "\n" + cat_sha + "\n" + "" + "\n" + ""
        op = "op_" + hashlib.sha256(op_src.encode("utf-8")).hexdigest()[:32]
        payload = {"device_uuid": sess["device_uuid"], "schema_version": 2, "capabilities": caps_json(),
                   "native_id": native_id, "snapshot_id": snap_id, "catalog_snapshot_sha256": cat_sha,
                   "requested_peer_count": 5, "operation_id": op}
        if cat: payload["catalog_binding"] = cat
        resp, env = self._broker_call("/v1/channel/start", payload, sess)
        if not resp.get("allow"):
            raise RuntimeError("channel/start denied: %s %s" % (resp.get("reason"), resp.get("error")))
        keys = ["schema_version", "tvbus_url", "startup_b64", "brk_b64", "peer_blob_format", "native_lease",
                "lease_id", "native_id", "snapshot_id", "expires_at", "startup_sha256", "brk_sha256",
                "material_seq", "peer_generation"]
        return {k: resp[k] for k in keys if k in resp}

    def start_channel(self, nid):
        with self.lock:
            ch = self.find_channel(nid)
            if not ch: raise RuntimeError("频道不存在: %s" % nid)
            for attempt in (0, 1):
                sess, snap = self.ensure_session(force=(attempt == 1))
                try:
                    cfg = self._channel_start_once(sess, snap, ch)
                    if self.verbose:
                        log("channel/start ok nid=%s lease=%s exp=%s" % (nid, cfg.get("lease_id"), cfg.get("expires_at")))
                    return cfg
                except Exception as e:
                    if attempt == 0:
                        if self.verbose: log("channel/start 首次失败，刷新会话重试: %s" % e)
                        self.sess = None; continue
                    raise


def is_public_ip(ip):
    return not V._is_private_ip(ip)


class PeerCache(object):
    def __init__(self, path, verbose=False):
        self.path = path; self.verbose = verbose
        self.lock = threading.Lock()
        self.data = load_json(path, {"channels": {}, "servers": []})
        if not isinstance(self.data, dict): self.data = {"channels": {}, "servers": []}
        self.data.setdefault("channels", {}); self.data.setdefault("servers", [])

    def save(self):
        try: atomic_json(self.path, self.data)
        except Exception as e:
            if self.verbose: log("保存 peer cache 失败: %s" % e)

    def channel_peers(self, nid):
        with self.lock:
            x = self.data.get("channels", {}).get(str(nid)) or {}
            return list(x.get("peers") or []), int(x.get("ts") or 0), x.get("last_good") or {}

    @staticmethod
    def _merge_peer_lists(existing, incoming, limit=160):
        out = []; seen = set()
        for p in list(existing or []) + list(incoming or []):
            ip = p.get("external_ip") or ""; port = int(p.get("external_port") or 0)
            if not ip or port <= 0: continue
            k = (ip, port)
            if k in seen: continue
            seen.add(k); out.append(p)
            if len(out) >= limit: break
        return out

    def set_discovered_channel(self, nid, peers):
        with self.lock:
            ent = self.data.setdefault("channels", {}).setdefault(str(nid), {})
            ent["peers"] = self._merge_peer_lists(ent.get("peers") or [], peers)
            ent["ts"] = int(time.time())
            for p in peers: self._merge_server_locked(p)
            self.save()

    def update_channel(self, nid, peers=None, good=None):
        with self.lock:
            ent = self.data.setdefault("channels", {}).setdefault(str(nid), {})
            if peers:
                ent["peers"] = self._merge_peer_lists(ent.get("peers") or [], peers)
                for p in peers: self._merge_server_locked(p)
            if good:
                ent["last_good"] = dict(good); self._merge_server_locked(good)
            self.save()

    def _merge_server_locked(self, p):
        ip = p.get("external_ip") or ""; port = int(p.get("external_port") or 0)
        lt = int(p.get("link_type") or 0)
        if not ip or not port or not is_public_ip(ip): return
        if lt not in (19, 22, 84) and port not in (6533, 6001, 6201, 6101, 6002, 6102): return
        q = dict(p); q["_ts"] = int(time.time())
        srv = self.data.setdefault("servers", [])
        key = (q.get("peer_id"), ip, port)
        srv[:] = [x for x in srv if (x.get("peer_id"), x.get("external_ip"), int(x.get("external_port") or 0)) != key]
        srv.insert(0, q); del srv[60:]

    def known_servers(self):
        with self.lock: return list(self.data.get("servers") or [])


def ts_first_pts(data):
    pts = []
    n = len(data) - (len(data) % 188)
    for off in range(0, n, 188):
        t = data[off:off + 188]
        if t[0] != 0x47: continue
        afc = (t[3] >> 4) & 3; p = 4
        if afc & 2:
            if p >= 188: continue
            p += 1 + t[4]
        if not (afc & 1) or not (t[1] & 0x40) or p + 14 > 188: continue
        if t[p:p + 3] != b"\x00\x00\x01" or not (t[p + 7] & 0x80): continue
        v = (((t[p + 9] >> 1) & 7) << 30) | (t[p + 10] << 22) | ((t[p + 11] >> 1) << 15) | (t[p + 12] << 7) | (t[p + 13] >> 1)
        pts.append(v)
    return pts


def segment_duration(data, nblocks):
    pts = ts_first_pts(data)
    if len(pts) >= 2:
        base = pts[0]; dmax = 0
        for p in pts[1:]:
            d = (p - base) & ((1 << 33) - 1)
            if d < 90000 * 30 and d > dmax: dmax = d
        if dmax > 0:
            sec = dmax / 90000.0
            if 0.15 <= sec <= 15.0: return max(0.25, sec)
    return min(8.0, max(0.35, 0.7 * nblocks))


class Segment(object):
    def __init__(self, seq, data, duration, discontinuity=False):
        self.seq = seq; self.data = data; self.duration = duration
        self.discontinuity = discontinuity; self.created = time.time()


class ChannelStream(object):
    SEG_BLOCKS = 3
    MAX_BUFFER_BLOCKS = 16
    HLS_WINDOW = 20

    def __init__(self, controller, cache, nid, verbose=False):
        self.controller = controller; self.cache = cache; self.nid = str(nid)
        self.verbose = verbose; self.stop_evt = threading.Event(); self.cond = threading.Condition()
        self.started = time.time(); self.state = "starting"; self.error = ""; self.cfg = None
        self.stats = {"segments": 0, "blocks": 0, "bytes": 0, "resyncs": 0, "reconnects": 0}
        self.segments = OrderedDict(); self.next_seq = 0; self.target_duration = 1; self._bad_peers = {}
        self._last_peer_sig = None; self._last_peer_save = 0.0
        self.thread = threading.Thread(target=self._run, name="hsj-stream-%s" % nid, daemon=True)

    def start(self): self.thread.start()

    def stop(self):
        self.stop_evt.set()
        with self.cond: self.cond.notify_all()
        t = self.thread
        if t and t.is_alive(): t.join(timeout=3)

    def _notify(self):
        with self.cond: self.cond.notify_all()

    def wait_for_playlist(self, timeout=90.0):
        end = time.time() + timeout
        with self.cond:
            while not self.segments and not self.stop_evt.is_set():
                rem = end - time.time()
                if rem <= 0: return False
                self.cond.wait(min(1.0, rem))
            return bool(self.segments)

    def get_segment(self, seq):
        try:
            with self.cond:
                return self.segments.get(int(seq))
        except Exception:
            return None

    def playlist_text(self, base_url):
        with self.cond: segs = list(self.segments.values())
        if not segs: return None
        max_dur = max(1, int(self.target_duration))
        lines = ["#EXTM3U", "#EXT-X-VERSION:3", "#EXT-X-TARGETDURATION:%d" % max_dur,
                 "#EXT-X-MEDIA-SEQUENCE:%d" % segs[0].seq, "#EXT-X-INDEPENDENT-SEGMENTS"]
        for s in segs:
            if s.discontinuity: lines.append("#EXT-X-DISCONTINUITY")
            lines.append("#EXTINF:%.3f," % s.duration)
            lines.append("%s/live/%s/%d.ts" % (base_url.rstrip("/"), self.nid, s.seq))
        return "\n".join(lines) + "\n"

    def snapshot_info(self):
        with self.cond:
            segs = list(self.segments.values())
            ns = len(segs); first_seq = segs[0].seq if segs else None; last_seq = segs[-1].seq if segs else None
        return {"native_id": self.nid, "state": self.state, "error": self.error,
                "segments": ns, "first_seq": first_seq, "last_seq": last_seq,
                "stats": dict(self.stats), "lease_exp": self.cfg.get("expires_at") if self.cfg else None,
                "started": self.started}

    def _set_state(self, st, err=""):
        self.state = st; self.error = err or ""; self._notify()

    def _add_segment(self, data, nblocks, discontinuity=False):
        dur = segment_duration(data, nblocks)
        seq = self.next_seq; self.next_seq += 1
        seg = Segment(seq, data, dur, discontinuity)
        with self.cond:
            self.segments[seq] = seg
            while len(self.segments) > self.HLS_WINDOW: self.segments.popitem(last=False)
            self.cond.notify_all()
        self.target_duration = max(self.target_duration, int(math.ceil(dur)))
        self.stats["segments"] += 1; self.stats["bytes"] += len(data)
        if self.verbose:
            log("频道%s 生成分片 #%d %.2fs %.1fKB%s" % (self.nid, seq, dur, len(data) / 1024.0,
                                                    " (discontinuity)" if discontinuity else ""))

    def _load_candidates(self, initial_peers, identity):
        cached, cts, good = self.cache.channel_peers(self.nid)
        servers = self.cache.known_servers(); now = time.time(); discovered = []
        if (not cached or now - cts > 600) and now - getattr(self, "_last_discovery_attempt", 0) > 90:
            self._last_discovery_attempt = now
            seeds = sorted(initial_peers, key=V.peer_rank)[:3]
            try:
                discovered = V.discover_peers(seeds, int(self.nid), identity, timeout=5.0,
                                              log=(lambda *a: log("频道%s discovery: %s" % (self.nid, " ".join(map(str, a)))) if self.verbose else None))
            except Exception as e:
                if self.verbose: log("频道%s discovery 失败: %s" % (self.nid, e))
            if discovered:
                self.cache.set_discovered_channel(self.nid, discovered)
                cached = V.dedupe_peers(discovered + cached)
        channel_specific = []
        if good: channel_specific.append(good)
        channel_specific += cached + discovered + initial_peers
        channel_specific = V.dedupe_peers(channel_specific)
        seen = set((p.get("external_ip"), int(p.get("external_port") or 0)) for p in channel_specific)
        fallback = []
        for p in V.dedupe_peers(sorted(servers, key=V.peer_rank)):
            k = (p.get("external_ip"), int(p.get("external_port") or 0))
            if k not in seen:
                seen.add(k); fallback.append(p)
        return channel_specific + fallback

    def _remember_peers(self, sess, p, force=False, mark_good=False):
        sig = tuple(sorted((x.get("external_ip"), int(x.get("external_port") or 0), int(x.get("link_type") or 0)) for x in sess.peers)) if sess.peers else None
        now = time.time()
        if not force and sig is not None and sig == self._last_peer_sig and now - self._last_peer_save < 120:
            return
        self._last_peer_sig = sig; self._last_peer_save = now
        good = None
        if mark_good:
            good = {"external_ip": p.get("external_ip"), "external_port": p.get("external_port"),
                    "internal_ip": p.get("internal_ip"), "internal_port": p.get("internal_port"),
                    "link_type": p.get("link_type"), "peer_id": p.get("peer_id") or sess.expected_peer_id or sess.accepted_peer_id,
                    "sn_ip": p.get("sn_ip"), "sn_port": p.get("sn_port")}
        if sess.peers:
            self.cache.update_channel(self.nid, peers=sess.peers, good=good)
        elif good:
            self.cache.update_channel(self.nid, good=good)


    def _start_helper_thread(self, candidates, channel, identity, box):
        """Connect one backup peer in the background and publish it via box["sess"]."""
        def _plog(ip, port):
            return (lambda *a: (log("频道%s [helper %s:%d] %s" % (self.nid, ip, port, " ".join(map(str, a)))) if self.verbose else None))

        def worker():
            try:
                for p in candidates:
                    if self.stop_evt.is_set() or box.get("stop"):
                        return
                    ip = p.get("external_ip") or p.get("internal_ip")
                    port = int(p.get("external_port") or p.get("internal_port") or 0)
                    if not ip or port <= 0 or not is_public_ip(ip):
                        continue
                    if self._bad_peers.get((ip, port), 0) > time.time():
                        continue
                    h = V.PeerSession(ip, port, channel, identity, p.get("peer_id", ""), timeout=2.6,
                                      log=_plog(ip, port))
                    try:
                        h.connect()
                        if h.wait_ready(timeout=3.5, need_accept=True, need_stream=True, need_info=True):
                            if self.stop_evt.is_set() or box.get("stop"):
                                h.close()
                                return
                            box["sess"] = h
                            box["peer"] = p
                            if self.verbose:
                                log("频道%s 辅助节点就绪 %s:%d" % (self.nid, ip, port))
                            return
                        h.close()
                    except Exception as e:
                        if self.verbose:
                            log("频道%s 辅助节点 %s:%d 失败: %s" % (self.nid, ip, port, e))
                        try:
                            h.close()
                        except Exception:
                            pass
            finally:
                box["done"] = True

        threading.Thread(target=worker, daemon=True).start()
        return box

    def _run(self):
        fails = 0
        while not self.stop_evt.is_set():
            try:
                self._set_state("starting")
                cfg = self.controller.start_channel(self.nid)
                self.cfg = cfg
                startup, brk = V.decode_brk(cfg)
                identity = startup["identity"]
                channel = int(cfg["native_id"])
                peers = self._load_candidates(list(brk.get("peers") or []), identity)
                if not peers:
                    raise RuntimeError("没有可用的 P2P 节点")
                if self.verbose:
                    log("频道%s 候选节点 %d: %s" % (self.nid, len(peers),
                        ", ".join("%s:%s" % (p.get("external_ip"), p.get("external_port")) for p in peers[:6])))
                last_good = self.cache.channel_peers(self.nid)[2] or {}
                if last_good:
                    lk = (last_good.get("external_ip"), int(last_good.get("external_port") or 0))
                    peers = sorted(peers, key=lambda p: 0 if (p.get("external_ip"), int(p.get("external_port") or 0)) == lk else 1)
                connected_any = False
                helper_candidates = []
                for p in peers[:16]:
                    if self.stop_evt.is_set():
                        return
                    connected_this = False
                    progress_before = self.stats["blocks"]
                    ip = p.get("external_ip") or p.get("internal_ip")
                    port = int(p.get("external_port") or p.get("internal_port") or 0)
                    if not ip or port <= 0 or not is_public_ip(ip):
                        continue
                    if self._bad_peers.get((ip, port), 0) > time.time():
                        continue
                    self._set_state("connecting")
                    if self.verbose:
                        log("频道%s 连接节点 %s:%d" % (self.nid, ip, port))
                    sess = V.PeerSession(ip, port, channel, identity, p.get("peer_id", ""), timeout=3.5,
                                         log=(lambda *a: (log("频道%s [peer %s:%d] %s" % (self.nid, ip, port, " ".join(map(str, a)))) if self.verbose else None)))
                    box = {"sess": None, "done": False, "adopted": False, "stop": False, "peer": None}
                    try:
                        sess.connect()
                        if not sess.wait_ready(timeout=5.0, need_accept=True, need_stream=True, need_info=True):
                            raise RuntimeError("握手超时 (accept=%s stream=%s info=%s)" %
                                               (sess.accepted, bool(sess.stream), bool(sess.block_info)))
                        connected_any = True
                        connected_this = True
                        fails = 0
                        self._remember_peers(sess, p, force=True, mark_good=False)
                        self.stats["reconnects"] += 1
                        self._set_state("streaming")
                        hc = []
                        seen_hc = set()
                        for q in peers[:24]:
                            qi = q.get("external_ip") or q.get("internal_ip")
                            qp = int(q.get("external_port") or q.get("internal_port") or 0)
                            if not qi or qp <= 0 or not is_public_ip(qi):
                                continue
                            if (qi, qp) in seen_hc or self._bad_peers.get((qi, qp), 0) > time.time():
                                continue
                            seen_hc.add((qi, qp))
                            hc.append(q)
                            if len(hc) >= 10:
                                break
                        helper_candidates = hc
                        first_hc = [q for q in hc
                                    if (q.get("external_ip") or q.get("internal_ip"),
                                        int(q.get("external_port") or q.get("internal_port") or 0)) != (ip, port)]
                        self._start_helper_thread(first_hc, channel, identity, box)
                        self._run_session(sess, box, (hc, channel, identity))
                        if self.stop_evt.is_set():
                            return
                        raise RuntimeError("节点会话结束")
                    except Exception as e:
                        if self.verbose:
                            log("频道%s 节点 %s:%d 断开: %s" % (self.nid, ip, port, e))
                        self.error = str(e)
                        if "无上传进展（已下载0块）" in str(e):
                            self._bad_peers[(ip, port)] = time.time() + 60
                    finally:
                        box["stop"] = True
                        try:
                            sess.close()
                        except Exception:
                            pass
                        try:
                            hs = box.get("sess")
                            if hs is not None:
                                box["sess"] = None
                                hs.close()
                        except Exception:
                            pass
                    if connected_this and self.stats["blocks"] > progress_before and not self.stop_evt.is_set():
                        break
                if not connected_any:
                    fails += 1
                    self._set_state("retrying", "节点握手失败")
                    self.stop_evt.wait(min(8, 2 + fails))
                else:
                    self.stop_evt.wait(1.0)
            except Exception as e:
                fails += 1
                self.error = str(e)
                self._set_state("retrying", str(e))
                if self.verbose:
                    log("频道%s 启动/重试失败: %s" % (self.nid, e))
                if self.stop_evt.wait(min(8, 2 + fails)):
                    return

    def _run_session(self, sess, helper_box=None, helper_args=None):
        """Stream blocks using a pool of peer sessions.

        Requests are pipelined (several blocks in flight, load-balanced
        between the primary and a warm helper session).  Blocks are addressed
        by global stream position, so any healthy peer can serve any block.
        The read position follows a small lag behind the live edge (like the
        native TVCORE engine) instead of the oldest side of the sliding window.
        """
        LIVE_LAG = 16
        PIPELINE = 2      # max in-flight overall; at most one per peer session
        REQ_TIMEOUT = 4.0

        sessions = [sess]
        boxes = [helper_box] if helper_box is not None else []
        spawn_state = {"idx": 0, "last": 0.0}
        good_peers = {(sess.ip, sess.port): {"external_ip": sess.ip, "external_port": sess.port,
                                            "internal_ip": sess.ip, "internal_port": sess.port,
                                            "link_type": 22, "peer_id": sess.expected_peer_id or sess.accepted_peer_id}}
        ready = {}
        kf_flags = {}
        pending = {}
        require_kf = True
        resync_floor = None
        next_fetch = None
        gap_pending = True
        seg_ids = []
        seg_data = []
        seg_started = 0.0
        seg_disc = True
        consumed = None
        last_progress = time.time()
        last_map_change = time.time()
        requests_sent = 0
        blocks_in_session = 0
        good_marked = False
        watch_bid = None
        watch_since = 0.0

        def all_sessions():
            return list(sessions)

        def finalize_segment():
            nonlocal seg_ids, seg_data, seg_started, seg_disc, consumed
            if not seg_ids:
                return
            consumed = seg_ids[-1]
            data = b"".join(seg_data)
            if data:
                self._add_segment(data, max(1, len(seg_data)), seg_disc)
            seg_ids = []
            seg_data = []
            seg_started = 0.0
            seg_disc = False
            for b in list(ready):
                if consumed is not None and b <= consumed:
                    ready.pop(b, None)
                    kf_flags.pop(b, None)

        def mark_gap(floor, reason):
            nonlocal require_kf, resync_floor, next_fetch, gap_pending, seg_disc
            nonlocal seg_ids, seg_data, seg_started, watch_bid, watch_since
            if self.verbose:
                log("频道%s 缺口/重同步 %s floor=%s" % (self.nid, reason, hex(floor) if floor else None))
            self.stats["resyncs"] += 1
            pending.clear()
            if seg_ids:
                finalize_segment()
            # Never resync to a block we already emitted into a finalized
            # segment (a late timeout for an old block must not rewind us).
            if consumed is not None and (floor is None or floor <= consumed):
                floor = consumed + 1
            gap_pending = True
            seg_disc = True
            require_kf = True
            resync_floor = floor
            next_fetch = None
            watch_bid = None
            watch_since = 0.0
            if floor:
                for b in list(ready):
                    if b < floor:
                        ready.pop(b, None)
                        kf_flags.pop(b, None)
                for b in list(kf_flags):
                    if b < floor:
                        kf_flags.pop(b, None)

        def assemble():
            nonlocal seg_ids, seg_data, seg_started, seg_disc, gap_pending, require_kf, resync_floor
            progressed = False
            while True:
                if not seg_ids:
                    if not ready:
                        return progressed
                    if gap_pending:
                        kfs = sorted(b for b in ready if kf_flags.get(b) and (resync_floor is None or b >= resync_floor))
                        if not kfs:
                            return progressed
                        start = kfs[0]
                        for b in list(ready):
                            if b < start:
                                ready.pop(b, None)
                                kf_flags.pop(b, None)
                        seg_disc = True
                        gap_pending = False
                        require_kf = False
                        resync_floor = None
                    else:
                        avail = [b for b in ready if consumed is None or b > consumed]
                        if not avail:
                            return progressed
                        start = min(avail)
                        seg_disc = False
                    seg_ids = [start]
                    _d0 = ready.pop(start)
                    seg_data = [_d0] if _d0 else []
                    seg_started = time.time()
                else:
                    expect = seg_ids[-1] + 1
                    if expect not in ready:
                        return progressed
                    seg_ids.append(expect)
                    _d1 = ready.pop(expect)
                    if _d1:
                        seg_data.append(_d1)
                progressed = True
                if len(seg_data) >= self.SEG_BLOCKS:
                    finalize_segment()

        def session_has(ss, bid):
            bi = ss.block_info if ss is not None else None
            if not bi:
                return None
            base = bi["remote_start"]
            codes = bi["codes"]
            cap = len(codes)
            if base <= bid < base + cap and (codes[bid - base] & 1):
                return base, bid - base, codes[bid - base]
            return None

        rr_state = {"i": 0}

        def pick_session_for(bid):
            n = len(sessions)
            if n == 0:
                return None, None
            busy = set()
            for p in pending.values():
                if p.get("sess") is not None:
                    busy.add(id(p["sess"]))
            k0 = rr_state["i"] % n
            for k in range(n):
                c = sessions[(k0 + k) % n]
                if id(c) in busy:
                    continue
                r = session_has(c, bid)
                if r:
                    rr_state["i"] = (k0 + k + 1) % n
                    return c, r
            return None, None

        def send_req(ss, bid, base, idx, code):
            nonlocal requests_sent, watch_bid, watch_since
            ss.send_local_info(bid)
            ss._send(V.build_get_block_body(base, bid, [idx]))
            requests_sent += 1
            pending[bid] = {"sess": ss, "t": time.time(), "kf": bool(require_kf), "tries": 0}
            kf_flags[bid] = (code == 3)
            watch_bid = None
            watch_since = 0.0
            if self.verbose:
                log("频道%s REQ %08x idx=%d base=%08x code=%d kf=%s via=%s:%d" %
                    (self.nid, bid, idx, base, code, bool(require_kf), ss.ip, ss.port))

        def resend_on(ss, bid, r):
            base, idx, code = r
            ss.send_local_info(bid)
            ss._send(V.build_get_block_body(base, bid, [idx]))

        def drop_session(ss, reason=""):
            if ss not in sessions:
                return
            sessions.remove(ss)
            try:
                ss.close()
            except Exception:
                pass
            if self.verbose and reason:
                log("频道%s 会话断开 %s:%d: %s (剩余 %d)" % (self.nid, ss.ip, ss.port, reason, len(sessions)))
            now = time.time()
            for bid in list(pending):
                p = pending.get(bid)
                if p is None or p["sess"] is not ss:
                    continue
                moved = False
                for c in all_sessions():
                    if (c.ip, c.port) == (ss.ip, ss.port):
                        continue
                    r = session_has(c, bid)
                    if not r:
                        continue
                    try:
                        resend_on(c, bid, r)
                        p["sess"] = c
                        p["t"] = now
                        p["tries"] += 1
                        moved = True
                        if self.verbose:
                            log("频道%s 迁移请求 %08x -> %s:%d" % (self.nid, bid, c.ip, c.port))
                        break
                    except Exception:
                        continue
                if not moved:
                    p["sess"] = None

        def ensure_helper():
            for box in list(boxes):
                hs = box.get("sess")
                if hs is not None and not box.get("adopted"):
                    box["adopted"] = True
                    boxes.remove(box)
                    if self.stop_evt.is_set():
                        try:
                            hs.close()
                        except Exception:
                            pass
                        continue
                    sessions.append(hs)
                    hp = box.get("peer") or {}
                    good_peers[(hs.ip, hs.port)] = {"external_ip": hs.ip, "external_port": hs.port,
                                                    "internal_ip": hs.ip, "internal_port": hs.port,
                                                    "link_type": hp.get("link_type"),
                                                    "peer_id": hp.get("peer_id") or hs.accepted_peer_id}
                    self._remember_peers(hs, {"external_ip": hs.ip, "external_port": hs.port,
                                              "internal_ip": hs.ip, "internal_port": hs.port,
                                              "link_type": hp.get("link_type"),
                                              "peer_id": hp.get("peer_id") or hs.accepted_peer_id},
                                         force=True, mark_good=False)
                    if self.verbose:
                        log("频道%s 采用辅助节点 %s:%d (会话数 %d)" % (self.nid, hs.ip, hs.port, len(sessions)))
                elif box.get("done"):
                    boxes.remove(box)
            if not helper_args:
                return
            if len(sessions) + len(boxes) >= 2:
                return
            now = time.time()
            if now - spawn_state["last"] < 2.0:
                return
            hc, channel, identity = helper_args
            if not hc:
                return
            cur_keys = set((s.ip, s.port) for s in sessions)
            cand = []
            cand_keys = set()
            # peers that already worked once are tried first
            for pk, p in good_peers.items():
                if pk in cur_keys:
                    continue
                cand.append(p)
                cand_keys.add(pk)
            n = len(hc)
            if n:
                k0 = spawn_state["idx"] % n
                for i in range(n):
                    p = hc[(k0 + i) % n]
                    pk = (p.get("external_ip") or p.get("internal_ip"), int(p.get("external_port") or p.get("internal_port") or 0))
                    if pk in cur_keys or pk in cand_keys:
                        continue
                    cand.append(p)
                    cand_keys.add(pk)
            if not cand:
                return
            spawn_state["idx"] += 1
            spawn_state["last"] = now
            nb = {"sess": None, "done": False, "adopted": False, "stop": False, "peer": None}
            boxes.append(self._start_helper_thread(cand, channel, identity, nb))

        def handle_event(ss, st):
            nonlocal last_map_change
            if not st:
                return
            if st.startswith("block_unavailable:"):
                bid = int(st.split(":")[1], 16)
                p = pending.get(bid)
                if p is None:
                    return
                if p.get("tries", 0) >= 1:
                    mark_gap(bid + 1, "unavailable")
                    return
                moved = False
                for c in all_sessions():
                    if c is ss or (c.ip, c.port) == (ss.ip, ss.port):
                        continue
                    r = session_has(c, bid)
                    if not r:
                        continue
                    try:
                        resend_on(c, bid, r)
                        p["sess"] = c
                        p["t"] = time.time()
                        p["tries"] += 1
                        moved = True
                        if self.verbose:
                            log("频道%s 不可用改发 %08x via=%s:%d" % (self.nid, bid, c.ip, c.port))
                        break
                    except Exception as e:
                        drop_session(c, str(e))
                if not moved:
                    mark_gap(bid + 1, "unavailable")
            elif st == "blockinfo":
                last_map_change = time.time()
            elif st == "peers":
                self._remember_peers(ss, {"external_ip": ss.ip, "external_port": ss.port,
                                          "internal_ip": ss.ip, "internal_port": ss.port,
                                          "peer_id": ss.accepted_peer_id or ss.expected_peer_id},
                                     force=False, mark_good=False)
            elif st == "stream" and self.verbose:
                log("频道%s STREAM_HEADER via=%s:%d %s" % (self.nid, ss.ip, ss.port, ss.stream))

        try:
            while not self.stop_evt.is_set():
                ensure_helper()
                now = time.time()
                exp = (self.cfg or {}).get("expires_at") or 0
                if exp and now > exp - 90:
                    raise RuntimeError("lease 即将过期，重新申请频道会话")

                socks = [ss.sock for ss in sessions if ss.sock is not None]
                if socks:
                    try:
                        select.select(socks, [], [], 0.02)
                    except Exception:
                        pass
                for ss in list(sessions):
                    if ss not in sessions:
                        continue
                    try:
                        for _ in range(8192):
                            st = ss.pump(0.0)
                            if st is None:
                                if ss.sock is None:
                                    break
                                try:
                                    r2, _, _ = select.select([ss.sock], [], [], 0)
                                except Exception:
                                    break
                                if not r2:
                                    break
                                st = ss.pump(0.02)
                                if st is None:
                                    break
                            handle_event(ss, st)
                    except Exception as e:
                        drop_session(ss, str(e))
                if not sessions:
                    raise RuntimeError("所有 P2P 会话均已断开")

                for ss in all_sessions():
                    if not ss.completed:
                        continue
                    for bid, data in ss.pop_completed():
                        if consumed is not None and bid <= consumed:
                            continue
                        if bid in ready or bid in seg_ids:
                            continue
                        ready[bid] = data
                        self.stats["blocks"] += 1
                        blocks_in_session += 1
                        last_progress = time.time()
                        self._bad_peers.pop((ss.ip, ss.port), None)
                        if not good_marked:
                            self.cache.update_channel(self.nid, good={
                                "external_ip": ss.ip, "external_port": ss.port,
                                "internal_ip": ss.ip, "internal_port": ss.port,
                                "link_type": 22, "peer_id": ss.expected_peer_id or ss.accepted_peer_id,
                                "sn_ip": "0.0.0.0", "sn_port": 0})
                            good_marked = True
                        p = pending.pop(bid, None)
                        if p is not None:
                            try:
                                _lt = max(0.0, time.time() - p["t"])
                                _old = sess_lat.get(ss)
                                sess_lat[ss] = _lt if _old is None else (_old * 0.8 + _lt * 0.2)
                            except Exception:
                                pass
                            if p.get("kf"):
                                require_kf = False
                                next_fetch = bid + 1
                            if self.verbose:
                                log("频道%s BLOCK ok %08x %.2fs%s via=%s:%d" %
                                    (self.nid, bid, time.time() - p["t"],
                                     " (empty)" if not data else "", ss.ip, ss.port))
                            watch_bid = None
                            watch_since = 0.0

                assemble()
                if seg_ids and not pending and time.time() - seg_started > 1.2:
                    if seg_ids[-1] + 1 not in ready:
                        finalize_segment()

                now = time.time()
                if requests_sent > 0 and now - last_progress > (12.0 if blocks_in_session > 0 else 10.0):
                    raise RuntimeError("节点无上传进展（已下载%d块）" % blocks_in_session)

                # ---- pending request timeout handling ----
                for bid in list(pending):
                    p = pending.get(bid)
                    if p is None:
                        continue
                    if now - p["t"] <= REQ_TIMEOUT:
                        continue
                    cur = p["sess"]
                    if p.get("tries", 0) >= 1:
                        if self.verbose:
                            log("频道%s 请求失败 %08x (tries=%d)" % (self.nid, bid, p["tries"]))
                        mark_gap(bid + 1, "request timeout")
                        break
                    cur_alive = cur is not None and cur in sessions
                    alt = None
                    for c in all_sessions():
                        if c is cur or (cur is not None and (c.ip, c.port) == (cur.ip, cur.port)):
                            continue
                        r = session_has(c, bid)
                        if r:
                            alt = (c, r)
                            break
                    if alt is not None:
                        c, r = alt
                        try:
                            resend_on(c, bid, r)
                            p["sess"] = c
                            p["t"] = now
                            p["tries"] += 1
                            if self.verbose:
                                log("频道%s 超时改发 %08x via=%s:%d" % (self.nid, bid, c.ip, c.port))
                            continue
                        except Exception as e:
                            drop_session(c, str(e))
                    if cur_alive and p["tries"] == 0:
                        r = session_has(cur, bid)
                        if r:
                            try:
                                resend_on(cur, bid, r)
                                p["t"] = now
                                p["tries"] += 1
                                if self.verbose:
                                    log("频道%s 超时重发 %08x via=%s:%d" % (self.nid, bid, cur.ip, cur.port))
                                continue
                            except Exception as e:
                                drop_session(cur, str(e))
                    if self.verbose:
                        log("频道%s 请求失败 %08x (tries=%d)" % (self.nid, bid, p["tries"]))
                    mark_gap(bid + 1, "request timeout")
                    break

                # A keyframe may already be buffered (arrived before the late
                # timeout): let assemble() consume it instead of asking the peer
                # again for a block we already have (duplicate requests are not
                # answered and would cascade into more timeouts).
                assemble()
                if len(ready) + len(seg_ids) + len(pending) >= self.MAX_BUFFER_BLOCKS:
                    continue

                while len(pending) < PIPELINE and len(ready) + len(seg_ids) + len(pending) < self.MAX_BUFFER_BLOCKS:
                    if require_kf:
                        if any(p.get("kf") for p in pending.values()):
                            break
                        cands = []
                        for c in all_sessions():
                            bi = c.block_info
                            if not bi:
                                continue
                            base = bi["remote_start"]
                            codes = bi["codes"]
                            cap = len(codes)
                            lastp = max((j for j, x in enumerate(codes) if x & 1), default=-1)
                            if lastp < 0:
                                continue
                            want = base + lastp - LIVE_LAG
                            if resync_floor is not None and resync_floor > want:
                                want = resync_floor
                            if consumed is not None and consumed + 1 > want:
                                want = consumed + 1
                            if want < base:
                                want = base
                            for i, code in enumerate(codes):
                                if code != 3 or i + 2 >= cap:
                                    continue
                                if sum(1 for j in range(i, min(cap, i + 3)) if codes[j] & 1) < 2:
                                    continue
                                bid = base + i
                                if bid < want:
                                    continue
                                cands.append((bid - want, bid, c, i, base, code))
                        if not cands:
                            if now - last_progress > 10 and now - last_map_change > 8:
                                raise RuntimeError("节点没有可用关键帧块")
                            break
                        cands.sort(key=lambda x: (x[0], x[1]))
                        _, bid, c, i, base, code = cands[0]
                        try:
                            send_req(c, bid, base, i, code)
                        except Exception as e:
                            drop_session(c, str(e))
                        break

                    target = next_fetch
                    if target is None:
                        if ready:
                            target = max(ready) + 1
                        else:
                            break
                    c, r = pick_session_for(target)
                    if c is not None:
                        base, idx, code = r
                        try:
                            send_req(c, target, base, idx, code)
                            next_fetch = target + 1
                        except Exception as e:
                            drop_session(c, str(e))
                        continue

                    # The block exists on a session that is just busy right now:
                    # wait for it instead of treating the target as unavailable.
                    any_capable = False
                    for c2 in all_sessions():
                        if session_has(c2, target):
                            any_capable = True
                            break
                    if any_capable:
                        watch_bid = None
                        watch_since = 0.0
                        break

                    newest = -1
                    have_any = False
                    for c2 in all_sessions():
                        bi = c2.block_info
                        if not bi:
                            continue
                        have_any = True
                        b2 = bi["remote_start"]
                        cc = bi["codes"]
                        lp = max((j for j, x in enumerate(cc) if x & 1), default=-1)
                        if lp >= 0:
                            newest = max(newest, b2 + lp)
                    if not have_any:
                        break
                    if watch_bid != target:
                        watch_bid = target
                        watch_since = now
                    elif target > newest:
                        if now - watch_since > 6.0:
                            mark_gap(target + 1, "target not announced")
                    elif now - watch_since > 0.9:
                        mark_gap(target + 1, "target unavailable on peers")
                    break
        finally:
            for ss in list(sessions):
                try:
                    ss.close()
                except Exception:
                    pass
            for box in list(boxes):
                box["stop"] = True
                hs = box.get("sess")
                if hs is not None:
                    try:
                        hs.close()
                    except Exception:
                        pass
            if seg_ids:
                try:
                    finalize_segment()
                except Exception:
                    pass


class Gateway(object):
    def __init__(self, controller, cache, host="0.0.0.0", port=8899, public_base="", startup_timeout=90, verbose=False):
        self.controller = controller; self.cache = cache
        self.host = host; self.port = port; self.public_base = public_base.rstrip("/")
        self.startup_timeout = startup_timeout; self.verbose = verbose
        self.lock = threading.Lock(); self.streams = {}; self.active_nid = None
        self.httpd = None; self.local_ip = self._detect_ip()

    @staticmethod
    def _detect_ip():
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect(("223.5.5.5", 80)); ip = s.getsockname()[0]; s.close(); return ip
        except Exception:
            return "127.0.0.1"

    def base_url_for(self, handler):
        if self.public_base: return self.public_base
        host = (handler.headers.get("Host") or "").strip()
        if not host: host = "%s:%d" % (self.local_ip, self.port)
        return "http://" + host

    def ensure_stream(self, nid):
        nid = str(nid)
        with self.lock:
            if self.active_nid and self.active_nid != nid and self.active_nid in self.streams:
                old = self.streams.pop(self.active_nid, None)
                if old: old.stop()
            st = self.streams.get(nid)
            if st is None or not st.thread.is_alive():
                st = ChannelStream(self.controller, self.cache, nid, verbose=self.verbose)
                self.streams[nid] = st; st.start()
            self.active_nid = nid
            return st

    def status(self):
        with self.lock:
            streams = {nid: st.snapshot_info() for nid, st in self.streams.items()}
            active = self.active_nid
        return {"active": active, "streams": streams, "public_base": self.public_base,
                "local_ip": self.local_ip, "port": self.port, "time": int(time.time())}

    def make_handler(self):
        gw = self

        class Handler(BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"
            server_version = "HSJ-GW/1.0"

            def log_message(self, fmt, *args):
                if gw.verbose: log("HTTP", self.address_string(), fmt % args)

            def _send(self, code, body=b"", ctype="text/plain; charset=utf-8", extra=None, head=False):
                if isinstance(body, str): body = body.encode("utf-8")
                self.send_response(code)
                self.send_header("Content-Type", ctype)
                self.send_header("Content-Length", str(len(body)))
                self.send_header("Access-Control-Allow-Origin", "*")
                self.send_header("Cache-Control", "no-store, no-cache, must-revalidate")
                if extra:
                    for k, v in extra.items(): self.send_header(k, v)
                self.end_headers()
                if not head and body:
                    try: self.wfile.write(body)
                    except Exception: pass

            def do_HEAD(self): self.do_GET(head=True)

            def do_GET(self, head=False):
                try:
                    u = urllib.parse.urlsplit(self.path); path = urllib.parse.unquote(u.path)
                    if path in ("/", "/index.html"):
                        return self._send(200, "HSJ pure-Python gateway\n/playlist.m3u\n/status\n", head=head)
                    if path == "/status":
                        return self._send(200, json.dumps(gw.status(), ensure_ascii=False, indent=2),
                                          "application/json; charset=utf-8", head=head)
                    if path in ("/playlist.m3u", "/playlist.m3u8", "/tv.m3u"):
                        return self._serve_m3u(head)
                    if path.startswith("/live/"): return self._serve_live(path, head)
                    return self._send(404, "not found\n", head=head)
                except Exception as e:
                    if gw.verbose: log("HTTP error path=%s: %s" % (self.path, e))
                    try: return self._send(500, "error: %s\n" % e, head=head)
                    except Exception: pass

            def _serve_m3u(self, head):
                fn = globals().get('_live_m3u_text')
                if fn is not None:
                    return self._send(200, fn(gw.port).encode("utf-8"),
                                      "application/vnd.apple.mpegurl; charset=utf-8", head=head)
                return self._send(404, "not found\n", head=head)

            def _serve_live(self, path, head):
                rest = path[len("/live/"):]; parts = [x for x in rest.split("/") if x]
                if not parts: return self._send(404, "missing channel\n", head=head)
                if len(parts) == 1 and parts[0].endswith(".m3u8"):
                    nid = parts[0][:-5]; st = gw.ensure_stream(nid)
                    if not st.wait_for_playlist(gw.startup_timeout):
                        return self._send(504, "stream startup timeout: %s\n" % json.dumps(st.snapshot_info(), ensure_ascii=False), head=head)
                    text = st.playlist_text(gw.base_url_for(self))
                    if not text: return self._send(503, "no segments yet\n", head=head)
                    return self._send(200, text.encode("utf-8"), "application/vnd.apple.mpegurl; charset=utf-8", head=head)
                if len(parts) == 2 and parts[1].endswith(".ts"):
                    nid = parts[0]
                    try: seq = int(parts[1][:-3])
                    except Exception: return self._send(400, "bad segment\n", head=head)
                    seg = gw.ensure_stream(nid).get_segment(seq)
                    if not seg: return self._send(404, "segment not found\n", head=head)
                    return self._send(200, seg.data, "video/mp2t", head=head)
                if len(parts) == 2 and parts[1] in ("index.m3u8", "playlist.m3u8"):
                    nid = parts[0]; st = gw.ensure_stream(nid)
                    if not st.wait_for_playlist(gw.startup_timeout):
                        return self._send(504, "stream startup timeout\n", head=head)
                    text = st.playlist_text(gw.base_url_for(self))
                    return self._send(200, text.encode("utf-8"), "application/vnd.apple.mpegurl; charset=utf-8", head=head)
                return self._send(404, "not found\n", head=head)
        return Handler

    def serve_forever(self):
        self.httpd = ThreadingHTTPServer((self.host, self.port), self.make_handler())
        self.httpd.daemon_threads = True
        if self.verbose:
            log("网关已启动: http://%s:%d/playlist.m3u (本机 IP=%s)" % (self.host, self.port, self.local_ip))
        try: self.httpd.serve_forever()
        finally: self.shutdown()

    def shutdown(self):
        with self.lock:
            streams = list(self.streams.values()); self.streams.clear()
        for st in streams:
            try: st.stop()
            except Exception: pass
        if self.httpd:
            try: self.httpd.shutdown(); self.httpd.server_close()
            except Exception: pass



# --- TVBox spider wrapper ---
# categories/logo/epg structure follows the py_iptv353 reference;
# playback uses the hsj gateway logic (login + broker + P2P + local HLS).
_GROUPS = ['中国/China', '港澳頻道', '台灣頻道', '大陸頻道', '地方頻道', '體育頻道',
           '電影頻道', '紀實頻道', '少兒頻道', '新聞頻道', '音樂佛教', '韩国頻道',
           '日本頻道', '马来頻道', '印度頻道', '英國頻道', '泰國頻道', '加拿大頻道',
           '俄羅斯頻道', '新加坡頻道', '測試頻道_0799']
_CHINA_NAMES = ['CCTV1', 'CCTV2', 'CCTV3', 'CCTV4', 'CCTV5', 'CCTV5+', 'CCTV6', 'CCTV7',
                'CCTV8', 'CCTV9', 'CCTV10', 'CCTV11', 'CCTV12', 'CCTV13', 'CCTV14',
                'CCTV15', 'CCTV16', 'CCTV17', '北京卫视', '东方卫视', '江苏卫视', '浙江卫视',
                '广东卫视', '湖南卫视', '天津卫视', '重庆卫视', '黑龙江卫视', '吉林卫视',
                '辽宁卫视', '内蒙古卫视', '宁夏卫视', '甘肃卫视', '青海卫视', '陕西卫视',
                '河北卫视', '山西卫视', '山东卫视', '安徽卫视', '河南卫视', '湖北卫视',
                '江西卫视', '东南卫视', '深圳卫视', '广西卫视', '云南卫视', '贵州卫视',
                '四川卫视', '新疆卫视', '兵团卫视', '西藏卫视', '海南卫视']
_T2S_MINI = {'衛': '卫', '視': '视', '東': '东', '廣': '广', '蘇': '苏', '遼': '辽',
             '龍': '龙', '陝': '陕', '慶': '庆', '寧': '宁', '內': '内', '蒙': '蒙', '肅': '肃', '雲': '云', '貴': '贵', '陝': '陕'}
_PAGE_SIZE = 100
_engine_lock = threading.RLock()
_engine = {"controller": None, "cache": None, "gateway": None, "port": None, "thread": None, "err": ""}

def _group_core(g):
    return "".join(ch for ch in (g or "") if ch.isalnum())

def _plain_group(g):
    core = _group_core(g)
    if core == '測試頻道':
        return '測試頻道_0799'
    return core

def _norm_name(name):
    n = name or ''
    if '|' in n:
        n = n.split('|')[0]
    for suf in ('(多音轨)', '(多音軌)'):
        if n.endswith(suf):
            n = n[:-len(suf)]
            break
    return n.strip()

def _match_key(name):
    n = _norm_name(name)
    for a, b in _T2S_MINI.items():
        n = n.replace(a, b)
    n = re.sub(r'(?i)HD$', '', n.strip())
    if n.upper().startswith('CCTV'):
        n = n.replace('-', '').replace(' ', '').replace('台', '')
    return n.lower()

def _state_dir():
    for base in (tempfile.gettempdir(), os.getcwd()):
        try:
            d = os.path.join(base, "hsj_spider_state")
            os.makedirs(d, exist_ok=True)
            probe = os.path.join(d, ".probe")
            with open(probe, "w") as f:
                f.write("1")
            os.remove(probe)
            return d
        except Exception:
            continue
    return tempfile.mkdtemp(prefix="hsj_spider_")

def _get_controller():
    with _engine_lock:
        if _engine["controller"] is None:
            sd = _state_dir()
            _engine["controller"] = Controller(sd, HttpTransport(timeout=25), verbose=_VERBOSE[0])
            _engine["cache"] = PeerCache(os.path.join(sd, "hsj_gw_peers.json"), verbose=_VERBOSE[0])
        return _engine["controller"]

def _ensure_gateway(preferred=8899):
    with _engine_lock:
        gw = _engine["gateway"]
        if gw is not None and _engine["thread"] is not None and _engine["thread"].is_alive():
            return _engine["port"]
        ctl = _get_controller()
        last = None
        for port in range(preferred, preferred + 12):
            try:
                gw = Gateway(ctl, _engine["cache"], host="127.0.0.1", port=port,
                             startup_timeout=60, verbose=_VERBOSE[0])
                httpd = ThreadingHTTPServer(("127.0.0.1", port), gw.make_handler())
                httpd.daemon_threads = True
                gw.httpd = httpd
                t = threading.Thread(target=httpd.serve_forever, name="hsj-gw", daemon=True)
                t.start()
                _engine["gateway"] = gw
                _engine["port"] = port
                _engine["thread"] = t
                return port
            except Exception as e:
                last = e
                continue
        raise RuntimeError("local gateway bind failed: %s" % last)


# embedded channel snapshot: list/detail/search need no login or network
_SNAP_B85 = (
    'ABzY80o*8S0{_i@dvg;>vhP>X*$7AMi9MWEzohQ_U$-m+GuY-}@t8evVncv-(ZN`RY?zt-3v3wkHVkjf%Yb1R-sWXsfUn^B21H=J'
    '?(T_mKf<ld>TYGX+Hwn3X?Ayl(by>SS6NwESy@?`|M{Q4OC^)Z-~HR~Y9HrnA8%G>p8mda=St(o^ZNUr{+0ds|J|5*`M--Z)x{^('
    '56>Gn-!%@Nb$`Tuxocu#@A&`u;~(>Ti~qiBUw(X7@xP0Of1lX@$Nl3IJJ#$e>@4R0I9mE^Y5b3U*>s;X&}S>&hh$&Y=rafUoMfMB'
    '!e?9Wv+TaC)n~CEYJFL=&*|^8%|6xo_q}6({oQ~48zNO0*XpHHwHZJv5?-p$GW*Odz%v8zD0h_+-LigjBDY0~kQnJcHJRJekwi4c'
    'V$-^>6Ph9p2&2b<XbR<{dwf*kd{oNE02vqe<+dcoi{Hr+Gf-!I8U2nVonl;aTb#tk4Vy=#0As`%EFj+zt~6t^ZulFfmFbi?FpMH9'
    'V>(57nN414DKhZcraO{>)x>4W#btJY%h15G0^bV<>SrI<k3C!0FV<)|S!B*or25Pxps=()I}0C7yU$V9^*7O^b&aE`-@U*wNkU`x'
    '*(m_jf-i_h_tDhP%vCQ;%SOXwqu>sN|7oTv8cj|4Gu3!-u0FXSd#0>D+v&4(oGG=>QG>EEntJnmy8hEK`Fg|t(@dkZKy`v>nzE_A'
    'x>~<@O*R_lBCt8i;FP8Nto|UHw2x-ZV17q_pG+*A1JM)93iwKlUG>F6_3~up<bfW#OFm5YL1)T?I&Fa>!C&hKAyPY}hdjLc@n@B*'
    '$9s;NDVD=*68w-&F8kabwPvN=9k+JwM)k!zS-vUXb^$Y6j?9|7LUq2xL)9$Z#auadqjKkgY|I9jdBBYD>@UNdwp`5BOE;<u&t+pq'
    'SKF1dim1K>v*}`1%!JUR07t2qo_K?20L?;Mc=c%Q^%dc)Q8a8}Sh#-DAcb~FJPDWxL*kT~0SKM=WeV7xjitRi#6bdTlmi@lYKP|7'
    'd{i$ytslHD^8{<^o^iv;;f{oZ+o!4YS=ld>5ge$7hPNi<;%6MZ)h7V6=3=hRzNr5ANH%6BZ3k>JfLHtM{x8F<yO`?>bG27zWn(tM'
    'xVhSr0<ZjwFoPdBRQfhiJMu&Q>1%12OW(S3W=q{fSDE2tO8!NdQ!Zw<n^fLEla1NmO$-3Ty^BsUtCr?suFpKF9GjMn*~A#rfV+L0'
    'UnJ)=uED|KE$g!h{8I{Iq|7k8|BjDNS6zv&Esg#qp-L1dFkt^uJ2{tI21TdIN2hhPg3_*~N^C3__Y`EBDK&{KIznf9cJ%nO`m4i<'
    'l&VNJr0%J~1Vd^X?1zkHC$p_uo;-&fJCV|r-%k|ACu9hd(Fb@szyls39NtbpzPD7K7*EKQ8)pIjV@HzGf(X@KAna)6s(KKi)(eDM'
    'M+l7|LcJFV^^Opxf(VUXAT&Bcm<}RL^#Wn4BZOuUVY(LxJBf+w+)lGSZiFM;IJ$3K;zl>(fdoDs?I&QJD<`LFckh8)et1#vnVN@|'
    'H1KZiRG*y=dgRP&G^6hN)T9^3Is9Yo!F&(mI0l?;0Ho7r8(-vkt8f->yqjuFpJ9G%{pah<m6dcBwje%cVw{w@ua-i5TC>l#y>lfx'
    'x1EeYb)_yBzbADum^CkYc4VPCyC6S$W}05a*TD~8qA6aKa{2A`>Wc;0a@PACE?z%e{UvfXylC*kOVADRK|iz%YM)~S6(VREQigXA'
    '%>I}CCMO((_Yb2@x%#6&d8%>Y!1CL-GDZ)UGD|LEaN-=B;_zbf^+%T)w{J+91rtI%>{JhTWSV=nZ<z(NiKBAq2e~*5Ob$s!;_zbU'
    'Z1Gfonv{aWUl%F7oKvH4q`du#8GmktWZ-aZec1F+9Ezu>hZlGxMT(vp0V@)PL-p@rrYkpJNWnqa+ewU1M&R&vhx+|zweznkZ(c~z'
    'QwvYXY<3LrZ6FrLexg$xp2g?4+miGnc%>cbSEYO(#lMe~>zJ%~CrMF(RckzdUYUNny!fbkVOl&Y&AaJJWAt4IzY`+aZZbk7D$_^R'
    'xO<tQkdDg2TnP&|YSW8QhEZ8QDxRAl9aT6vAqth|+P}(Av&;<hs}!*s4y)V*!`C#!;ky)y2k)gmoMH}EWA>fII5_Hc7PoER&9cxw'
    'J6*-ZlbGmNxpTjI=_Wsyag34%!SAmvH=b`NqfTiSnpp?ewgSKEWHexh*&NjGUTDH*|6MzHyUWAnfU5zRWkflG#bwq+Fh}2TL~z8c'
    'p{HjAb3_&AN4yq}V9nvICYB>TmxVckrLG))D1IK9B4r{unm$KWCQF(Ht64rzcB%~fQQ~=%W97;|RZ>s-`c-@QuyXs2U{qm6!)Qnb'
    'aT;(EU_MP0D#b^|AxKB%FZwjtAzO<?r8ZG9<1c&$qfj+%{faZFHD?er`Fb#e!BoCTRA4C^A5JnuB1PLR+#vgjU5TabhL1|h47Q?*'
    'HG`=ps)Mg8Q!_n4#gv>MDwtnwM*4)9lj+Xj#rejKvptwWrcMwi#ckh;UW2BODk8Eh167>JvTikJ@Z?<Mz?ELiU_YLKEC}jYk^Zxh'
    '#B74W;riX5E00bK#ROzslVBrr2&+V%!wkhm!K_o|^brXte0yX71T%7m46xm`*H4x|{2&2`n?D8<qvKSiVxrP~R8p*DE2=nF($IZW'
    '^~r^B1WX1hKe(`RG%ShHQdd?N=c`vA_CQvyJ;Hh9E=voll#ePR3L^tmjEGE{XHar&U-;0Np6-RVtMHk}XjagxG@hQ0)*c*};??0X'
    'if7s~5t&XruMVTm9F>$c*orFF8nk>=QtVYLsyOxvBhnmIW9ohN>XdX;7C0zQzn4ZGHG`_+#)(G6K>=!%gB$T3Su>QN4`oEKSu@n9'
    '23}EVmU}NWlE{x2^J2L%UO<%2sT<uNkzgs1V=UX?#r8+mtWAg)@mhZUMx~s@D1LTB&W4k~v%^Bi4P*npKl{@(BFC+}C?u?Mjw05&'
    'PPr%~c={Yg9N#_#dY}C!o2Xtq+&FklEQ)WkUTQI3HSu_3WZYTBxFX^ZzaKPltiA`NcwFp3<<31Ru^ApQa=buoI$mrhWj0aC*qNeG'
    '#n52OM<p@3Mp4C?!F19`#V;|WqiVg-h(M(@XK>*|<^BC$%pl(Z&?MTCdX-kGUWt!mwb83KajZ1h0=6wyFP)GSF><#=UaTS$FJhF|'
    '-5CAFYf{!A3D&!kiL(aN7+t$|0WO$ioX{*l!o#A?i=|ahXjnkOMI|Q^*@`NLWk~y|Dp!v;uFOhD<v-B1AY5cQk*Lh3tRBsYw^vcJ'
    'visc!{43il%SR<e+gnk^(RMTGql&mQmw_tIow=zrQOStiM4?(ec4MkdZI=@tZPoVG<D;g=QB_|Ymund?MKbQm-_(6na%JVCiX|(<'
    'zxl4u926f>3SWV{dyuKLJvEvsAC;8bfL2s-ZUf9T&r4v;W%;6^s8%e!;&HA=vaF~ttIn*b<)f0~A-AH6;~`skD}L=+_4Z>aGnj%k'
    '=<r>S*Y=4sgO=i>k}`v>sN&3^rTVDquMYDYd%38*M}sZ5_Y{@pqpH051^$tZisxr$0v}pX={$q1ar;K~(v8~bDe-antefraW?B1B'
    'sna-vk#QG{H}Y2l5+W~APX%H`VUk#tgQMaSla8uYdJ(A5Z+~#9@$R}LUleY4OgHJ(in|6)KNC(?OeT;L7YkJytLs5H@#=9Yww;6$'
    '-J?w`+YUR<SJ_-bf}|K(@6E|-(owK}6BAAS$dUTota!WW3&q3=5Ll~;IeC`T&TcA6etx)KnVzeh|DihnNQ(EFbu)o&UO38duUl<{'
    '76PHD@b>=U!{x;TQc(GEPksTFjEM^KPv5*)es_Ctb7r0J`NMpF#N;r81S}#^=zOPZ-1<q19{D>RGfgTit9W{Zv7oDO8rLSJ-1S<Z'
    '-4LKgg(54x-CeJO7OC?1R^{=l#_T&8YmRvWw(5RxQY3A=ovd(AnLblFe6+GSRlfzNQQ<L0OL5OECi=jj=Dd)iN>8Q~mC5Z>_39L7'
    'uE;V_{?%?c8C;2!mKDOK_8eE#zM|kQbmi2I<@Ynyr)MOo7xPXmo_5iXX?uQhW*j}ktdRP%hn2JQ%Wof7ADyVYdtSSDKy2WcSqdJ9'
    'g`%Z~>t^v24zr?efZM^O{xn44%>Y8Q^Y`Dvk^cCz`p?&^=Py?t-w|x;Er3MN_I@!E+w%yS@wY5*J<~T=SaGWHcD{0QuD)<h%0&gj'
    'bDxXzxD1{Q15x;uZ!C0vdzqUk?aY5K<5HPZj_2bj?j8FUUhR?3sp#9~Em372TPHOF9qdsXiu((;lUaWIW99gH4v?b}htXx>9XYu5'
    'a6rc*V1{iC#S6PvW{5`x#lg!AwT1vGSJ<8GvErWmcj9<*dXx)RwkYn{T}XUYj(m^QElVWMyz{Thozw)u2xE2jm-@$_rQB)pXScYb'
    ';U%LT>rP9-`WiT((bCRBX-uBLIQ<SJreKu~$I0y2UMOrY7RIGuBlJ7M20LKJ-jo|29$KFpmIAFwz9VF?^Yxbt`90s3%Dd$Vtx3Kk'
    'WE#d{-Zn0r<>w3GK^Vt&%M(~y>*0bT(ed@-z3QP^I0y=N-Tk}{9RZNDV0isu-3k}U+Y`M&V!N(W3li_O-o+X5vlC1MFbCSt4&Hjq'
    'zpuVJQa$)Y{9(a1+&oYR&nh4t=4uW^o)PeswU0&Z6_%)TfzGw|+>^@3DM^O{=KHu$jRxG~%Bp7p9W}UiXl{A&SY`162PW3db_?tB'
    'Rb;zoPTOgPN9PSIv7ft9IrCnMtb9MwfI|~ZVVrXlzC&MrKg$+a_3)9Z@Em_U&AE$8al@BzQ0I!ZLXN+JuhA<rci<IwYn>87F<)B`'
    'ywzT{W{H9?%-z@Vr*6~_f~+!w`^Jkq1V?{bAH(ybF+STT664G%LRgQ3g}?o+lmN$EXtFVqWj-bl4&@sw_>y}7zFit~N&<c9CQZr>'
    '_Ju!*WAZ0T8>}mI8hCo8aqu`hHf<B^5qtduoTTfYz$KC6ADgyOEEZyUTfKf!%KIBc<8Ze;3%g*P_csc@s;->8QoZn`@#t{n*sS=q'
    '+25>I4#wZY=!)TW4{#z;DL$&&s|E45kFBUMM!>JuR=Ryu@TG8e^QPg%$j0GKIf0KjfGAWkM6#44zOUG1XR?XS<?Z<~fsYM<C}W9a'
    'X(t-sxGuk^$aPe#a|Co-)l!M9Y?buhJUn?>J9?k5Uh&T!*wjP8wKT+<ZL4(w6GWQ#{((zo(B7s<czqBS4zP)m58CJe8nriQBI|Bx'
    'sW2L?H)ym-G-eo$-WxQLHMr332hbS3K@;_gC#5IDXi~jF6Is6w?R)@Dx;JPdtG4MaGiCM$O=Lt`53VW3T#*uMiALok>ZF3Vf|VEo'
    'nAP6`v)U16GmKgLEih{xVYb4U_1^-s-VtWC>1jT=#C$p#k+BG8lP4+pZe5#L8P=x>Ae0a>i-mBd7@E=a)@z668kbM^LWX{T#DWus'
    'm24|RLkT17fea%Nt|&vIhv-%IMh}C2WqTQFVT3)=!w7^c$`E|ve)~^D2}NMgpV5Ps5tNVN@ll2IQE3&5q{l}S&WGNMVhxV9#j)=a'
    'xh;*^ceMwv+LSfymOt>}9i5v|D6Ce%vwgm}nxVq0FypBd>+UB;Ci3NR@n=&c4*v%7lt1j)_O>B`m%Q7CD1FS^x&4L*2L;FDH7^$|'
    '5Edldv2w*aXIN};0Y<R3vVejW71*yTr*2e^z7)%?8R*1JF2|sJRhRECud6?w6VBJkVEZsE_+;snujcZ7{HpTyk#N3lCY^z4F#$P)'
    'z09m1$}(qP;QcKpNcmt5&hv}Q?@#)5Uj@e)d4Qd#b@jI?_DWGT-?d6X)%vC`7OLjERwy!i{y{I^0DHw{ErYg8rKqfCl_nXoimKAI'
    'x~$UVmC=jiwWGawW#m5j!_ZvhD<dV{d}Sm{+e4^g$x3ZjBa|VlsA_~UWTpA2B(1?Ps#vmeYj4)(=jEcpJSDfN%j&3%*6P_(-af5f'
    'GMl0TE1KW4qk8o~_0X(n--HqN(uk8JpQDYRf^`ADUcU{_C-1L{#={5)k0Sk;!PyRvn@LeWeXKHfOUlIg=@cfO)%gvAf@$=zX3*jp'
    'FtryadCq|7^vz%`P(8Ro`)LC!=WXivk}XplE9}W{EtN-i3iMT)M2SSOGC{`9W!7!nV1FZF&V1VOW(aE%<aU*dqoa-cSE`2(Nr1%3'
    '<1|?A5gbw|^q2^-`q+MvH-Y=dD1EFSw;>~t{)P;t4;Fvj+T0d_&Nrh*Ie_(EKeTxRJ4T9Q;u55MFyHpnt=fxQ;@5Es_6J*a*D*IR'
    'D`s2sSNzA%*N)!jZ*>JnintB-??}TBbtw|ew|MlrGP58<CU!q*3%!a=@C^TEv37T+b{{fA#Xop6-KKu#0C}t7W``0a_(DHZtiAua'
    'I(MXU@MZ1wHIZf&Rixj|$7Y+6`@BJM@3o;<JUxlx%lyW{bJYve_4$wDCyCF5PCCn&xM>cw-**)Et;*Sj%7F(mQ27s4EX}*YNV++G'
    'E1@#*1vNiS*Ipc`Jh?0VG|hMIq??&wN9Oop6@!sI`SL{V#ys>N6A23G;>sRCd66b$EjYB0{j*2b+r71cz>y--eMGf;XDW{tdtsOH'
    'X&8U92<FLbYn8Bm0Y}I~P?dx8mA9|uA`Hi+T>HS610=PlDZ=Ki#&(p-vDse8(BEVHl(2R(Oyk?4>^8n8MdJg?Q46shA`@R{{iQHb'
    '+*1(w7>iS+oGkugC6Q&zbeGUaD$w&0h?44}`0jtxaOUfTy<?(S66kXRQO1yyr5s@&*f6{$n;5cln>S?z3X>6q7U@Wqas+F-F`G+d'
    'Hf(khBHhxBSYZLk;w22_sd;kUmKd3Ur!K-JyA7{RfHdWcUHHoR{e{s)W><b}tS~Cj%}2U0VosUvqcGmJqowWn(L}CX*uA?@7I@2r'
    'bV0<NG97QqT`jPZ#wWfX6`MlM7mZIlbho17TX~%2?AS!1JdrPs?J0~+2%qWzb(+ZuYpH*$!28UtbaW<K;USTRcZkw=EuGNm>SZN%'
    '1$%`J3~x(}6}}aCIm#%qNe7yAu3<Db)AS*sylm9)p#U!x-{y~e{Y_#hyH%j{7)9X4Xp(WceHD$t(%8;|$eH342`7Bjo84C~iJdKv'
    'B9$NPI0KvPp-eV`FRnx>29kut2K_hd2Y@eq8Z&de17_pa8S$sf0k;Ngu=k}~^M%)!2>EB4+U(lLf%TxDT^L?OF9_YQCnyC~Ydygj'
    's5B)VLbd$%M6Xe~iAPjchF|MRimX~|J;j>ARP$C;2CArA(HN-GewRH-sKQ<LVxcnq3RIHTV6X;NOjOO@HS*SAsH4v6sMKcfnnY3T'
    'E*k+!O%{W@u8N)`&wuijNNyI?imF6Wsea`^Synt$IWX2-H9Py(7v`X}uWVFUV#n<$o{H{IqN=*z8CQy|!Yy)R%BoqJS?-S48LE`O'
    '<MA4v()Z!kdY%!e(#=}6GW064R_*F~g;xB@)5_y%N!o66ZO51;zdeY7%JNZ3vJ7EVar6q$E|vF>DkrZ<k`-M0^pjlfII=<yefiz7'
    '>c#oxkB4d>4p%Qc5v=VFW=8nMfpjePpnGXAhM#jzQSqGoW0mKxWZCw9ue5`PvG7<kh}lV(KGtu~G^S2TDf3{#<%+`%DQ|C!ZRE^s'
    'ta=YBz5*Ru_ca%qgys&6c9g7Q^mkD4O=xIUim$HO!P;zBZ&Sr+O(v7uvPKD>lkePXTwd%Vs)Z!Ou|a&Hioa6Db5mQmSsph{JU1=O'
    '4PThzuXOR;^cHT4$ITGW&1m7KdfZatxusgTX&$$<cy8$yZo0?K6wl3U;bwT;Eb-i|7H%njbtfe(?_>+VrZtgaPFn1V?%NYZf<aMQ'
    'EQ;=16h(qbQCe(@;oB5Nf>BXgtcu}V6-9zsQCjSZ;oB8Of?-iwEQ{e=7Da+-QCe(^;oBDD4>GK@6XfREmZ&PO0yxI1*{T|z&8a>='
    'F9$^myf9vyb!8NuC1T#b92CBP-wuUmpXxtdYMeMEWk#T%0%qTs8H5vo!n0b;r>`DAy8O!%(I|X(J_QP5^0R&>c-F!9ebqM?Dkm=T'
    'I*1|{1S*B)ofa}!1}a<$F|bzf1t0|bU(CxuL!$hU>tn2jMs;O#Qo3yVW5@<G++JR;KD!|a4X@pu0#jlQtcC`&+g?AbTzxJHP1?;l'
    'hkgaxYG@2MK6T-Z95jA-%EDP&1r44x-`!?_<Y;m8PNCnk`)$zRedCFX%WogbLE|oLUa&s18XC;WW-5GXT9V#)$_s5_S6x#Wt9$lL'
    '-b^W;-o%(G-u3w1?fU#jse0q*K(|MOx98I*tA}67K*PHe_PY;GoYZP)FeW!UTX}s=j%*lXUj5JE4FcMual52R+ZinX#Z8Qzfxlb4'
    '_G9(sYdJFo*U_rGML4UX!Q1iK1xd2ufk-vBY_QJr!i&o5>oU+_klWEcy~(bI25s?^dzCvglKh(iuba6ZS$8^!2JcTEAFX_NF9}W7'
    '>zb2wA1by(gB3{^p3C#LRCFZb=?(8veEF&*Tg*!XW#Zamd<h6pF3!l&Vjsi`^~!^2RK9D<+ou$7vy3Afw8a;m)-L=Y$rh*Fa6LRB'
    'T5X@g7lq6a%hO`Rdvz8^iw)P?k~35Es1RqSQdp(@QhoBU3^cq*x#<>$Ggmv^;X6gJHz%aqn;0iwe5=?v_zT+{Bzaqk+gsJ$BHE)t'
    'zxedg>h+6~ysaee41RIwwrKFpV&mPJ#)p&s;a9A1pk=5+3N);E2BxSmR&n@V{m09dnLFZ9@jOnH4RgMDS1q@)d^=RCfA*}+++^aC'
    'efGrt!cO`!3(lO|c?51+PacpVBe&%Ty-V%Kr&8@?gk4DHpH~mu<JH)O`#pwR?jK%trdvz12W5oOf;*3)2kpX#%GrZ5VqV!`3tANv'
    'oj*S{l^~k5j|Q&8Pfy84L$1T|{dN$I+3a6>Y`Svuh3FllwSB4IMI0X3=|ME;p-#W9A2}ui4L(rj$1BrMV^|T5hVS7Tw|-(rE#AjM'
    '^p4?nE%gsv;WidQG>VU={_44Ky=g^*&CGc>#1_5L@EzUq;)UAz6P2q>i+>P{2GxZxCChM&QbL&0*Wy$VjpoZnhTgQwroG<i{tm(G'
    '^~&BM!UcPSXfRqZ^}ez=DMvP@hDT4{xph_9@ZRa?s+VrakPT0@)Jf5b_Odbk$gP~23P*0+p-G_^#?e&XKkGpp*{?ej;S(C@FINuz'
    'T>a$%@9QWWjqX;lfEzQXwbNq|4f@MxkFbAglMgD#&kOgLHMf+8`ymYzWH;;M2K5HfTspe^{<$34Sf+QI*xwAPtRNc=-!?X;&oo}Y'
    'k%7i<(rn?Ck+m8cUJ-h(arkxR>6yymABF3U&)YkwyAM>*pSRTDt6Y9QpM)9_FAg+L9FlN8H-q&d+)4uO#dJ`M(>%srefhdEeY^4K'
    'ili93AH=}9vo*I1PjIHvO7kScGd5-KQ{hxiiblr>979uieVsQ4mW0NSBZu1r2hkWl8mY4J(X^9Iid(;v7b{nf^POD6nzGWQ!FYIA'
    '51_$pDSm5Tdv&%4xAuO1d&EAK!mLStg5i1hvQIGKwEG~MW=2C)EjbCoiBUx^h1r*UhghMCiiBOFlbR|i><tdDa+rpr+{7a!4|9Ai'
    '4~uSPgc@4Q%(@J?W*=X-)W7UDpJ-jsA9Ds=`@K^AOATLo10G&jh)L}7E#Y`tD+&36vfxxi@#rp|==z{y@WihVs_{3(4=&Y?e5l-c'
    'z}w0RKNfneJebGG<2?|3aa!BU1wEvcuj|$Gm)WVqe`>Nuk*n}nfy}Z<XO|UUovcyfM;Wg^tzLN3^C;sg{)+%m0{s_pXhirg6412u'
    'U)rB+1)%BVWV?ztB?65&Z>noFoqAL4{TB&vV)-v^eY~zgb?W1xHT?JhIvZb~WCuCnYij^E5z@?<tuRydk8?pZVc$+Hn$`Wf4o<iN'
    'WYftBca=!2gdL)bNUVsN5*LZ>8ja9Mtb`q+9hy~QpCZtRi+ze%Q{rNuBG8D7eM+!?UBo`ccowl^pDmr%`N9&?X<f&6MnjG*jyfY2'
    '<DGA}T%zCk()ViOc{wY*{1ePcA!j2EGf#6{oP=T~0xn#)tQbvb+6NDOBRsVvR-+mk-kL~kEEo3_A{*UxttrD>d2cgh(LpCW4Qszt'
    'KRj<-IMBMwbPEg3c@~+Yi_0$o+U+v!e5LNubml9y_i9C;>BOsTpCuy#O($70?Q<`>N7HHUMLVxn$V_$Q)wc5^yGJ9^j}#%BPW(s('
    '>wfSIINsTHn^<!bOnPf=>PmVACh>i;+iA}0A}tb4RHwNW`bbj=VaC_xx7F(xrJzC?IW|dzje|;W_FZl~I$Sw6D;QN|Tj+kwsP;?Z'
    'N1!6TmNA?y9aT7t9f=C8QFimD;l#+s;Z3;_afpB@)HO%4l%wJIqupHIo*xtF+_;@+ku3EafaALSo+4+U2o*fgZB@(2I2hK&fF|vg'
    'CogM9?{k|XP~h19otIdm9e~1Sh2GogfzI@U_BOG?iS9@bY@+0Y^|1nI)ZU;`BhjS7Xtds-(IU~9VKjPg(CCq9tS}m*H)xE=_;NCg'
    'Ce<4>sYo<R7)`o2Xws2rT4u`Z4VuU<M0#*dF(itVGiEd@ACb~Y|8%Sl6~L_i7MRtJFq>h_+HZlmqdxT^O=Xz%-vYDV5oWdNX+F5b'
    'd^&iD(F14GOI&c>I{G{#yyCPl!nY@W8-%v|5Fm`uXnO0lLvxMGr+Xp8G{*3~Oc(~ToeT{njIakXj6}Gi42d41SJ@jq4EmMrWvGP_'
    '_CyaO5UwD@RWpu+1d6^S<0y?*W~lUSVr^;kF9|uj4<pY`PQU<ql5}7L4SX%=qtoQ0>tt6+VkZNLXhU_mSBDcRRgoFhrnTlAtlXj|'
    '8Ou)OiS@BD20!H33Fc1zexfiwAtM0K=mR_*-~o>i4%NjmzPD7K7*EKQ8)pGG6CFuP3nEl|fv}^sftCFULai4FwT=)PL4<lQ5b7Nv'
    'Oa&1dy+CMmgfJaMnCb<>R7VKSAi{Jn5T-josB=5bc99W|aO3E{afw^WhzAn*bmH;jU30(vr=f%*4inG=<45@z9v@XWAC+d|COtly'
    'a6Yu_D&AkLEslMc$ZcuNzN<ZW#mP&VW8i~rJV|~cHqdb*o-uSZ`)NORjT)2~naG#N#YeD_I5q`k<mqgIZ;%@q5~zDXjc~wjM(k&*'
    'P!3e%uwN1TnI@EjMmeaQgD#YVPC00tgCUfIK{){Uk)f<O28<Zl5zyYQ9o{e?aMdwt)S`o~j%*yJU3$A71CS#;P+Rebs$eDojfGXe'
    'bqy{`aco?IRAR6)*6rKAv0T_wER+Q<azd2yQv>`|8T^PGb<BKVzv7$kpT&;PBTD%h0e-3seu43&0{k=?{4~lh9pI<S;HOi5W`Lg|'
    'gP%cHcTk=w8T?X|Ur?TD8T`_eUr?T=41OkkIRhL9ihtcT;d<HP7$Q~Qucl*!RqhmuV_p<N9M2}zpzo~X{!e(Sl6ca!j~)TxsY&8V'
    '*FWB-<%V)2!bR&74M`U7!kQdaIUK26@g}RuQIo?lAXO{CQJ2G!+Eu*29@+i9t2zS$C(@_NSPlecQV;MPEPf}4DI-j{V%|WLD+F}q'
    'um#GLuMyxI?7J?KZ?OA%8gl`fd?DB%hc8g3v#SR9+B+tSr7=02Ic>^2DC<r69Yyv#DZDvty2AyvI#(DQD@u|$r%iRt4DimBi#v7~'
    'Cgd=8iBs<BpbaUNCbs8CM<rPjmpbL23fhx=ajdYvFeYjIK6#2DIQQ=PW3-U}>%M}dMMqhXRgb+ym+t&J_3Px)v!xG9?*v{V_9r1y'
    ')vv&<dOsE~Vn1;d{4<MxIy9dev|{P%($iljf1OS&-CFulEEFq)ER!A-1>ORvNkoarEP9T{8DeNoGa&c=C9!m7>H5<7rMog9Sp<X4'
    'ASo^?3ngWtq$~q}OKTF~K0y#(S~|OQbLn(X5t{g?hCk;&Nm7KVAi~oO-}$9$J;s<M=unDQe=E{-5a}HIH<M+rvDymxIYA$V*bE}R'
    'vviw%0xg{t>0HOatmB^=Sw~cFouF5qMz3lG-0D9WZfXzE?_B}6_D_bJRy)Fq#3MO-lbbUy(qCs({iJz?@=OPLs*-rBl&2oxnHb4#'
    '$YyeqMhpMu^eF-(3V|va0X=_WF9&;kqFnm3T`r8}#jz$tDL*a9PnE(@rFX;00LSg6Q7MB2x|FNZ!c~>UmX20w%2&LP9HdLRHnqsf'
    '@7z-yn-F;%3lXM#Q$AleoUwP`=(uRkeozC5Q|?X8a$V&F_mvgV2wd_Eg3ExSP*y;p%0@x$h=woX2mjD|-%ShVeF^U!d-f7OSgUC;'
    'lNCgqQKHx1;2_!Ch6E93lxU_NAm3QpyF(ClAVntt$gf-Pzi{i8JdmQI!MYl^-vlb>b;|?u5;QDav2v+A1zVJ^bA}VmQVU%V&Kc$@'
    'f`Rw2*nO1!s&eW^<>*U+tRNdVi?4$Xc(mpil&R`6{pEG_=W}A2IvIRepTbtSI%TT4OtCtnSf;_EjFc&su~<Kp9kjOzV(C(&l{x$h'
    '7AbM+!s&(7#lRKE%Qe)`KCT~oCX8QHtp*d$%)BOmX|n|qvrk6%P=qzf5FwS$I%KTaccFVIoi<%qvAC89D4kT+YE#iqh}w2g&M&EW'
    'sr9uZKh&STuFO0Y?>_K+NcT+wZ{Ox5y%uU%Q=^k?`;-f~dg%tQJ}3{cUr{1ld9ag`GHuENcWo3!)&v#=Mod9qL15xn18!H>QpTc;'
    'QPfi5Ew#@tF26r11CoWtiVFuiuEm0s!albbDtGRShs3+wrbv_cSdh{_r0S)cwet_;LPDEhC*8(Fc2pe>9nTpYkDG!#vi4s^I_x1R'
    '5&6a=YXep&#hcPmNbCE13~7CTFw+_PkW)zO`hP$8&4_So9tYk!hRtNmW2b3j+j6&9j_`#LRViong@C=wq15&5$JH0dYe%OAn+vbR'
    'wauO26jph4+$tbuIuerNLy}^_LXcuf2^K=*!^!&06Y)~=yH}dnl5rrWlr$fb45J!`6iZ4vhg6%Nmk22hZ5r7>@gTu&So?5l`R#Qn'
    'D=rHG0=Jr2HfGgn(+&6}#!BA`4EiwVlM$q;e_(Ca6(`0AOZ$t3aZ#*%f>g|~!{_(xs9rr#Jv1xSDPvS|)n@Prn}XNpmeV%wgw5K&'
    'UcXI(hsdaQ<{>J)SNr_?`srhpxm)6OkT)&Gl?o5Ed7&i*dq%}k#`X<Tx`)?YcN7JC%QFjCdvTI?vk(l=H*dW9cz;yqik0CdF?b%b'
    'F29%HigaLTIyn_<P4}+$>TKok;!027WH?iPfB|a^J7!l8;L><R9UR`WKAXTl#g75WLW&pvcl;Nmcq^YNjurOgx0cGIJ4GE<n-s}{'
    'F~Ob7*tyKQjT`K5M4KC*aJ<bIdza*Pm5ZaJjr&)shYyLy!)c@DSZ;+46RV)dfu~|4-c7@quY-B0-GTy&5&5SoMm3S$w#3Lpxscx@'
    'mf<#hmkD$!)3nDlJ2p`$PvnbZdz#sgf;b0A)A`5uj{C`tGHny~MH9Y%jMB%~jvF!p>2JtT`uHwvEqy51Ed!uNZ#@j}*24<aBkz_C'
    'CmFsc!|pxnhc<7>ZL-DjatXHU;w+9?oF2|}#8{d8)UDc!Tj9=c-6KiCmTc25oozfBUX}a!`Pxyo-QK93o)U?~_elNPntl-4t=mJ9'
    'VD;cfuPZYPGGxM>y=IVp6`A1O^qa-n-I?0`w~Y&D#mdC7(5*;=BWI#0Y+ke%qpB21`+lw>q|!-0*Cb|_F`u&fVxfBRaO2>yKtU=Y'
    'OUQP+YcUisNht^~n}%1J%8shRk6Cxj*=^ju!8KSgD&NVqATnbOv?_5Vs+2D)j!n9(T5-0z7MPF%M!5ddC8kY6F#%aTo|ss(%T=H#'
    '{|j?&GR4~apR036DhFTIUSAUkqllvDcRS9oGbeBM!t{q%`GpQ{boa5a+Wo<E)eF=0`H$jF54SJ6TV~C~+h!a41GKS0I!E<(zH)Y<'
    'a^QgsRB)wbxNUIU`{pEG0j!M5z^qz+iNhfX*6P-KoYuCg5&DF$xAx@A6SW)j^+%V4f<n5u)CW*r7&frXFX}rhM47tiJF8e)$nUU6'
    '*4w@HJ%A%cr2B|!_s&!vE%w46N<%g~?;`|mf!SVWhL6y_Xg)Y!dHY%}!l<if=oM<XKXK9&Vbhyro?PYFY%gT!`*wZ_|8_D2yO9~n'
    'Zj-YvfO4lR0d~R-#lI9LihBy;ka!d+C-5d6CzHrBL$XU8D@GE|xImP8jIeKP7~Yai4B5HOo3a9j#)!g;T_j66g7w{)%_TA$HaiKC'
    'hf+oq-fl9oSe%OT1gnuN=l2&z6PaE4v9ZFaz{57u1<sr@-T%OTt{p9H&yOZ@<-+dWg|axloGuKNQ>NohxjF>;H9qnEXhG<)oU4*g'
    'JA6LJETzm4?>I*~ykXC`ZdPq;e>ut(Y=%8n+>`%K98XS<dc;Y;Lzy0sY1gCUG+Sheb^G8oa^kCUWHGmH86$DV_N#IymD=!C3)6!g'
    '+Y5#5#lpB0XoP+z*swAd4r{cuvrrn7CpJ#MBe~%_1$$F&cz9@iZdeMmCi#w#fnDy0xa+s2@@_d3+9cmeb<OtuM!SS0xZkJ%Gy?mL'
    'ia;Z--)Prpg!UU1p*J1$8%^@ck6WAsV_SPLA9=+p02l8-=|gY}bK1ri-K=7*9-f@T=QG&vT)>2e^K-%z8W}6o{KTrtn_u7`v8Y;e'
    't9TGL6ZjB9W$+mN>@W3?KUXi#SFb)4kIF&TnCi^!m4!(}JgvlzLX|{+WpH?KxPJHN%A?alF#%aO!N9iN!?6|F_Y`yf;jh<TU9Frx'
    'A^`=zhUd2^NiT#Kiu+(PdhPz(<;6!(t^Vih)$^AtkMD?_BtJIqCybDS^|lv*WyfI4au4k`eHVq-|Je<>EwytusxRJgltQHi#4$Rh'
    'yP;`_20KwOBjjh`8F+ueb~4Lve`H%92N*t{cZ<<w;RUT}@Sqju%4c>BeXahjO<>gvPwNM-cj3NlrDrURjSmfpBhQFY`feOR9DPQN'
    'zT4$77Lg2q8X1A&?sy~OH~=-;9}~tfFuW}>7N|JZEf+=+vJeBc#x(wppPi|Pgz~cSEFG+CrlRLE^7S`~q3l+H(qj~X7o$nWrSVxZ'
    '21{c*3nFKVQ>6YFcFo#XE{UBjk0O;HSo(oY_E099P<4Tdfh3{KicYy{uAZ+M3WNkiDEpeBa5r}J$#}Ft6Uxq|8RDnmx$qwspZ?GJ'
    '`+q<B;vdKE(2!lXJo~cPFc`8P`teB#+ZG*sqpZWPOq=bGG?J&`+1}naK2gq(7V`-S>(QePxla*mQ^R!RrJGA1em(f>!KKAtXV!?+'
    'ux1%0C^x3Sp633U1djqf53C7jpW)@+M0g7#R3esdpkn_4`0Lf@=jEWlj^Eq|SQ$myMX~(xkQ@{`INzq;9)-6;8<##-j~`wB<%wt%'
    '797hR^xsU!JD;;7zyN(Kib=hP=4!96aHcDrIJ;lNelInCTkf?8b9lcdg^H=8*REcNB)Ry#)>2|Hdp(nCvoESYK9Y?&jfX;>ETDS#'
    'ejQ`>x+v8b<{*JuGG-If2V8COQ>Qz{jJ3oY&!1POpR(gz^}@8!wT_Vq&5L*O{mDPk`FR<w=Ul8f&QUe)Ual@ak&ep3^nT2g19$_G'
    's4O2<{rPnLr(@Dlned-(>WUeiho#}8gT~C9%m3Dyz!_2mDhMelQR^CuC-698%b5}L8xKFM-@V{l9g(OoEN5rPyNngh4)ri~_j${m'
    '`%+Mm=Pk|m4XdHj@B~RwEx$d{YgBH-Nh&MMs=0Q(GCe0nR{T|T*46fC1&f%$RP%kR3{+81RAZpR{H&*EWNCZK3y627?Rekw=Ed^6'
    '+mhCx!w(o3`eNdWhsr{2KU#ZmT;3WqEjM5fPt4+=!l(pCl_-jh7DPZ&lf_{4K*bmvugm2tk=VHk7wB41l_)BF5jOKwq7@%-S$Ck<'
    '*u#RO@;xoNs8)2fC@P)5O_U`o|7xc*Ss8q9k%fxH=Q}}_@^?I*t1W#WZq3_{K$Z6Q7Abnwy0^sAE41QIo>m@DOVW0mYdc<}aAz|H'
    'D$7SD$ufjd#n3AS{X1SijWZXFs<nn%%OlkYSz%<j^8Qif<P}LX2nV}<(pfyl4C>hF+<jFd$uhLQDp}Ps;Av+0-LdM$`Q?v?Y99_)'
    'FFX;9%E5z_f9dN-qWD7&!|%&ZQSrX@$12ZX$=V0|-Qyh`0pnTGl&<;O&h<)U6gx`U!)g_Xr(@TI#-)$-+cS-+Q{0ace`Mg{Iui`2'
    'IpEgJGqX`{O@wY?nYwjfb089q@QilU%*8mxtJp6gWKU}cZ~t~y6{C>~di4=G8lZW~pQ*kzZalC4G`akKwtD{Zmw*Fmw7MZa;1BfV'
    '?2^GCz5htzie^9h{raJQ70Lr@R1F1-5%|5!)5&phym%Opk))iw9^|HYPA27)GQ5~Fy!jT*3TV<;5?GeO{O;ZPT>_^H=}|7IarvFa'
    'F|llrAidR4{Ch_uA#w$|G{c$CD&ObfJ#Bq%mKkMn9NkTxyrD%Kr{J>`*AP>yfp3nUpRZg!UcEe7zkN+468~DuuPlS{TzF-RyG7vb'
    'A!=0R&b{iPStzwjjcoTw_?aV3iWAX_yCIJiZG(&C?TKC>vE4`VEl5)C`Ss$Acs(J9S9n=G&`wVj9y^|YUww6?dhm%NUMRdmQVN_H'
    '$Z$*HMmG>yvqUv17PVJcqRyu}>Pqd<-16eF%Hjj=VTnZJUq5nvwcSd@w$tifQ3+uY!*e$(XWmCReIih~Id%p_K%M?rzMg_-F2<Ir'
    'a`o_$>g0l8RJ_)gL-d%}n&DHZMn@PFJl#}g?m%rNgdkj>V43NGB1-P<UkZKCC{!92zTx$?IRufrQdEiUFsQ(Og`SyP8R*oF`azhv'
    '%;3K9;tsK(A_@ZW+WzPXllkM!Y3E4HQ(BkXBNmiLk;(!+pTgh%R!TrJr%-nR$>Q^~{Vgxg@T4>V-!6?grSHTsZPKKE0n9j7u1dJS'
    '7sn9ELMup4n8rWAvVZN21X`xuxL=ul-$gw@XC%~#7;{*Fiz=E6?b?E^H3n%4YPUQFX$Go}9W_R10&2JPM`-@3j(se?$qk94&xn!J'
    '3YPsGbcRIAhtkJtKEoM-^cgWqAM^gl0&QBm9l#jv%bLQ<ip3$39Do{~V^{%S<wPneP@`i25B49=4*mVmX<Hl<$e)CAJvwGoGFK#N'
    ')0u&l_xGpg{(k06Fj&zoQwOhnktuU~EF}=Vz&A3vE&rH%`j105#c_p{xD5C+5dOg`GB%AjV(n74aR2Y~pZ@3EA)&UQFKdHC0A4~r'
    'jM}7q$FboI%(ZC7K(ig^6z)vS-2UU(o&TA6_>aY#VvV?$nG3AJam%2tnL(*ztZhUJhLPA9xc$ud82%u1r)dMCPbGbVbu0zWB=`5T'
    'SO0$Pm%raTB6vO=2w}kMCkL<U@PiE<N2oS>JNj3{--zDR8A-~?^H88dfM`}glk!TryuM!FKO&kJ(4@1Nba{<Tl*-?WW`;!R$kHyi'
    't;3r(^o!<(L@77J<p%j3!nq+)a&p58Ox4Si%kOSOJEEtPjSB}pPaXU`b^G(w^UqT!KTka%*9Z8Tvdar>9#QiXen^KRwr7|sX>_IG'
    ')r{hPfWM3%9Pa}>SLMH=oxsuJa-^T9e)v4a{yZyq2%)#098Ags<NYL%&4~N$=c)6bCl{rl;v5b9pyIhb7AgZ#xp=DAo-Mz9C>&K3'
    '29nBv0Yy7QQE35GSFbT3y+f4&VBRd#m4c`yU$7Mc^9W00>hsi*&r?r6PyO<F@`+%CD(1zx>K&Y4qWPx37Q7jU5Gh|K8J7;dht{xW'
    '!q#E-|IbtRKTqEIJas`FaHQ+uusrtOFlfwA!%7k^j*AH8jT{`%<tPZqp>46Sq9MmI`5Gtnx(pmDRwW3|9nF)|@Ma_Dj7TsJIq*wj'
    'S%W0M-LAc!shmC{4gg+i<AW4)z<(A_`6`@mBFjfFmb047who_ihus|ne-Q<L<MZUL&r>(WVeqBj)I?wU1Kt`@y<gF&Dpr#G-(PP1'
    '?=R00)N!VqV00#*2wg3G*#UgAq`Dv6{gt3HeFKyY+8xz1H^EhvLgXPgqH*j%b>X>qJ08nFz&sDzZTR6Zw6tO;_TtHHp;5g153ASa'
    'yEz8a2ws}MN>xSDr?ETil9St_iKI{EWAIpkC6Yd^D#UBTZ5a_sKX6(A{AM7y(j|S9#!_^QYHZ34ilfhnQTmwuk=v3M#{j6&nzh&~'
    'eqcx(14fL}H+h#~ar7B6T0sHmuN~enAdUf0qa(0dD))Cigh1u~s45WMatKy|FtFa^$iA_O{o+_4IVvZtxq4`}GCy6vcugE1l7WC%'
    '-aHx33RZ+Rup>t8<6Q0I&EUOg*WA-s>PPWDL}g+ayypAETa^n}1#?efA|+lZT3&IT@ZCPf-*a0^y9?ioG^9X}juCvsk%@eHfAPQb'
    '0vY)vsV>2a_)|8!0~^zb<K>eiyzo5IUmV|2+FvLO9G6d$^1?bF`}3phYvn+yShus~)1=%iI<owDF)v|sK$dC=NYfslD3|{HA72UF'
    'R9uRblj3u7N+r>(7)h#+s?W<V?G(+6k)-3Yn!E}-g!3xwpgWJ@^V%d*JA9H<8};V6_LYS*1DcdusyVX!n1rzbQOYmf9No9<cfyAU'
    'M5&fE`DF@a@#90HlwVVx!)(cqi{^(!sb)5{B~zRbuP#WG@@uZTjpgDV;rx&&)fZw>%7roU%K?Z|ep-;9Dup3En_A5o+)@}FEl%tz'
    'mh-~b1tCpllh+CJacwV+N)a&7rCgO3uBt4yD%IWQ+zymV6WjBnqoUb*bSc-S20Qtkdx~Qdf!r%GyRb)?@@-n8k-eqz#CT%wzER=!'
    'h?DM9lR%tuPZB#(*i$T&6QhOvU-uOh@fHKgGYBpNib7cdg(@2b(YrKyD$J#(N8`%Lr<J#NyYkTK**J|6qLG}vDKTi<;@AL1XuxUP'
    '5$}2u>&JG|9kp9#__8O7L}{c{^G3EYpud8KwlSc$X?}VGZfl3>O|~FzK$LP*C^uCKJC(}P^tA+9s*2YWpi0M=_V{gC|CRlXaDGUY'
    '@-sYs&N_ROofFQGlcf?(c^pSJ4sXhhD8gB~bScktkf$n%XFzkTfaZ)OMmFT+s1N3sY{=1B)rf6#`O7eIJ_5>Hr7JWslHHKa<fN=q'
    '7&cO;+|9uHNsR2<OS`g&Tt&bhsM9&u1A68TUXq6U!w+b>5rsgNjDULQI^OII<y;qv48DH+8FX;}@=%mVG?dM*rvn^SIUECHGy@zp'
    'IUMPI8P<hua@6H;r1`Bn?(4h1ALkqg1Wu$+6`nu@W>OFE94vk(hbbdWxN25_>)O)jU*xa_%9O7W;2W%TE0S-p#%)?x0(>`)?vun9'
    'DAU<h1AGJh%ms4}_chn`psY9LcNE$0r10jnX`XUWt8<01v7#i2bJ|qL%mD9985$c+$YJghr`*#)8`2U(5Nb(UA_+RyuORj$UmPp!'
    'Z+4a!ZB;z-6hUzA-9s-w@k&~Blm*d3JXvUoPj3!<T72|r@z|%ubDtJplH8f+PrJgPVfoi2lyfur2VU$d={?)U5Ab#bKR5>Mqz6(m'
    '<Y6<u99s%w5ovkY(%r}n<`j_~!9NeVDBnzfTD+XV3<g0c!w4ZaH1rdFg;8K%CwCMUxNasLf$5FlGRpSZr#D9cJO0PQr#A=j7xVH4'
    '0@ZbcqJ{)w{&!3YyXCK`-d|I~r0l>PS>6cmeOi3+Y4P@_Hz#1G7O$f|-TJh6k^My80BukBj;BJ9)yDr$COCH{CgTM)&{n-)rTuTw'
    '(J9{OT&?@Gc!ezw7}Vm+geq^@#8Ni*gFj_Pa4h%}=Gk{+9rWP%=WuG-fG>uJp1{ZdJsZ8Pgy+^DlGU-vfx`%Wd4;#TpWYlo-8}?D'
    'd^5>ZS^W6)7Uk1}F!{?5S5xV{XozqUW(5AcoKP+C@YJBN$xqN^1o|A}O}{HMSoPO&nc!k^73F97t3?klfadbfwk(p+vWZd_3;})d'
    '+DQc^avRM5;%RO>&|JR!EhXZbNq<8yvHe+#{RmsxZhQ@_>w@EFvUtNb!CAKVu}_~C58`Jgo|E{`f?z?=@%zIjyB_4oxm#QFx9*UX'
    '@Za&}W%h?ZICPC-4Je%Xg-?s;an9%H<O?68Kedjp^+wA?DskqRYBBDB%mMQkGT#Tt=LFWs5jz&&IazUawr&Qi{T*hp0wY6<1;+gd'
    'uEFVqDSjAs*x72X71*XssxP?LE*=j``ZE129-q^Jm|c%!mA^wJoTTd=H>w++hsc)2o8GMQ@YXf3qMz7YKy(zC;o>da>%R9VX%V-s'
    '%ZRNj=Gw(|iB8NkYWOTVurCn#&*Hsu>c^y8yfP>3w>BO2baT6n^1)M0`S)sFge5F?U7)Lsp20nSJi>$EF&vb%6Jd+A$%!X?)NAhJ'
    'R;*KC3aiKAHoo93@bkE_U&aH&JnrpR$S@B`87A4T9d*TJZnbRk%~P`8;s_`~f3dxklI^9$cbqFI8NP+ip$;EJ3pp)bjqUJABeqJV'
    'MQN3=6*be;9&)RGJ<=XZ_GlxmVQ2QS3;$K&T7Da~d=CAFg@mWn^YWCsxtq0~$js)ingeUmP}_*7p-H}D+{5*Hx%G^%h#y<JWuaML'
    'a(<_`#0vLWFX2?(#zpp2?xt;qXR7(ZH%Q4&J#T(mdW86I<Gy{_b*A2&Nc42kH4nrsrorFEoAIc0gymJGpDnS%FMSGDId-#p{A1<L'
    'y)IsZ1xj6E0%azUv?qW?pvDw`mAAnW%7W3Og2L<IAw?()Mvqp+##^DGtY8*dDkw}j6fCGgDyTI2{W;N+%7sLg<V;l2OlZC-t_}7x'
    'O*9jYGEq4bT{IJ&GSN5_Lo}0sDZ$i`AuW{@tiX&S9Sf}WrE5#KmVRvV@%wLd*M-;W$6mZDepcHz5fH#K*he7Ey9_TZy<B>|^kV6$'
    '@X<LqF1B63pK1J4$3Llf@sPE2=hvxUCzqZreOP)Y9EPo9OJfcH<d77v`7!jTp<rMIZr+gFWG4iR9*KrZ$)+`!<#nae(eJ-4(Pwu8'
    '`1w>RJJo&Rn#hFSoeE$GbRqj9^!!xA3;(67OHY5D{B=4ZXBB0*R(TVw@St7v(n@141Os%MVY&A&iKR13*O$&O-IavOA~2W-r7A8k'
    '3sulU6|``L*eMFq2!gz{bav_H(&=7<H1SWZ*)ZG+EZtNP<Y@-+JhPNNhnXY*jiy}<f=vg(&ar<piT(y~ZH4@t3?K@$83cW2={EZW'
    '8aqo<T6+T<ZMUtFWkq$^38urQF`aP*=;}WobZQ|m=X3?=+CLw3nxKmtSZ44KD>c_<{!!)H+?NC1v1c#k1{0aB{xm6zUDhvyPg{Fo'
    'gT(jGCGvH97?3jj;pT9eAzLU%Mvt<<li9w&yJrDRkRoA&N2igE!}P2yf(=lly*ZK|8&y1?fM$S=A1ZyD_zGUl3gyM9LJeA=OBVo)'
    'Y~A|Yh)`ZYaMc!BBE}TEOO`NZW{?@o*VZ+d_%D>1OLO&}T*3wxY|E9xrx`GhiLuhR!j*&ZV`S+H!x~P-iSfbG{$fGw#5KuM0|h#{'
    'B|n}Yo7k1#Bb1*{m9m3%mf4jb8!L<&V(qR=lrmGA%uE@~XvJ*QOZVrSWiZ=J?L9VIy>q{M=_aT9`;oPxH%`B+a0-qOc2pZ!)f`zH'
    '=mMx?p4__4PNFgOzIt^k+}W{f72fP%$QnCh@|IH22Q9MoD<)b4l*&)DmB+7SK{3FsaBF^Lv8!oo57TtogK~GWdT2%>6l}}H>yYt6'
    'reUezRn5A6+ugK&MJ$jeUCL4ouv8_nq@Eq7(XwChmuP<$K1z=+WoZOhs*+d+Mwtq*)FiQ_#}W(zHGic`Vo4tk;<a4!SB4~(bmLHi'
    'f=x+cnW8L%f=x?eNh@lqLBX1mSkja`EMYfL{OhiX1plp2o=6xT5hH0jQZN8cp*S|)@`zXf+a}@ALt?z4A#7E7Y^hnmI~&4QlgE~r'
    '1_L7&+qP{W+!i0!?}y)pkL?>Bb-w_>hPSP;x5fVo7@Te21Yh#5_8okxxhp@qZ!G?IQk+llE$eDuf<>Dxm%a;JIjr_2Y=2T5D{b4>'
    'ff&HG8D2A*Uqj19t@0%dhB^7|h4DlnOt8wgU{(k0jqE!C{axi-YV%uK{BLQ^Z|U*B1%Gu@VP|4Pac}&|!h+gs^WU#wsytST&kSpD'
    'mdZN{qa8^RCT!zq{`>8v?>qS(9+x(ji~I8vg^s?*y}a>>(L%WsZ8XTdInLJj-y<_;kL5?>e-Rd^GrF&kaM8y9W~#|DS163dpLzq<'
    '>85?-<Gb_4d}64yV^{pInoXt~^X1ac@8f^fYJPP?VSIZrAKx6|#rVboJ4~1MjTfMzz|Q#J#l0_IE{uN9`2IEDk=|lEyMc0HY{#y|'
    '2B@Oi(U*x*WJ-JX7Dw~J7y7Gx9~QP#&j0Oig)-QzM0Q`fw6_rd`$j-&|FN&QV|Os7(*FBc19#nUF1}4chsxf#@tgQOaG@6Wj^^WQ'
    '5_YkwUi(nLdm-31dbRJR{qLzAeb4m2r*-f>9k&ktJ-ritSWCY0{(k-Pn`}ql)BNx8&bslxi9OqYnykKf$Nx_JZ^9TGcQ4n^A7xNG'
    'u(a47ta1NJ{n@z=zi9cR{JKN1*wn51{!;bo%gXt?wNv+NA5L{7;8fuI3rA}&4tMl@RKWR{jmxKN=UzhV<9J{Gum2CCNp`;N0s;U'
)
_snap_cache = [None]
def _snap_channels():
    if _snap_cache[0] is None:
        rows = json.loads(gzip.decompress(base64.b85decode(_SNAP_B85.encode())).decode('utf-8'))
        _snap_cache[0] = [{'native_id': r[0], 'name': r[1], 'group': r[2], 'logo': r[3]} for r in rows]
    return _snap_cache[0]

def _display_channels():
    raw = _snap_channels()
    out = []
    for c in raw:
        d = dict(c)
        d['_group'] = _plain_group(c.get('group') or '')
        out.append(d)
    by_key = {}
    for c in out:
        by_key.setdefault(_match_key(c.get('name')), c)
    china = []
    for name in _CHINA_NAMES:
        c = by_key.get(_match_key(name))
        if c:
            d = dict(c)
            d['_group'] = '中国/China'
            d['_display_name'] = name
            china.append(d)
    return china + out

def _vod(c):
    name = c.get('_display_name') or c.get('name') or c.get('tvg_name') or str(c.get('native_id'))
    logo = c.get('logo') or ('https://mesh.vstvip.us/logos/%s.png' %
                             urllib.parse.quote(_norm_name(c.get('name') or name), safe=''))
    epg = c.get('epg') or ('https://mesh.vstvip.us/epgs/?ch=%s&date={date}' %
                           urllib.parse.quote(_norm_name(c.get('name') or name), safe=''))
    return {
        "vod_id": str(c.get('native_id')),
        "vod_name": name,
        "vod_pic": logo,
        "vod_remarks": c.get('_group') or _plain_group(c.get('group') or ''),
        "epg": epg,
    }

def _live_m3u_text(port):
    base = "http://127.0.0.1:%d" % port
    grouped = dict((g, []) for g in _GROUPS)
    for c in _display_channels():
        g = c.get('_group') or ''
        if g in grouped:
            grouped[g].append(c)
    lines = ["#EXTM3U"]
    for g in _GROUPS:
        seen = set()
        for c in grouped[g]:
            nid = str(c.get('native_id') or '')
            if not nid or nid in seen:
                continue
            seen.add(nid)
            name = c.get('_display_name') or c.get('name') or c.get('tvg_name') or nid
            name = str(name).replace(',', ' ').replace('"', '').strip()
            logo = str(c.get('logo') or '').replace('"', '')
            tvg = str(c.get('tvg_name') or name).replace('"', '')
            lines.append('#EXTINF:-1 tvg-id="%s" tvg-name="%s" tvg-logo="%s" group-title="%s",%s'
                         % (nid, tvg, logo, g, name))
            lines.append("%s/live/%s.m3u8" % (base, nid))
    return "\n".join(lines) + "\n"

class Spider(BaseSpider):
    def __init__(self):
        self.extend = ""
        self._port_pref = 8899

    def getName(self):
        return "HSJ"

    def getDependence(self):
        return []

    def init(self, extend=""):
        self.extend = extend or ""
        try:
            cfg = json.loads(self.extend) if isinstance(self.extend, str) and self.extend.strip().startswith("{") else {}
            if cfg.get("port"):
                self._port_pref = int(cfg["port"])
            if cfg.get("verbose"):
                _VERBOSE[0] = True
        except Exception:
            pass
        try:
            threading.Thread(target=lambda: _ensure_gateway(self._port_pref), daemon=True).start()
        except Exception:
            pass

    def destroy(self):
        with _engine_lock:
            gw = _engine.get("gateway")
            if gw is not None:
                try:
                    gw.shutdown()
                except Exception:
                    pass
            _engine["gateway"] = None
            _engine["thread"] = None
            _engine["port"] = None

    def homeContent(self, filter):
        classes = [{"type_id": "all", "type_name": "全部頻道"}]
        for g in _GROUPS:
            classes.append({"type_id": g, "type_name": g})
        return {"class": classes, "filters": {}}

    def homeVideoContent(self):
        return self.categoryContent('all', '1', False, {})

    def categoryContent(self, tid, pg, filter, extend):
        try:
            chs = _display_channels()
        except Exception as e:
            return {"list": [], "page": 1, "pagecount": 1, "limit": _PAGE_SIZE, "total": 0, "msg": str(e)}
        if tid and tid != "all":
            chs = [c for c in chs if c.get('_group') == tid]
        total = len(chs)
        try:
            page = max(1, int(pg))
        except Exception:
            page = 1
        pagecount = max(1, (total + _PAGE_SIZE - 1) // _PAGE_SIZE)
        page = min(page, pagecount)
        start = (page - 1) * _PAGE_SIZE
        items = chs[start:start + _PAGE_SIZE]
        return {"list": [_vod(c) for c in items], "page": page, "pagecount": pagecount,
                "limit": _PAGE_SIZE, "total": total}

    def detailContent(self, ids):
        out = []
        try:
            chs = {}
            for c in _display_channels():
                chs.setdefault(str(c.get('native_id')), c)
        except Exception:
            chs = {}
        for vid in ids or []:
            c = chs.get(str(vid)) or {"native_id": str(vid), "name": str(vid)}
            v = _vod(c)
            v.update({
                "vod_year": "",
                "vod_area": "",
                "vod_actor": "",
                "vod_director": "",
                "vod_content": v["vod_remarks"],
                "vod_play_from": "港台直播",
                "vod_play_url": "播放$%s" % str(c.get('native_id')),
            })
            out.append(v)
        return {"list": out}

    def searchContent(self, key, quick, pg="1"):
        try:
            chs = _display_channels()
        except Exception as e:
            return {"list": [], "msg": str(e)}
        k = (key or "").strip().lower()
        hits = []
        seen = set()
        if k:
            for c in chs:
                nid = str(c.get('native_id'))
                if nid in seen:
                    continue
                if k in (c.get('name') or '').lower() or k in (c.get('_display_name') or '').lower():
                    seen.add(nid)
                    hits.append(c)
        return {"list": [_vod(c) for c in hits[:100]], "page": 1, "pagecount": 1,
                "limit": 100, "total": len(hits)}

    def playerContent(self, flag, id, vipFlags):
        nid = str(id).strip()
        m = re.search(r"native_id=(\d+)", nid)
        if m:
            nid = m.group(1)
        else:
            m = re.search(r"(\d+)", nid)
            if m:
                nid = m.group(1)
        try:
            port = _ensure_gateway(self._port_pref)
            gw = _engine["gateway"]
            gw.ensure_stream(nid)
            url = "http://127.0.0.1:%d/live/%s.m3u8" % (port, nid)
            return {"parse": 0, "playUrl": "", "url": url,
                    "header": {"User-Agent": "Mozilla/5.0"}}
        except Exception as e:
            return {"parse": 0, "playUrl": "", "url": "",
                    "header": {"User-Agent": "Mozilla/5.0"}, "msg": str(e)}

    def liveContent(self, url=""):
        return _live_m3u_text(_ensure_gateway(self._port_pref))

    def localProxy(self, param):
        return None

    def isVideoFormat(self, url):
        u = (url or "").lower()
        return ".m3u8" in u or ".ts" in u

    def manualVideoCheck(self):
        return False

    def action(self, action):
        return None
