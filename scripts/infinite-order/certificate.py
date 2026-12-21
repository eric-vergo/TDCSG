"""Exact search for the certificates checked by TDCSG/InfiniteOrder/Certificate.lean.

A Python copy of the checker with a search for cuts. The arithmetic is exact; floating point is used
only to choose cut points. The functions below are for Z[zeta_5]; lines.setup(n) replaces them by
those of ring.py for n = 5, 8, 10, 12.
"""
import sys
from math import sqrt
sys.setrecursionlimit(20000)
phi = (1 + sqrt(5)) / 2
val = lambda p: p[0] + p[1] * phi
def sgn(p):
    u, v = 2 * p[0] + p[1], p[1]
    if u >= 0 and v >= 0: return int(u > 0 or v > 0)
    if u <= 0 and v <= 0: return -1
    s = u * u - 5 * v * v
    return (1 if s > 0 else -1) * (1 if u > 0 else -1)
add = lambda v, w: tuple(x + y for x, y in zip(v, w))
sub = lambda v, w: tuple(x - y for x, y in zip(v, w))
sc = lambda k, v: tuple(k * x for x in v)
mzi = lambda v: (v[1] - v[0], v[2] - v[0], v[3] - v[0], -v[0])
mz = lambda v: (-v[3], v[0] - v[3], v[1] - v[3], v[2] - v[3])
conj = lambda v: (v[0] - v[1], -v[1], v[3] - v[1], v[2] - v[1])
def mul(v, w):
    r = (0, 0, 0, 0)
    for c in v: r = add(r, sc(c, w)); w = mz(w)
    return r
mphi = lambda v: add(v, add(mz(v), mzi(v)))
lin = lambda V, p: add(sc(p[0], V), sc(p[1], mphi(V)))
def nsq(v):
    y = mul(v, conj(v)); return (y[0], -y[2])
le = lambda p, q: sgn(sub(q, p)) >= 0
ONE = (1, 0); ZERO = (0, 0)

class Line:
    def __init__(s, P, U, N, word, fwd, bwd):
        s.P, s.U, s.N, s.word, s.fwd, s.bwd = P, U, N, word, fwd, bwd
        s.B = add(P, (N, 0, 0, 0)); s.nU = nsq(U)
    def valC(s, w, u, x, c): return sub(nsq(add(w, lin(u, add(c, x)))), nsq(add(s.B, lin(s.U, c))))
    def valY(s, w, u, x, y): return sub(nsq(add(sc(2, w), lin(u, add(y, x)))), nsq(add(sc(2, s.B), lin(s.U, sub(y, x)))))
    def corners(s, f, x0, x1, lo, hi):
        r = []
        for x in (x0, x1):
            a = f(x, lo); r += [a, f(x, hi) if hi is not None else sub(f(x, add(lo, ONE)), a)]
        return [sgn(q) for q in r]
    def tag(s, b, w, u):
        x0, x1, c0, c1, y0, y1 = b
        if max(s.corners(lambda x, c: s.valC(w, u, x, c), x0, x1, c0, c1)) <= 0: return 'C'
        g = s.corners(lambda x, y: s.valY(w, u, x, y), x0, x1, y0, y1)
        if max(g) <= 0: return 'Y'
        if min(g) >= 0 and (g[0] or g[2] or (y1 is not None and (g[1] or g[3]))): return 'O'

def tighten(b):
    x0, x1, c0, c1, y0, y1 = b
    t = add(add(c0, c0), x0)
    if y0 is None or le(y0, t): y0 = t
    if c1 is not None:
        t = add(add(c1, c1), x1)
        if y1 is None or le(t, y1): y1 = t
    return (x0, x1, c0, c1, y0, y1)
sig = lambda w, u: (nsq(w), nsq(u), nsq(add(w, u)))

def follow(L, b, shift, tests, kmax=200):
    """certificate without cuts, or the point of failure"""
    target = add(L.P, lin(L.U, shift)); n = len(L.word)
    def go(a, u, j, mem, left, cnt):
        while True:
            if j and j % n == 0 and u == L.U and a == target: return ('walk', cnt, ('done',))
            if j >= kmax * n: return None
            s, i = L.word[j % n]; d = ((1 if s else -1) * L.N, 0, 0, 0); w = sub(a, d)
            t = L.tag(b, w, u)
            if t is None: t = {True: 'C', False: 'O'}.get(mem.get(sig(w, u)))
            aa, uu = w, u
            for _ in range(i): aa = mzi(aa); uu = mzi(uu)
            aa = add(aa, d)
            if t is None:
                if left == 0: return None
                t1 = go(aa, uu, j + 1, {**mem, sig(w, u): True}, left - 1, 0)
                t2 = t1 and go(a, u, j + 1, {**mem, sig(w, u): False}, left - 1, 0)
                return t2 and ('walk', cnt, ('test', t1, t2))
            if t != 'O': a, u = aa, uu
            j += 1; cnt += 1
    return go(L.P, L.U, 0, {}, tests, 0)

nums = [(a, b) for b in range(-25, 26) for a in range(-60, 61) if abs(a + b * phi) < 25]
def near(lo, hi):
    c = [p for p in nums if lo < val(p) < hi]; w = hi - lo
    return min(c, key=lambda p: abs(p[1]) + 20 * abs(val(p) - (lo + hi) / 2) / w) if c else None
def size(t): return 1 + sum(size(x) for x in t if isinstance(x, tuple) and x and isinstance(x[0], str))
def search(L, b, shift, depth, tests, ycuts=()):
    """smallest certificate found by trying cuts, by iterative deepening"""
    memo = {}
    def go(b, d):
        if (b, d) in memo: return memo[b, d]
        t = follow(L, b, shift, tests)
        if t is None and d > 0:
            x0, x1, c0, c1, y0, y1 = b; opts = []
            for m in ycuts:
                if val(y0) < val(m) and (y1 is None or val(m) < val(y1)):
                    opts.append(('cutY', m, (x0, x1, c0, c1, y0, m), (x0, x1, c0, c1, m, y1)))
            lx = val(x1) - val(x0)
            m = near(val(x0), val(x1))
            if m: opts.append(('cutX', m, tighten((x0, m, c0, c1, y0, y1)), tighten((m, x1, c0, c1, y0, y1))))
            m = near(val(c0), val(c1) if c1 else val(c0) * 2 + 3)
            if m: opts.append(('cutC', m, tighten((x0, x1, c0, m, y0, y1)), tighten((x0, x1, m, c1, y0, y1))))
            best = None
            for k, m, b1, b2 in opts:
                t1 = go(b1, d - 1); t2 = t1 and go(b2, d - 1)
                if t2 and (best is None or size(t1) + size(t2) < best[0]): best = (size(t1) + size(t2), (k, m, t1, t2))
            t = best and best[1]
        memo[b, d] = t; return t
    for d in range(depth + 1):
        t = go(b, d)
        if t: return t
def lean(t, ind=2):
    if t[0] == 'done': return '.done'
    if t[0] == 'walk':
        return lean(t[2], ind) if t[1] == 0 else '.walk %d %s' % (t[1], lean(t[2], ind) if t[2][0] == 'done' else '<|\n' + ' ' * ind + lean(t[2], ind))
    k = t[0]; h = '.' + k + ('' if k == 'test' else ' (%d, %d)' % t[1]); subs = t[1:] if k == 'test' else t[2:]
    return h + ''.join('\n' + ' ' * (ind + 2) + '(' + lean(x, ind + 2) + ')' for x in subs)
def certify(L, c0, c1, depth, tests, ycuts=()):
    res = []
    for x0, x1, shift in ((sub(ZERO, L.bwd), ZERO, L.fwd), (ZERO, L.fwd, sub(ZERO, L.bwd))):
        res.append(search(L, tighten((x0, x1, c0, c1, None, None)), shift, depth, tests, ycuts))
    return res
def word(w): return [(w[j] == 'b', int(w[j + 1])) for j in range(0, len(w), 2)]
