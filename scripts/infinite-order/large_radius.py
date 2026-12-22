"""The word of the large-radius theorem for a given order n >= 7, tested in 60-digit arithmetic.

Builds the word of the written proof (notes/proofs/infinite-order.md, Section 4) with
eps = (2 cos(2 pi/n) - 1)^m and N repetitions of the inward step, and tests at which radii it
exchanges the two segments, at the sample points of both of them. Turns are clockwise.

    python3 large_radius.py [n ...]
"""
import sys
from decimal import Decimal as D, getcontext

getcontext().prec = 60


class C:
    """Complex numbers with decimal parts."""

    def __init__(self, a, b=0):
        self.re, self.im = D(a), D(b)

    def __add__(self, o):
        return C(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return C(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        return C(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def norm(self):
        return (self.re ** 2 + self.im ** 2).sqrt()


def arctan_inverse(k):
    x = s = t = D(1) / k
    i = 1
    while abs(t) > D(10) ** -70:
        t = -t / (k * k)
        i += 2
        s += t / i
    return s


PI = 16 * arctan_inverse(5) - 4 * arctan_inverse(239)


def root(n, k):
    x, s, t, i = 2 * PI * k / n, C(1), C(1), 0
    while t.norm() > D(10) ** -70:
        i += 1
        t = t * C(0, x / i)
        s = s + t
    return s


# Elements of Z[z]/(z^n - 1) as coefficient lists.
def poly(n, terms):
    o = [0] * n
    for k, c in terms:
        o[k % n] += c
    return o


def mul(a, b):
    n, o = len(a), [0] * len(a)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            o[(i + j) % n] += x * y
    return o


def add(a, b, s=1):
    return [x + s * y for x, y in zip(a, b)]


def build(n, m, N):
    """The word as (centre, exponent) pairs, and the coefficients of V / (2 (1 - z)) and mu."""
    mu = poly(n, [(0, 2), (1, 1), (-1, 1)])
    eps = poly(n, [(0, 1)])
    for _ in range(m):
        eps = mul(eps, poly(n, [(1, 1), (-1, 1), (0, -1)]))
    q1 = [-x for x in mul(eps, add(poly(n, [(2, 1)]), mu))]
    q2 = mul(eps, add(poly(n, [(1, 1)]), mu))
    v = mul(eps, poly(n, [(2, 1), (1, -1)]))
    q3 = add(mul(add(poly(n, [(0, 1)]), mu, -1), v), poly(n, [(2, 1), (3, 1), (4, 1)]))

    def translation(q):  # translation by 2 (1 - z) q far inside the disks
        o = []
        for k, c in enumerate(mul(poly(n, [(1, -1)]), q)):
            o += [(-1, k)] + ([(-1, -1), (1, 1)] * c if c > 0 else [(1, -1), (-1, 1)] * -c) + [(-1, -k)]
        return o

    def near_rim(q):
        return [(1, 3), (-1, -3)] * N + translation(q) + [(-1, 3), (1, -3)] * N

    word = [(-1, 1)] + near_rim(q1) + [(-1, 1)] + near_rim(q2) + \
        [(-1, 2), (1, 3), (-1, -3), (-1, -2)] + near_rim(q3)
    out = []
    for s, k in word:
        if out and out[-1][0] == s:
            k += out.pop()[1]
        if k % n:
            out.append((s, k % n))
    return out, v, mu


def works(n, data, r, samples=9):
    """Does the word translate the sample points of both segments as claimed at radius r?"""
    word, v, mu = data
    z = [root(n, k) for k in range(n)]
    ev = lambda p: sum((C(c) * w for c, w in zip(p, z)), C(0))
    V, mu = C(2) * (C(1) - z[1]) * ev(v), ev(mu).re
    e = D(10) ** -9
    for lo, hi, shift in ((-mu, D(0), D(1)), (D(0), D(1), -mu)):
        for j in range(samples):
            s = lo + (hi - lo) * (e + (1 - 2 * e) * j / (samples - 1))
            x = start = C(r) * z[1] + V * C(s) - C(1)
            for c, k in word:
                if (x - C(c)).norm() <= r:
                    x = z[-k % n] * (x - C(c)) + C(c)
            if (x - start - V * C(shift)).norm() > D(10) ** -30:
                return False
    return True


if __name__ == "__main__":
    for n in map(int, sys.argv[1:] or (7, 8, 9, 11, 13, 14, 15, 30)):
        data = build(n, 1, 2)
        radii = [10, 15, 20, 25, 30, 40, 50, 60, 80, 100, 150, 200, 300, 500, 1000, 10 ** 4, 10 ** 6, 10 ** 9]
        print(f"n={n}: {len(data[0])} syllables, works at r =", *(r for r in radii if works(n, data, D(r))), flush=True)
    if len(sys.argv) == 2:
        print(" ".join(("a" if c < 0 else "b") + str(k) for c, k in data[0]))
