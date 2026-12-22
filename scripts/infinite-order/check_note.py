"""Check the words of notes/proofs/infinite-order.md from the text of the note alone.

Reads the data blocks of the appendix and repeats, in integer arithmetic, every step of the
written proof: the disk tests at the corners, the resulting translations, the irrationality of
alpha/beta and the covered radii. Uses neither Lean nor floating-point tests.

    python3 check_note.py ../../notes/proofs/infinite-order.md
"""
import re
import sys
from itertools import product
from math import sqrt

THETA = {5: (1, 1, (1 + sqrt(5)) / 2), 8: (2, 0, sqrt(2)), 10: (1, 1, (1 + sqrt(5)) / 2),
         12: (3, 0, sqrt(3))}  # theta^2 = first + second * theta


class Field:
    """Numbers p + q theta and lattice points for the order n."""

    def __init__(self, n):
        self.n, (self.s, self.t, self.v) = n, THETA[n]

    def mul(self, a, b):
        return (a[0] * b[0] + self.s * a[1] * b[1], a[0] * b[1] + a[1] * b[0] + self.t * a[1] * b[1])

    def sign(self, a):
        p, q = a
        if self.t:  # golden ratio: 2 (p + q theta) = (2 p + q) + q sqrt 5
            p, d = 2 * p + q, 5
        else:
            d = self.s
        if p >= 0 and q >= 0:
            return int(p > 0 or q > 0)
        if p <= 0 and q <= 0:
            return -1
        u, w = p * p, d * q * q
        return (u > w) - (u < w) if p > 0 else (w > u) - (w < u)

    def turn(self, x):
        """Multiplication by exp(-2 pi i / n)."""
        t = x[0]
        if self.n == 8:
            return (x[1], x[2], x[3], -t)
        if self.n == 12:
            return (x[1], x[2] + t, x[3], -t)
        if self.n == 5:
            return (x[1] - t, x[2] - t, x[3] - t, -t)
        for _ in range(2):  # order 10: exp(-2 pi i / 10) = - zeta_5^2
            s = x[3]
            x = (-s, x[0] - s, x[1] - s, x[2] - s)
        return tuple(-c for c in x)

    def dot(self, x, y):
        """2 Re(x conj y)."""
        c = [0] * 7
        for i, j in product(range(4), repeat=2):
            c[i - j + 3] += x[i] * y[j]
        k = [2 * c[3], c[4] + c[2], c[5] + c[1], c[6] + c[0]]  # coefficient of 2 cos(2 pi k / m)
        if self.t:
            return (k[0] - k[1], k[1] - k[2] - k[3])
        return (k[0], k[1] - k[3]) if self.n == 8 else (k[0] + k[2], k[1])

    def scale(self, a, x):
        """(p + q theta) x for a lattice point x."""
        def times(x):  # zeta x
            t = x[3]
            if self.t:
                return (-t, x[0] - t, x[1] - t, x[2] - t)
            return (-t, x[0], x[1], x[2]) if self.n == 8 else (-t, x[0], x[1] + t, x[2])
        z = [x]
        for _ in range(11):
            z.append(times(z[-1]))
        if self.t:  # golden ratio = 1 + zeta + zeta^-1
            th = [u + v + w for u, v, w in zip(x, z[1], z[4])]
        elif self.n == 8:
            th = [u + v for u, v in zip(z[1], z[7])]
        else:
            th = [u + v for u, v in zip(z[1], z[11])]
        return tuple(a[0] * u + a[1] * v for u, v in zip(x, th))


def add(a, b, s=1):
    return tuple(x + s * y for x, y in zip(a, b))


def cells(K, lo, hi, cuts):
    """The open intervals between lo and hi after the cuts; hi = None is infinity."""
    pts = [c for c in cuts if K.sign(add(c, lo, -1)) > 0 and (hi is None or K.sign(add(hi, c, -1)) > 0)]
    pts = sorted(set(pts), key=lambda a: a[0] + a[1] * K.v)
    for a, b in zip(pts, pts[1:]):
        assert K.sign(add(b, a, -1)) > 0
    ends = [lo] + pts + [hi]
    return list(zip(ends, ends[1:]))


class Checker:
    def __init__(self, n, data):
        self.K, self.d = Field(n), data
        self.P1 = add(data["P"], (1, 0, 0, 0))
        K = self.K
        self.p2, self.l0, self.u2 = K.dot(self.P1, self.P1), K.dot(self.P1, data["U"]), K.dot(data["U"], data["U"])
        self.contacts = 0

    def coefficients(self, w, u):
        """4 F = A + B X + C Y + D X Y with Y = 2 c + X."""
        K = self.K
        assert K.dot(u, u) == self.u2
        L = K.dot(w, u)
        m = add(L, self.l0, -1)
        A = tuple(2 * x for x in add(K.dot(w, w), self.p2, -1))
        B = add(tuple(4 * x for x in L), tuple(2 * x for x in m), -1)
        return A, B, tuple(2 * x for x in m), tuple(2 * x for x in self.u2)

    def test(self, box, w, u):
        """True: acts on the whole box; False: on no point of it; None: undecided."""
        K = self.K
        A, B, C, D = self.coefficients(w, u)
        f = lambda X, Y: K.sign(add(add(A, K.mul(B, X)), add(K.mul(C, Y), K.mul(D, K.mul(X, Y)))))
        slope = lambda X: K.sign(add(C, K.mul(D, X)))
        (x0, x1), (c0, c1), (y0, y1) = box
        two = lambda c, X: add(add(c, c), X)
        if y1 is None:
            low = [f(X, y0) for X in (x0, x1)]
            if all(slope(X) <= 0 for X in (x0, x1)):
                if max(low) <= 0 or max(f(X, two(c0, X)) for X in (x0, x1)) <= 0:
                    return True
            if all(slope(X) >= 0 for X in (x0, x1)) and min(low) >= 0 and max(low) > 0:
                return False
            return None
        if max(f(X, two(c, X)) for X in (x0, x1) for c in (c0, c1)) <= 0:
            return True
        corner = [f(X, Y) for X in (x0, x1) for Y in (y0, y1)]
        if max(corner) <= 0:
            return True
        if min(corner) >= 0 and max(corner) > 0:
            return False
        return None

    def run(self, box, w, u, goal, k=0, known=(), limit=200):
        """Powers of the word that translate the box by goal * U; at an undecided test both answers
        are followed, and the same test (the same function F) gets the same answer later."""
        K, word = self.K, self.d["word"]
        while k < limit * len(word):
            if k and k % len(word) == 0 and u == self.d["U"] and w == add(self.d["P"], K.scale(goal, u)):
                return {k // len(word)}
            s, e = word[k % len(word)]
            v = add(w, (s, 0, 0, 0))
            f = self.coefficients(v, u)
            r = dict(known).get(f, self.test(box, v, u))
            k += 1
            turned = v, u
            for _ in range(e):
                turned = K.turn(turned[0]), K.turn(turned[1])
            on = add(turned[0], (s, 0, 0, 0), -1), turned[1]
            if r is None:
                self.contacts += 1
                return self.run(box, *on, goal, k, known + ((f, True),)) | \
                    self.run(box, w, u, goal, k, known + ((f, False),))
            if r:
                w, u = on
        raise AssertionError("the segment is not translated")

    def check(self):
        K, d = self.K, self.d
        a, b = d["alpha"], d["beta"]
        assert K.sign(a) > 0 and K.sign(b) > 0 and a[0] * b[1] != a[1] * b[0], "ratio is rational"
        powers = {}
        for side, x0, x1, goal in (("inner", add(d["delta"], b, -1), d["delta"], a),
                                   ("outer", d["delta"], add(d["delta"], a), tuple(-x for x in b))):
            c0, c1 = d["c0"], d["c1"]
            found = set()
            for X in cells(K, x0, x1, d[side][0]):
                lo = add(add(c0, c0), X[0])
                hi = None if c1 is None else add(add(c1, c1), X[1])
                for Y in cells(K, lo, hi, d[side][1]):
                    found |= self.run((X, (c0, c1), Y), d["P"], d["U"], goal)
            powers[side] = sorted(found)
        radius = lambda c: sqrt(sum(x * y for x, y in zip(add(self.p2, add(tuple(
            2 * z for z in K.mul(c, self.l0)), K.mul(self.u2, K.mul(c, c)))), (1, K.v))) / 2)
        return radius(d["c0"]), None if d["c1"] is None else radius(d["c1"]), powers, self.contacts


def parse(text):
    pair = lambda s: [tuple(map(int, p)) for p in re.findall(r"\((-?\d+),(-?\d+)\)", s)]
    for block in re.findall(r"^line (\S+)\n(.*?)(?=\n\n|\n```)", text + "\n\n", re.S | re.M):
        t = dict(l.split(" ", 1) for l in block[1].split("\n"))
        num = pair(t["alpha"])
        d = {"P": tuple(map(int, t["P"].split(","))), "U": tuple(map(int, t["U"].split(","))),
             "word": [(1 if s[0] == "a" else -1, int(s[1:])) for s in t["word"].split()],
             "alpha": num[0], "beta": num[1], "delta": num[2], "c0": num[3],
             "c1": None if t["alpha"].endswith("inf") else num[4]}
        for side in ("inner", "outer"):
            x, y = t[side].split(" Y ")
            d[side] = pair(x), pair(y)
        yield block[0], int(block[0].split(".")[0]), d


if __name__ == "__main__":
    count = 0
    for label, n, d in parse(open(sys.argv[1]).read()):
        lo, hi, powers, contacts = Checker(n, d).check()
        print(f"{label}: n={n}, {len(d['word'])} syllables, r from {lo:.6f} to",
              "infinity" if hi is None else f"{hi:.6f}", f"powers {powers['inner']} {powers['outer']}",
              f"undecided tests {contacts}")
        count += 1
    print(count, "lines checked")
