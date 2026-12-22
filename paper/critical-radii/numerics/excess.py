"""Radius needed by the construction in the appendix on Theorem 1.7, for finite n.

The orbit runs through the points L_k(lam v), 0 <= lam <= 1 + tau. For lam <= tau the
translation by v is applied, and for lam >= tau the translation by -tau v, both written as
compositions of the maps J_j. Along such a word every tested distance is the modulus of a
real-affine function of lam, so it is largest at an end of the interval. The script runs the
two words at both ends and records the largest distance from the centre of the disk that is
turned. The excess is this maximum minus g(n): the excess radius that suffices for the whole
infinite orbit. It also checks the formulas for the connections, the maps J_j and the two
translations to 35 digits. The numbers are 60-digit floating point, not interval bounds.

Requires mpmath. Usage: python3 excess.py > excess.txt
"""

from mpmath import (conj, cos, exp, floor, mp, mpf, nint, nstr, pi, sec, sin, sqrt)

mp.dps = 60
TOL = mpf(10) ** -35


def excess(n):
    """Return g(n), the excess over g(n), and the excess divided by theta^6."""
    theta = 2 * pi / n
    x = 2 * theta
    h = sec(theta) - 1
    g = sqrt(5 - 4 * cos(theta))
    worst = mpf(0)

    def e(a):
        return exp(1j * a)

    def move(z, sign):
        """Apply F (sign = 1) or its inverse (sign = -1), recording both disk tests."""
        nonlocal worst
        w = h - e(-sign * x) * (z - h)
        worst = max(worst, abs(1 + z), abs(1 + w))
        return w

    top = int(floor(pi / x - 2))
    top -= top % 2 == 0
    k = (pi / x - top) / 4

    def chart(s, w):
        return h * e(x) * (2j * s * sin(x) + w)

    def involution(d, w):
        """The map J_{k+d}, carried out move by move from the chart L_k."""
        z = chart(k, w)
        for _ in range(d // 2):
            z = move(move(z, 1), 1)
            z = -move(move(-z, -1), -1)
        j = k + d
        assert abs(z - chart(j, w)) < TOL
        for _ in range(int(nint(top - 4 * d))):
            z = move(z, 1)
        z = conj(z)
        a = (2 * j + 1) * x
        c = 4 * j * sin(x) * cos(a) - 2 * sin(2 * j * x)
        image = e(-2 * a) * conj(w) - 1j * e(-a) * c
        assert abs(z - chart(j, image)) < TOL
        for _ in range(d // 2):
            z = -move(move(-z, 1), 1)
            z = move(move(z, -1), -1)
        assert abs(z - chart(k, image)) < TOL
        return image

    def compose(w, *ds):
        for d in ds:
            w = involution(d, w)
        return w

    v = 1j * e(-(2 * (k + 4) + 1) * x) * (
        -16 * sin(x) * sin(4 * x) * sin((2 * k + 5) * x))
    tau = 2 * cos(8 * x)
    p, p_inv = (0, 2), (2, 0)              # P_0 and its inverse
    plus = (4, 2) + p                      # translation by v
    minus = p_inv + (2, 4)                 # translation by -v
    minus_tau = p_inv + minus + p + p + minus + p_inv
    for word, shift, ends in ((plus, mpf(1), (0, tau)), (minus_tau, -tau, (tau, 1 + tau))):
        for lam in ends:
            assert abs(compose(lam * v, *word) - (lam + shift) * v) < TOL
    return g, worst - g, (worst - g) / theta ** 6


if __name__ == "__main__":
    print("   n  g(n)            excess          excess/theta^6")
    for n in (120, 130, 140, 160, 200, 400, 800, 1600):
        g, d, ratio = excess(n)
        print(f"{n:4d}  {nstr(g, 12):14s}  {nstr(d, 8):14s}  {nstr(ratio, 8)}")
