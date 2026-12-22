# Input for cluster.cpp, rounded from 60-digit decimals.
# Authors: Eric Vergo, Claude
# usage: python3 cluster_input.py n r c0,c1,...   (r decimal, point x = sum c_i zeta_n^i)
import sys
from decimal import Decimal as D, getcontext
getcontext().prec = 60
def arctan_inv(m):
    s = t = D(1) / m; k = 1
    while abs(t) > D(10) ** -58: t /= -m * m; k += 2; s += t / k
    return s
PI = 4 * (4 * arctan_inv(5) - arctan_inv(239))
def cos_sin(a):
    c, s, t, k = D(0), D(0), D(1), 0
    while abs(t) > D(10) ** -58 or k < 8:
        if k % 2 == 0: c += t if k % 4 == 0 else -t
        else: s += t if k % 4 == 1 else -t
        k += 1; t = t * a / k
    return c, s
n, r, c = int(sys.argv[1]), D(sys.argv[2]), [int(t) for t in sys.argv[3].split(',')]
w = [cos_sin(2 * PI * k / n) for k in range(n)]; q = lambda v: int((v * 2 ** 62).to_integral_value())
M = int(r * r / 4 * 2 ** 124)
if not 0 < r < 2: sys.exit('need 0 < r < 2')
if sum(a * z[0] for a, z in zip(c, w)) ** 2 + sum(a * z[1] for a, z in zip(c, w)) ** 2 > r * r / 4: sys.exit('point outside the disk')
print(n, len(c), M >> 64, M % 2 ** 64, sum(map(abs, c)))
print(q(sum(a * z[0] for a, z in zip(c, w))), q(sum(a * z[1] for a, z in zip(c, w))))
for z in w: print(q(z[0]), q(z[1]))
print(*c)
