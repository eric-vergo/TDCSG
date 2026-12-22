# Regressions of log(threshold - touching radius) on arithmetic data of n.
# Authors: Eric Vergo, Claude
# usage: python3 fit.py data/thresholds.tsv   (needs numpy)
import math, sys
import numpy as np
D = {}
for l in open(sys.argv[1]):
    p = l.split('\t')
    if p[0].isdigit(): D[int(p[0])] = (float(p[3]), float(p[4]), float(p[8]) - float(p[1]))
phi = lambda n: sum(math.gcd(k, n) == 1 for k in range(1, n + 1))
sig = lambda n: sum(d for d in range(1, n + 1) if n % d == 0)
tau = lambda n: sum(n % d == 0 for d in range(1, n + 1))
gpf = lambda n: max(p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p)))
F = {'phi': lambda n: [math.log(phi(n) / n)], 'even': lambda n: [n % 2 == 0], '3|n': lambda n: [n % 3 == 0],
     'even,4|n': lambda n: [n % 2 == 0, n % 4 == 0], '2,4,3|n': lambda n: [n % 2 == 0, n % 4 == 0, n % 3 == 0],
     'n mod 8=4': lambda n: [n % 8 == 4], 'sigma': lambda n: [math.log(sig(n) / n)],
     'tau': lambda n: [math.log(tau(n))], 'gpf': lambda n: [math.log(gpf(n))]}
def X(N, fs): return np.array([[1, math.log(n)] + [float(v) for f in fs for v in F[f](n)] for n in N])
def fit(A, y): return np.linalg.lstsq(A, y, rcond=None)[0]
def r2(A, y): e = y - A @ fit(A, y); return 1 - (e @ e) / ((y - y.mean()) ** 2).sum()
def loo(A, y): H = A @ np.linalg.pinv(A); return math.sqrt((((y - H @ y) / (1 - np.diag(H))) ** 2).mean())
def last(A, y):   # coefficient and standard error of the last column
    b = fit(A, y); e = y - A @ b; C = np.linalg.inv(A.T @ A) * (e @ e) / (len(y) - A.shape[1]); return b[-1], math.sqrt(C[-1, -1])
BIAS = 7e-7
rng = np.random.default_rng(1)
def Y(N, src=0): return np.array([math.log(D[n][src]) for n in N])
def report(name, N, src=0, mc=True):
    y = Y(N, src); print(f'\n## {name}: {len(N)} orders {N[0]}..{N[-1]}\n{"with log n":14s} {"R2":>6s} {"LOO":>6s}')
    for fs in [[], ['phi'], ['even'], ['3|n'], ['even,4|n'], ['2,4,3|n'], ['n mod 8=4'], ['n mod 8=4', 'phi'], ['sigma'], ['tau'], ['gpf']]:
        A = X(N, fs)
        if np.linalg.matrix_rank(A) == A.shape[1]: print(f'{" + ".join(fs) or "-":18s} {r2(A, y):6.3f} {loo(A, y):6.3f}')
    for base in ([], ['even'], ['2,4,3|n'], ['n mod 8=4']):
        A = X(N, base + ['phi'])
        if np.linalg.matrix_rank(A) < A.shape[1]: continue
        b, s = last(A, y); t = f'phi given {"+".join(base) or "log n only":10s}: {b:+.2f} +- {s:.2f} (t = {b/s:+.1f})'
        if mc:   # redraw every threshold inside +- its noise, and up to BIAS higher (runs of 1e7 steps can be low)
            T = []
            for _ in range(1000):
                g = np.array([D[n][0] for n in N]); u = np.array([D[n][1] for n in N])
                z = np.log(np.maximum(g + u * rng.uniform(-1, 1, len(N)) + BIAS * rng.uniform(0, 1, len(N)), 0.1 * g)); q = last(A, z); T.append(q[0] / q[1])
            t += '   t under noise, 5%%..95%%: %+.1f..%+.1f' % tuple(np.quantile(T, [.05, .95]))
        print(t)
own = sorted(n for n in D if n >= 7); ok = [n for n in own if D[n][1] < D[n][0] / 3]
print('orders with noise above a third of the gap:', [n for n in own if n not in ok])
report('table, gap above 2e-6', [n for n in own if n <= 44 and D[n][2] > 2e-6], 2, False)
report('estimates', [n for n in own if n <= 44])
report('estimates', own)
report('estimates, noisy orders left out', ok)
report('estimates, odd n', [n for n in own if n % 2]); report('estimates, even n', [n for n in own if n % 2 == 0])
A = X(own, ['2,4,3|n']); q = np.array([math.log(phi(n) / n) for n in own]); print('\nR2 of log(phi(n)/n) on log n and the flags 2, 4, 3: %.3f' % r2(A, q))
print('\n## fitted on n <= 44, error of log gap for n >= 45')
tr, te = [n for n in own if n <= 44], [n for n in own if n > 44]
for fs in [[], ['phi'], ['even'], ['2,4,3|n'], ['n mod 8=4'], ['n mod 8=4', 'phi'], ['sigma']]:
    e = Y(te) - X(te, fs) @ fit(X(tr, fs), Y(tr)); f = [x for x, n in zip(e, te) if n in ok]
    print(f'{" + ".join(fs) or "-":18s} rms {math.sqrt((e**2).mean()):.3f}   without noisy orders {math.sqrt(np.mean(np.square(f))):.3f}')
print('\n## gap(p) / gap(2p), and the ratio predicted from log n alone and from log n + phi (all orders)')
P = [p for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47) if p in D and 2 * p in D]; R = [D[p][0] / D[2 * p][0] for p in P]
for fs in ([], ['phi']): b = fit(X(own, fs), Y(own)); z = [float(np.exp((X([p], fs) - X([2 * p], fs)) @ b)[0]) for p in P]; print('predicted', fs, 'geometric mean %.0f' % np.exp(np.mean(np.log(z))))
print('observed geometric mean %.0f:' % np.exp(np.mean(np.log(R))), ' '.join('%d:%.3g' % x for x in zip(P, R)))
k = {n: D[n][0] * n**6 / (256 * math.pi**6) for n in own}
print('\n## kappa(n)\nn = 4 mod 8:', {n: round(k[n], 2) for n in own if n % 8 == 4}); print('other n >= 16, largest:', sorted(((round(k[n], 3), n) for n in own if n % 8 != 4 and n >= 16), reverse=True)[:8], 'smallest:', sorted((float('%.2g' % k[n]), n) for n in own if n % 8 != 4 and n >= 16)[:4])
