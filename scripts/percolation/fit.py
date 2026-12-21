# Regressions of log(threshold - touching radius) on arithmetic data of n.
# Authors: Eric Vergo, Claude
# usage: python3 fit.py thresholds.tsv   (needs numpy)
import math, sys, itertools
import numpy as np
D = {}
for l in open(sys.argv[1]):
    p = l.split('\t')
    if p[0].isdigit(): D[int(p[0])] = (float(p[3]), float(p[7]) - float(p[1]))
phi = lambda n: sum(math.gcd(k, n) == 1 for k in range(1, n + 1))
sig = lambda n: sum(d for d in range(1, n + 1) if n % d == 0)
tau = lambda n: sum(n % d == 0 for d in range(1, n + 1))
gpf = lambda n: max(p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p)))
F = {'phi': lambda n: [math.log(phi(n) / n)], 'even': lambda n: [n % 2 == 0],
     'even,4|n': lambda n: [n % 2 == 0, n % 4 == 0], '3|n': lambda n: [n % 3 == 0],
     'even,4|n,3|n': lambda n: [n % 2 == 0, n % 4 == 0, n % 3 == 0],
     'n mod 8=4': lambda n: [n % 8 == 4], 'sigma': lambda n: [math.log(sig(n) / n)],
     'tau': lambda n: [math.log(tau(n))], 'gpf': lambda n: [math.log(gpf(n))]}
def X(N, fs): return np.array([[1, math.log(n)] + [float(v) for f in fs for v in F[f](n)] for n in N])
def fit(A, y): return np.linalg.lstsq(A, y, rcond=None)[0]
def r2(y, p): return 1 - ((y - p) ** 2).sum() / ((y - y.mean()) ** 2).sum()
def loo(A, y):
    H = A @ np.linalg.pinv(A); return math.sqrt((((y - H @ y) / (1 - np.diag(H))) ** 2).mean())
rng = np.random.default_rng(1)
def report(name, N, src):
    y = np.array([math.log(D[n][src]) for n in N]); print(f'\n## {name}: {len(N)} orders {N[0]}..{N[-1]}')
    print(f'{"model (with log n)":28s} {"R2":>6s} {"LOO rms":>8s}  coefficients')
    for fs in [[], ['phi'], ['even'], ['even,4|n'], ['3|n'], ['even,4|n,3|n'], ['n mod 8=4'], ['sigma'], ['tau'], ['gpf'],
               ['even,4|n,3|n', 'phi'], ['even', 'phi'], ['sigma', 'phi']]:
        A = X(N, fs); b = fit(A, y)
        print(f'{" + ".join(fs) or "-":28s} {r2(y, A @ b):6.3f} {loo(A, y):8.3f}  {np.round(b[1:], 2)}')
    for base in ([], ['even'], ['even,4|n,3|n']):   # permutation test inside residue classes
        A = X(N, base); q = np.array([math.log(phi(n) / n) for n in N])
        def sse(z): M = np.c_[A, z]; return ((y - M @ fit(M, y)) ** 2).sum()
        s = sse(q); key = [tuple(r) for r in np.round(A[:, 2:], 6)]; c = 0
        for _ in range(5000):
            z = q.copy()
            for k in set(key): i = [j for j in range(len(N)) if key[j] == k]; z[i] = q[rng.permutation(i)]
            c += sse(z) <= s
        print(f'permutation p of phi given log n + {base or "nothing"} (shuffled inside its classes): {(c + 1) / 5001:.4f}')
own = [n for n in sorted(D) if n >= 7]
report('table, gap above 2e-6', [n for n in own if n <= 44 and D[n][1] > 2e-6], 1)
report('own estimates', [n for n in own if n <= 44], 0)
report('own estimates', own, 0)
report('own estimates, no quadratic orders', [n for n in own if n not in (8, 10, 12)], 0)
for s, c in (('odd', 1), ('even', 0)): report('own estimates, ' + s, [n for n in own if n % 2 == c], 0)
print('\n## train on n <= 44, predict 45..100 (own estimates): rms error of log gap')
tr, te = [n for n in own if n <= 44], [n for n in own if n > 44]
ytr, yte = (np.array([math.log(D[n][0]) for n in N]) for N in (tr, te))
for fs in [[], ['phi'], ['even'], ['even,4|n,3|n'], ['n mod 8=4'], ['sigma'], ['tau'], ['gpf']]:
    b = fit(X(tr, fs), ytr); e = yte - X(te, fs) @ b
    print(f'{" + ".join(fs) or "-":28s} rms {math.sqrt((e**2).mean()):.3f}  mean {e.mean():+.3f}  sd {e.std():.3f}')
print('\n## primes p and doubles 2p (same phi)')
for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47): print(p, '%.2e %.2e' % (D[p][0], D[2 * p][0]) if 2 * p in D else '')
