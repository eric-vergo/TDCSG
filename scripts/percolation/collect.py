# Collect threshold estimates from invasion runs.
# Authors: Eric Vergo, Claude
# usage: python3 collect.py OUTDIR TABLE > thresholds.tsv
# OUTDIR holds files n_seed_cap.txt written by run_invade.sh; TABLE has lines "n r" from the paper.
# The estimate of a run is the greatest weight accepted after a quarter of its steps; the estimate
# for n is the least one over all runs. "next" is the least estimate of another seed.
import glob, math, re, sys
table = {int(a): float(b) for a, b in (l.split() for l in open(sys.argv[2]))}
runs = {}
for f in glob.glob(sys.argv[1] + '/*.txt'):
    m = re.search(r'(\d+)_(\d+)_([0-9e]+)\.txt$', f)
    t = [float(l.split()[-1]) for l in open(f) if ' tail ' in l]
    if m and len(t) == 7: runs.setdefault(int(m[1]), []).append((t[3], int(m[2]), m[3]))
print('n\ttouch\testimate\tgap\tnext_minus_best\tseeds\tcap_of_best\ttable\testimate_minus_table')
for n in sorted(runs):
    g = math.sqrt(5 - 4 * math.cos(2 * math.pi / n)); v = sorted(runs[n]); b = v[0]
    best = {}
    for r, s, c in v: best.setdefault(s, r)
    w = sorted(best.values()); nx = w[1] - w[0] if len(w) > 1 else float('nan')
    print(f'{n}\t{g:.9f}\t{b[0]:.9f}\t{b[0]-g:.3e}\t{nx:.1e}\t{len(best)}\t{b[2]}\t{table[n]:.6f}\t{b[0]-table[n]:+.1e}')
