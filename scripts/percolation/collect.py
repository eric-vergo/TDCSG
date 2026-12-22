# Threshold estimates from `search scan` output.
# Authors: Eric Vergo, Claude
# usage: python3 collect.py TABLE SCANS... > data/thresholds.tsv   (SCANS: data/scans.txt or scan outputs)
# The estimate for n is the least value among the
# continued runs. noise = max(change of that run on continuation, distance to the next continued
# run from another seed). near = number of seeds whose short run is within 1e-6 of the estimate.
import collections, math, sys
table = {int(a): float(b) for a, b in (l.split() for l in open(sys.argv[1]))}
S, C, small = collections.defaultdict(list), collections.defaultdict(list), collections.Counter()
for f in sys.argv[2:]:
    for l in open(f):
        if l[0] == '#': continue
        p = l.split(); n = int(p[1])
        if p[2] == 'small': small[n] += 1
        elif p[2] == 'seed': S[n].append(float(p[4]))
        elif 'small' not in p[5]: C[n].append((float(p[5]), float(p[4]), p[6]))
print('n\ttouch\testimate\tgap\tnoise\tseeds\tfinite\tnear\ttable\testimate_minus_table\tpoint')
for n in sorted(C):
    v = sorted(C[n]); g = math.sqrt(5 - 4 * math.cos(2 * math.pi / n)); e = v[0][0]
    noise = max(abs(v[0][0] - v[0][1]), v[1][0] - e if len(v) > 1 else 0)
    near = sum(x <= e + 1e-6 for x in S[n])
    print(f'{n}\t{g:.10f}\t{e:.10f}\t{e-g:.3e}\t{noise:.1e}\t{len(S[n])+small[n]}\t{small[n]}\t{near}\t{table[n]:.6f}\t{e-table[n]:+.1e}\t{v[0][2]}')
