#!/bin/bash
# One invasion run from a random seed. Authors: Eric Vergo, Claude
# usage: run_invade.sh BINARY TABLE OUTDIR n cap seed
# Seed 0 is the point x = 1/2 (physical origin); seed s > 0 is a uniform random point of the disk
# with at least one neighbour at the table radius, from the generator seeded with 1000 n + s.
bin=$1; table=$2; out=$3; n=$4; cap=$5; s=$6
read R x y < <(python3 - $table $n $s <<'P'
import sys, random, math
n, s = int(sys.argv[2]), int(sys.argv[3])
t = {int(a): float(b) for a, b in (l.split() for l in open(sys.argv[1]))}[n]
R = 1 + (t - 1) * 1.15
random.seed(1000 * n + s)
if s == 0: print(R, 'h', 0)
else:
    while 1:
        x = random.uniform(-R / 2, R / 2); y = random.uniform(-R / 2, R / 2)
        if math.hypot(x, y) < R / 2 and any(math.hypot(math.cos(2 * math.pi * k / n) - x,
            math.sin(2 * math.pi * k / n) - y) <= t / 2 for k in range(n)): break
    print(R, x, y)
P
)
$bin $n $cap $R $x $y $((s + 1)) > $out/${n}_${s}_${cap}.txt
