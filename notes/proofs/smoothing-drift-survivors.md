# The thirteen drift classes survive one deletion

Eric Vergo, OpenAI GPT-6.2 Sol and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

At forty scheduled ticks, the two calibrated logistic clocks split the real
drifts $|\delta|\le 1/10$ into exactly thirteen classes even after one
unknown deletion. Each clock ranges over all starting phases and all loss
positions independently. The data are the two sets of possible 39-bit
records, one per clock, with the surviving bits read exactly.
`DriftBands.deleted_iff` identifies equality of the two sets with the
same comparisons `Matches` that classify the complete word sets.
`DriftBands.deleted_classes` gives thirteen representatives and a unique
matching representative for every drift in range.
[Lean proof](../../TDCSG/Smoothing/DriftSurvivors.lean)

## Recovering the cut comparisons

A survivor pair at positions $0,d$ can come from an original gap $d$
or $d+1$. Deleting the final tick realizes the first gap and deleting
tick one realizes the second. A phase shift puts the first original hit
at tick zero. For each probe below, one of the two gaps is a half-turn at
zero drift. Through original gap 39, its distance from the nearest
whole turn stays at least $3/8>9/25$, so it can never give two hits.
The remaining gap gives the indicated closed comparison.

| Clock | Survivor gap $d$ | Original gap $n$ that can hit | Both hit iff |
| --- | --- | --- | --- |
| Long | $11,19,27,35$ | $n=d$ | $\delta\le-24/(25n)$ |
| Long | $12,20,28,36$ | $n=d+1$ | $24/(25n)\le\delta$ |
| Short | $37$ | $37$ | $\delta\le88/925$ |
| Short | $38$ | $39$ | $-88/975\le\delta$ |

The hard-clock boundary argument lifts directed edges through an unknown
deletion. Here we lift pairs of gate hits and use a forbidden original
gap to locate the loss. On the short clock, two hits at survivor gap two
force a deletion between the two original hits. Require hits at survivor
positions $1,3$ for the negative probe and $0,2$ for the positive probe.
Both conditions place the loss at or before tick three. The common
probe at survivor positions $3,4,7$ then reads original ticks $4,5,8$.
The patterns $110$ and $100$ detect negative and positive drift,
respectively, and both patterns fail at zero. Deleting original tick
two realizes the probes with phase $-\delta/2$ on the negative side
and $36/25-\delta/2$ on the positive side. In the other direction,
`Matches` transfers intact records at the same original indices, so
one may keep each record's deletion position.
[Hard-clock edge lift](../../TDCSG/Walls/ThreeEdgesBasic.lean),
[intact-word classification](smoothing-drift-bands.md)

## Beyond forty

At nominal length 42 the short-clock survivor pattern with hits at
$0,1,3,40$ exists for $0\le\delta\le1/10$ exactly when
$\delta\le88/1025$. The middle hits force a loss between them, so the
endpoint bits read original ticks $0,41$. Phase zero and deletion at
tick two witness the pattern throughout the stated interval. Thus
$2/25$ and $9/100$ agree on `Matches 42` and have different short-clock
survivor sets. A full cut list at 41 and 42 would determine where the
new comparison first becomes observable.
[Lean length-42 checks](../../scripts/DriftSurvivors.lean)

## Replay

```sh
LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file lake build TDCSG.Smoothing
LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file lake env lean --run scripts/DriftSurvivors.lean
```

The replay checks the public import and theorems' axioms. It enumerates
phase cells and all forty deletions at the 25 rational cut values and
midpoints. It finds thirteen pairs of survivor sets and symmetric
differences of 36, 50 and 110 records across the three cuts that leave
the substitution-budget threshold fixed.
[Replay script](../../scripts/DriftSurvivors.lean)

Frid and Jamet count finite binary words of circle rotations. Chrisnata,
Kiah and Yaakobi study reconstruction of a transmitted word from
distinct deletion reads. Here the unknown phase ranges over the entire
circle, and the observable for each clock is the union of all deletion
outputs over that phase family.
[Binary rotation words](https://arxiv.org/abs/1302.3722),
[Reconstruction from deletion reads](https://arxiv.org/abs/2004.06032)
