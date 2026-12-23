# Referee report on drift survivors and the perfect qutrit cut

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

## Drift survivors

The public import `TDCSG.Smoothing` exposes `direction`, `observed_pair_iff`,
`observed_sign_iff`, `deleted_iff` and `deleted_classes`. At 40 scheduled
ticks each clock ranges independently over all phases and one lost tick.
Only the first 39 survivor bits matter. A survivor pair at gap $n$ can
come from exactly the two candidate gaps $n$ and $n+1$. Deleting the
final tick and deleting tick one realize the two alternatives. The ten
cut probes each rule out a competing near-half-turn gap. In the short-clock
sign test the gap-two hits locate the loss early enough that survivor
positions $3,4,7$ read original ticks $4,5,8$. Both strict sign patterns
fail at zero. The reverse implication transfers the intact word and
preserves its deletion index.
[Lean proofs](../../TDCSG/Smoothing/DriftSurvivors.lean),
[drift survivor note](smoothing-drift-survivors.md)

Fresh downstream proofs tested the closed sides of the cuts at
$-88/975$, $-24/275$ and $88/925$, both drift endpoints, both failed
sign probes at zero, and length three with an original gap of two.
The length-42 script proof detects the four-hit pattern on the short
clock exactly for $0\le\delta\le88/1025$, under the hypothesis
$0\le\delta\le1/10$. I checked the pattern at $88/1025$ and its
failure at $43/500$. The four-hit test distinguishes those two drifts
with one unknown deletion. The phase-zero witness uses
original deletion index two throughout the smaller interval.
[Length-42 checks](../../scripts/smoothing/DriftSurvivors.lean)

**New Lean result.** The first nominal length at which one deletion
merges intact drift classes is five. At that length $-1/10$ and zero
have equal survivor sets on both clocks and distinct intact word sets.
Through length four `full_iff` gives one intact class. At length five
`DetunedLoss.cover` represents every real phase by a finite grid row,
and `realize` provides the reverse transfer. Four kernel computations
check both directions of inclusion for both clocks. The exact lists
show that the short intact language at $-1/10$ adds $00011$ and $11000$ to
the language at zero. Their deletions give $0001,0011,1000,1100$,
all already attainable at zero.
[First merger proof](../../scripts/smoothing/DriftFirstMerge.lean)

### Exact enumeration beyond the Lean results

I independently enumerated both gate languages by the circular order
of the labelled gate edges. For period $p$, write
$a=(1+\delta/8)/p$ and $w=9/25$. The normalized phase is $x/p$ modulo
one. The rise and fall of tick $i$ occur at $-ia$ and $w-ia$ modulo one.
Between drift values where two edges coincide, the labelled circular
order stays fixed, so all phase words and their deletion outputs stay
fixed. At a drift where edges coincide, the closed gate may give an
extra word at the coincident phase. I included those points explicitly.

1. For each nominal length $L$, generate drift boundaries
   $8(p(k+r)/n-1)$ for $p\in\{4,8\}$, $1\le n<L$,
   $-1\le k\le L+1$ and $r\in\{-9/25,0,9/25\}$.
   Keep those in $[-1/10,1/10]$, add the two endpoints, sort and
   deduplicate. Check each drift boundary and the exact rational
   midpoint of every consecutive pair.
2. For each period and probe drift, sort and deduplicate all
   $2L$ phase edges modulo one. Evaluate
   $((x/p+ia)\bmod 1)\le9/25$ at every edge and one midpoint
   between each adjacent pair, including the arc across phase one.
3. From each intact word delete each index, or each unordered pair
   of distinct indices for two deletions. Compare exact word sets
   on each clock and count their pairs, keeping the clock labels.
   Compare the joint partition induced by the intact and survivor
   observations to test whether any intact classes merge.

| Scheduled ticks | Rational probes | Intact classes | One-deletion classes | Two-deletion classes tested |
| --- | ---: | ---: | ---: | ---: |
| 40 | 25 | 13 | 13 | 13 |
| 41 | 25 | 13 | 13 | |
| 42 | 27 | 14 | 14 | |

At 40 this independently reproduces the symmetric differences of
36, 50 and 110 in the Lean replay. At 41 no new drift value is
needed for edge coincidences. At 42 the sole new value is $88/1025$, and the
intact and one-deletion partitions both acquire its split. For
$2/25$ and $9/100$ the short-clock survivor symmetric difference
at 42 contains 40 words. The 41- and 42-tick class counts and the
two-deletion count follow from exact rational computation with
the written circular-order argument. The next Lean test is to prove
that two losses preserve all thirteen classes at 40, through a finite
phase certification or probes that constrain two deleted positions.

## The perfect qutrit cut

I rebuilt `TDCSG.Physics.QutritGap` and checked `qutrit_root` from
`TDCSG.Physics`. Its input is one isometric qutrit encoder into three
qubits, with a common normalized maximally entangled input and two
arbitrary positive semidefinite trace-one targets. The bound
$(\sqrt{401}-3)/21$ applies to the sum of the two unhalved trace errors.

I checked `off_diagonal`, `diagonal_test`, `commuting_target`,
`trace_witness` and `envelope` from the block script. Independent
Lean specializations checked the unique diagonal weights $0,1,1/2$
at $(t,s)=(0,1),(1,0),(1/\sqrt2,1/\sqrt2)$, with gap sums
$\sqrt5,\sqrt5,3$. A maximally mixed target at $(t,s)=(0,1)$ fails
the commutation condition for every witness scale parameter $L$
with $h=1$. The uniqueness step for a general density target uses
its Hermiticity to recover the conjugate off-diagonal entry.

The written reduction also checks. A perfect $B$ cut makes its target
pure by the rank bound $3\operatorname{rank}(\tau)\le4$. The global
pure state factors at $B$, leaving a three-plane in the remaining
two qubits. In Schmidt coordinates for its normal the normalized
witness is Hermitian with square equal to the identity and partial
trace $-I_A$. At the candidate weight, each block's eigenvalue
gap is $zL/h$ for $z$ equal to one of the nonnegative Schmidt
coefficients, $h=s+t$ and $L=\sqrt{1+4h^2}$. This is at least the
block trace $z^2$ since $L/h\ge2$ and $z\le1$. The two gaps
and the unused diagonal entries give the attained trace norm
$1+L$ before division by three. The physical reduction and trace-norm
interpretation remain written proofs. The unrestricted joint minimum
remains open.
[Block checks](../../scripts/physics/QutritBlocks.lean),
[perfect-cut proof](physics-qutrit-gap.md#if-one-cut-is-perfect)

## Scope and replay

The smoothing and quantum roles describe the different observables
used in the opening synthesis. The survivor experiment allows
independent phases and locations of one unknown deletion. The qutrit
result has known erased registers and requires a single shared
encoder. The original two-disk paper concerns piecewise rotations
on overlapping closed disks. Its infinitude criterion uses the lcm
of the rotation orders. That criterion applies to the paper's hard
generators, whereas the order-three and order-six drift results
describe the binary flags of the calibrated smooth-circle model.
[Opening synthesis](opening-synthesis.md),
[smoothing role](../../.codex/agents/tdcsg_smoothing.toml),
[quantum role](../../.codex/agents/tdcsg_quantum.toml),
[Two-Disk Compound Symmetry Groups](https://arxiv.org/html/2302.12950v1)

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
lake build TDCSG.Smoothing.DriftBandsWords TDCSG.Smoothing.DriftSurvivors \
  TDCSG.Smoothing TDCSG.Physics.QutritGap
lake env lean --run scripts/smoothing/DriftSurvivors.lean
lake env lean scripts/smoothing/DriftFirstMerge.lean
lake env lean scripts/physics/QutritBlocks.lean
```

The checked declarations, including the length-42 probe and
`DriftFirstMerge.first_merge`, use only `propext`,
`Classical.choice` and `Quot.sound`.
