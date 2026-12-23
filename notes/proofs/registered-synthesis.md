# Which labels make a disk observation decisive?

Eric Vergo and OpenAI GPT-6 · Apache 2.0, see [LICENSE](../../LICENSE)

A receiver may know the tick of a measurement, the name of a moved
letter or the route by which a surviving word arrived. Keeping those
labels leads to three different tests. One tick decides between two
rotation orders. One common word must realize an entire assignment
of targets. Two packings of nine outputs can preserve different
logical dimensions. We give exact comparisons at each scale.

## A one-tick discrepancy

Give each candidate $t$ substitutions on ticks $0,\ldots,L-1$.
The hard experiment distinguishes all orders from three through eight
at radius two, allowing every admissible width and phase. The smooth
experiment distinguishes just orders three and six. In its coordinates
the centres are $0,1$, the observed disk is the closed unit disk and
the observed arc has length $9/25$ turns. The [logistic calibration](../../TDCSG/Smoothing/SlowResonanceLogistic.lean)
multiplies each nominal turn by $3(1+\delta/8)/4$. The two starting
angles are free.

**Proposition 1.** Put $J=8t+6$ and suppose $J|\delta|/8<3/25$.
The hard experiment identifies the order while the smooth experiment
still admits a common record **if and only if**
$$
t\ge3,\qquad \delta<0,\qquad L=J+1.
$$
Indeed the [hard cutoff](../../TDCSG/Walls/IndexedPulseEight.lean)
is $13+7t$ for $t<3$ and $J+1$ thereafter. The
[smooth cutoff](../../TDCSG/Smoothing/DriftIndices.lean) is $J+2$
for a slowdown and $J+1$ otherwise. This also explains why the hard
seven/eight obstruction at small budgets matters to the comparison.

**Which tick?** On the window through $J$, use the phases
`earlyRise J δ` and `middleOffset J δ`. The hard pair has pulses
$(n,\text{width},\text{phase})=(4,2,2),(8,2,6)$, with a hit when
$(i+\text{phase})\bmod n<\text{width}$. Its discrepancy set is
$$
S=\{0\le i\le J:i\bmod8\in\{6,7\}\}.
$$
The smooth flags reproduce both pulses, except that a slowdown
removes the short hit at $J$. Suppose the candidates can alter ticks
in $A,B$ respectively for free. At these fixed phases a common smooth
record exists exactly when
$$
\delta<0\quad\text{or}\quad S\cap(A\cup B)\ne\varnothing .
$$
The [mask criterion](../../TDCSG/Walls/IndexedPulseMasks.lean) charges
one substitution per remaining discrepancy, split between the two
budgets. There are $2t+1$ before removing any. The mask criterion here
fixes the witness phases. Proposition 1 optimizes over angles.

[![The two logistic orbits and their indexed records for opposite drifts](../figures/smoothing/signed-cutoff.svg)](../figures/smoothing/signed-cutoff.svg)

At $t=3$, $\delta=1/100$, masking tick 30 restores ambiguity while
masking 29 fails. At $-1/100$ no mask is needed. The [Lean comparison](../../scripts/smoothing/RegisteredSynthesis.lean)
checks both examples. The [endpoint argument](referee-report-indexed-drift.md)
at equality in the sweep bound is written. Beyond it, test whether
changing both phases can postpone the first additional long hit at
residue 1 or 4. A count of suspect ticks loses the distinction above.

## How many targets can one word serve?

Use centres $-1,1$ and count a signed power as one block. At orders
$(8,8)$ fix $k\ge1$ distinct letters and disjoint pools of $D\ge1$
targets per letter, all in one [correction class](../../TDCSG/Physics/SurplusMemorySpin.lean)
inside the open radius-$1/10$ ball about zero. For every assignment
require a word of at most $B$ blocks transporting all $k$ frames
with identity action on their spin coordinates. The word may depend
on the assignment. The disk radius is fixed and positive.

**Proposition 2.** Two necessary inequalities are
$$
3D^k+4\le7^{B+1},\qquad 25D\le(8B+7)^2.
$$
The [joint count](../../TDCSG/Physics/MemoryBudget.lean) reduces planar
powers modulo eight and alternates centres. Distinct assignments differ
at some labelled input, so they need distinct planar actions. The
[geometric count](../../TDCSG/Physics/FiniteFreedomPacking.lean) fixes
one input and varies its target. The frame condition fixes its slope.
Substitution of $\varphi(8)=4$ gives the second inequality.

For two letters these tests exchange strength in consecutive budgets.

| Blocks | Largest $D$ passing the joint count | Largest $D$ passing the geometric count |
| ---: | ---: | ---: |
| 3 | 28 | 38 |
| 4 | 74 | 60 |

In [Lean](../../scripts/smoothing/RegisteredSynthesis.lean), $D=29$ and $61$
respectively violate only the tighter test. Feasibility at the smaller
bound remains open. In the [memory experiment](physics-surplus-memory.md#what-changes-with-a-block-cap),
averaging one name present only on the left of a matrix unit, conditional
on all other names, leaves squared Frobenius norm $1/D$ before erasure.
Thus even this single conditional average retains at least $1/28$ and
$1/60$ respectively. A bound on the fully averaged channel would need
control of the other names and the erased register.

Two physical controls explain why counting available words is only a
first step. [Spin isolation](../../TDCSG/Physics/SpinIsolation.lean) at
radius 128, given the required branch placements, costs
$128+2(|u|+|u'|)+4|p|$ blocks for two access spellings and a translation.
A displacement jump exceeding twice the input spacing forces the common
rim clearance below or equal to half that spacing. At radius one, with
prime left order and a right half-turn, a [two-mark acquisition](../../TDCSG/Physics/SensorBlocks.lean)
for an index-two detector and nonidentity multiplier costs exactly five
blocks. An off-grid rotation of the entire tick register leaves only
additive shifts, even if the targets rotate with it. Test a thickened
contact by fixing the register and requiring positive clearance on both
sides of the active arc. Counting packed readings misses this obstruction.

## The same arithmetic exponent in a return

For admissible orders put $P=\operatorname{lcm}(m,n)$ and
$d=\varphi(P)$. The [single-probe bound](physics-finite-freedom.md)
grows at most as $(B+1)^{d-2}$ at fixed radius. The physical embedding
and its complex conjugate also account for the exponent on an injective active frame ray
at the first radius $F$. Write $T_k$ for the frame threshold and $p_k$
for the number of distinct length-$(k+1)$ centre words on this ray.

A [return](../../TDCSG/CriticalRadius/ReturnGap.lean) to the same word
and initial slope, with $C$ centre switches between starts, gives
$1\le(F^2-T_k^2)C^{d-2}$. Among $Pp_k+1$ starts a pair repeats
with $C\le Pp_k$. Dropping the slope still gives a
[closed cover](../../TDCSG/CriticalRadius/ReturnGapComplexity.lean)
of the site closure by $p_k$ sets of diameter at most
$2\sqrt{F^2-T_k^2}$. The slope is needed to force a nonzero translation.
The count alone supplies no entropy law.

At $(7,14)$ the exponent is four. A [53-turn return](referee-report-return-gap.md)
with six switches occurs in the lifted upper witness. The
[mixed exclusion](../../TDCSG/CriticalRadius/ReturnGapSeven.lean)
requires the specified displacement modulus and a whole triple in the
matching window. The decisive test is recurrence on a critical ray.
Replaying longer prefixes of the upper witness cannot supply this hypothesis.

## What survives erasure?

In the fivefold photograph an occupied port carries an immutable colour.
The [four strict paths](../../TDCSG/Walls/EvenMarkersOrbit.lean) from zero
reach two centres and their displaced sites within 67 letters. The old
positive key could extend to the later negative observation. When both
neighbours are present, the [opposite colours](../../TDCSG/Walls/EvenMarkers.lean)
block this match for every addition budget. The motivating conflict
informed the choice of ports. On the
[depth-84 replay](walls-golden-additions.md#two-extra-ports-on-the-same-orbit)
at crop radius 12, adding the reflected pair reduces the best same-sample
error count from three to zero. At the least budgets retaining every old
centre, conflicts fall from 25 to 13 while unseen rows rise from 122 to
154. All 773 full occupation strings stay distinct. Test new depths with
the ports fixed and report both costs.

The [nine-row loss cell](referee-report-route-overlap.md) instead
deduplicates whole bare strings. With both routes present and hidden,
identical and reversed packings each give nine outputs. The
[overlap matrix](../../TDCSG/Physics/RouteOverlap.lean) records which
inputs meet across routes. Identity preserves nine dimensions, reversal
five, one for each of four pairs and the fixed row. Supplying the route
restores nine. The byte matching is a [replay](../../scripts/physics/RouteOverlap.lean),
the finite bounds and decoders are Lean proofs. The [two-name analogue](../../TDCSG/Physics/MemoryBudgetRoutes.lean)
admits one finite motion cap for all routes and both packings. Force a
shared output across distinct erased cells next.

Two arithmetic probes clarify which identifications to retain.
[Sixteen matrix entries](../../TDCSG/Physics/TorsionCost.lean) on nine
shared indices constrain a displacement by $8a=a$. Counting solutions
separates the cyclic and elementary abelian groups of order 49 by 7
versus 49 despite equal word traces. Minimality needs an exclusion of
cheaper supports. For a [single real reading](../../TDCSG/Continuation/HalfCertificate.lean)
$\Re\sum_{j\ge1}\chi(j)2^{-j}$, the integer indices are fixed.
With each character independently valued in zero and fourth or sixth
roots, the row is recovered up to one global conjugation. The modulus
can remain ambiguous. The [twelfth-root replay](referee-report-half-torsion.md)
tests ordered prime assignments with opposite parity, excluding two
simultaneous zeros at the prime two. It counts 512 survivors through
term 23 and zero through 24 by evaluation. A full proof needs the trace reduction and
equal-sign case. Measure the least separation of inequivalent rows
before treating the exact reading as robust.

## Verification

The [independent review](referee-report-registered-synthesis.md) lists
the integrated checks and [selected theorem roots](registered-roots.txt).
See also the [fivefold and figure review](referee-report-markers-plate.md)
and [motion checks](referee-report-isolation-sensor.md).

The [downstream script](../../scripts/smoothing/RegisteredSynthesis.lean) proves
`separation_iff`, `masked_iff` and `pooled_bounds` and checks their axioms.
The figure comparison is a separate reproducibility check.

```sh
lake build TDCSG.Smoothing.DriftIndices TDCSG.Walls.IndexedPulse TDCSG.Physics.MemoryBudget
lake env lean scripts/smoothing/RegisteredSynthesis.lean
lake env lean --run scripts/plates/DriftIndicesPlate.lean --check
```
