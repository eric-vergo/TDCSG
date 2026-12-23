# Independent review of disk transport, precision and loss

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [transport synthesis](transport-synthesis.md) passes review. I inspected the
Lean definitions, statements and proofs, rebuilt the integrated library and ran
fresh examples through `import TDCSG` before comparing the articles and six
component reviews. The kernel replay covered **163 listed library theorems
and 11 script theorems** with their dependencies. This is a selected replay
using Lean's default kernel. It gives no project-wide coverage guarantee.

## What transfers

* **Return words.** At phase $1/3$ I checked in Lean that orders 15 and 16
  have equal cyclotomic degree, yet only 15 admits an infinite track of the
  golden record. Even at 15 the raw centre sequence fails, as does the pair
  of empty words. [`tracks_record_iff`](../../TDCSG/CriticalRadius/SturmianRealization.lean)
  permits choosing the signed words and radius. For a prescribed pair,
  [`tracks_iff_selectedCost`](../../TDCSG/CriticalRadius/SturmianRealizationCost.lean)
  also requires the two global translations and a nonzero segment.
  Convexity extends the four closed tests along the branches. Irrational
  recurrence and continuity force both tests at the seam, even when the
  orbit misses it. The [plate](../figures/physics/transport.svg) shows
  lengths $5,6,5,6,6,5$ from the three-word chord on the left.
  The two-word test on the right concerns different data.
* **Lost observations.** I checked that zero nominal ticks allow no loss,
  that [`lost`](../../TDCSG/Smoothing/DeletedResonance.lean) changes from true
  to false at 29 ticks with two substitutions, and that the hard cutoff-eight
  experiment still admits a collision there. I independently formed the
  compacted words at 36, 37 and 38 ticks by deleting every possible position
  in each phase. Minimum pair distances were $6,7,7$ for the smooth
  four/eight pulses and $5,6,7$ for the hard orders three through eight.
  This tests [`single_tick`](../../scripts/critical-radius/SturmianRealizationTransfer.lean)
  at three substitutions. Comparing equal survivor counts instead gives
  the five-bit penalty in `equal_observations`. For intact flags, enumerating
  rational phase boundaries and intervening midpoints gave distances six
  then seven across the thresholds 30 and 29 at drifts $-8/225$ and $8/175$.
* **Arithmetic.** I applied [`noisy_recovery`](../../TDCSG/Continuation/ReadingPrecision.lean)
  to levels four and eight with strict error below $1/130050$. The answer
  identifies indexed rows up to simultaneous conjugation. Independently
  enumerating the unit characters on prime-power factors and comparing
  exact pairs of rational coefficients of $1,\sqrt3$ reproduced all six
  [gap rows](holonomy-twelfth-carry.md#precision), including 3,936
  presentations and 1,681 readings at cap 256. Those pairwise minima are
  experimental. The [cap-four control](../../scripts/continuation/ReadingPrecisionControl.lean)
  proves $4/35<1/7$. For prime seven I checked the 40-entry chain minimum
  and excluded `Chain 5 127`. Only the exponent $127$ transfers from the
  reciprocal gap. The separate sixteen-entry result counts seventh roots.
  Its [graph-to-support reduction](referee-report-doubling-parked.md)
  remains a written step.
* **Words and frames.** I checked the joint count against
  [`Pooled.joint` and `Pooled.geometric`](../../TDCSG/Physics/MemoryBudget.lean).
  One word must work simultaneously on every labelled probe for a given
  assignment. The [seven-block square swap](../../scripts/physics/ThickClock.lean)
  concerns positions. The [even sign restriction](../../TDCSG/Physics/ParkedSpin.lean)
  assumes global plane identity and observes the entire strict register.

## What survives a change of crop

The [training replay](../../scripts/physics/CrossCell.lean) gave 382 pooled outputs
in the original order, 191 after reversal, 178 cross-cell coincidences
and a smaller erased fibre of size at most four for each outside row.
The dimensions nine and five use positive route probabilities summing
to one, exact recovery of every matrix unit and decoder completeness.
I used `coherent_copy_iff` in Lean to rule out copying the route label
when both output maps are the identity on a two-element register.

I reproduced all six [holdout crops](walls-marker-holdout.md) and compared
the 205 changed rows at depth 93, radius 13 against the full export.
Of 78 conflicts, 42 cleared and 36 persisted. The two new conflicts
at $\pm(5,8,4,0)$ have charges $(10,11)\to(11,11)$.

**Additional finite control.** To repeat the comparison, run
`lake env lean --run scripts/walls/MarkerHoldout.lean --rows 93 13`.
Skip the 123 `absent-target` lines. Read the tab-separated columns as
strings, preserving leading zeros. All 1,069 `whole` words differ. Each
of `keptPlus` and `keptMinus` is injective. Their union has 2,138 words.
Reversing the characters of each `keptMinus` word matches plus row $i$
to minus row $1068-i$ in zero-based export order. Of these ordered
matches, 1,054 change the pair `(lostPlus, lostMinus)`.

Group by that pair to obtain cells. The unique largest cell has nine
rows with both strings zero. Count the two lost columns separately.
For each outside row take the smaller of its two counts over the full
crop. The maximum is **21**, attained at
$(-5,-8,-6,-4)$ with counts 21 and 147. The training proof's one-pass
restriction to a single cell therefore fails as a test here.

For a proposed dimension ten, simultaneously discard every row for
which either current column count is at most nine. Recount after each
round. The sizes are $1069\to223\to47\to27\to27$. Order the two remaining
strings in each column as the all-zero word of length 22 followed
by `0000111101001011110000`.
The cell sizes, with plus indexing rows, are
$\left(\begin{smallmatrix}9&8\\8&2\end{smallmatrix}\right)$.

**Next test.** For disjoint receiver images, try eight logical basis
vectors each split equally between the two off-diagonal cells. Split
two more between the diagonal cells. Use distinct rows within each cell.
Check all matrix units and justify repeated support restriction. For a converse,
test whether the four compressed cell effects
$X,pI-X,qI-X,(1-p-q)I+X$ with those rank caps force $p=q=1/2$
above dimension nine. Here $p,q$ are the scalar row and column
compressions. The two middle kernels test $p=q$ and the outer kernels
test $p+q=1$. If both hold, test $\operatorname{rank}X\le2$ and a
dimension bound of $2+8$. These are proposed tests. The larger crop's
capacity remains unsettled here.

## Where rank stops

I checked [`exists_rank_bound_eq`](../../TDCSG/Physics/MemoryTail.lean)
at trace one, rank budget two and target $I_5/5$, obtaining unhalved
trace norm $6/5$. For an erased block the survivor cap must cover all
selected rows together. The [qubit replay](../../scripts/physics/MemoryTail.lean)
separately verifies physical attainment at $1/2$.

I checked the [written nine-row argument](referee-report-realization-tail.md#nine-row-cell-calculation-in-writing).
For $Z=\operatorname{diag}(I,-I)$ the map $D\mapsto(D-ZDZ)/2$
removes the diagonal blocks without increasing trace norm. The remaining
upper block is a scalar shift of a scaled Hermitian compression. Its
singular values are the absolute values of its eigenvalues, even for
complex $\sigma_{01}$. For $K>5$ the forced positive and negative
directions supply $K-5$ opposite pairs.
Taking the five positive directions first attains the stated minimum.
This argument is specific to an isometry into the nine-row cell. Its
formalization remains open.

## Verification and replay

`lake build TDCSG` passed with existing unused-tactic warnings in the
eightfold and twelvefold radius modules. `lake test` passed 4,654 self-tests
and checked 16 animations with no engine errors or label gaps below
three pixels. I ran all 19 associated Lean scripts, checked both SVGs
against their generators and inspected the renders. Relative links in
the reviewed articles, reports and physics index resolve locally.
I did not check external sites.

The following commands run from the repository root in Bash. They use
the [library manifest](transport-roots.txt) and the public theorem names
of the three scripts. I also decoded the exported name indices and
verified each requested name appeared as a theorem. The four exports
contained respectively 51,751, 26,382, 13,828 and 19,277 distinct
theorem names, with overlapping dependencies. The only axioms across
the exports and the `#print axioms` checks were `propext`,
`Classical.choice` and `Quot.sound`.

```bash
set -eu
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
lake build TDCSG
lake test
d=$(mktemp -d .lake/transport-review.XXXXXXXX)
trap 'rm -rf "$d"' EXIT
awk '{print $2}' notes/proofs/transport-roots.txt > "$d/names"
( echo 'import TDCSG'; sed 's/^/#print axioms /' "$d/names" ) > "$d/Axioms.lean"
lake env lean "$d/Axioms.lean"
lake env leanexport TDCSG -- $(cat "$d/names") > "$d/library.ndjson"
lake env leanchecker --from-export "$d/library.ndjson"
for m in SturmianRealizationTransfer ReadingPrecisionControl TransportPlate; do
  lake env lean -R scripts -o "$d/$m.olean" scripts/*/"$m.lean"
  awk -v m="$m" '/^theorem / {print m "." $2}' scripts/*/"$m.lean" > "$d/$m.names"
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
    leanexport "$2" -- $(cat "$1/$2.names")' _ "$d" "$m" > "$d/$m.ndjson"
  lake env leanchecker --from-export "$d/$m.ndjson"
done
lake env lean --run scripts/plates/TransportPlate.lean --check
lake env lean --run scripts/walls/MarkerHoldout.lean --check
```
