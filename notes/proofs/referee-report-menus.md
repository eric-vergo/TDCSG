# Independent review of three finite menus

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**All three results passed.** I checked the definitions, hypotheses and
proofs, rebuilt `TDCSG` and proved [nine independent checks](../../scripts/reviews/MenuReview.lean)
through `import TDCSG` before reading the authors’ tests and articles.
The 50 public theorems, including `Supported.span_all`, and all nine
checks use only `propext`, `Classical.choice` and `Quot.sound`.
The three specialist scripts passed. Their statements and articles agree
with the summaries in [physics](../physics.md), [orbit tensors](../orbit-tensors.md)
and [physics directions](../planning/physics-directions.md).

## What survives loss

1. **[Even interval tables](pattern-rigidity.md).** In `Code.ten`, arbitrary
   phases and any unitary on five logical letters preserve the chosen
   odd parity of occupied classes on ten sites. The results
   `normal_form` and `recoverable_iff` give
   exact recovery for precisely the empty set and singletons. The decoder
   knows the missing sites. In the complementary-pair basis `Code.seam`
   shows that losing $\{9,0\}$ preserves equality of the erased outcome
   probabilities across letters but exposes a logical off-diagonal entry.
   The [four-site rotation](../../scripts/tiling/PatternRigidity.lean) changes
   the compressed matrix while preserving failure of recovery.
   `Code.two` exhibits a one-letter code tolerating total loss.
   `odd_slack` verifies two adjacent occupied classes at five sites.
   Classification at general odd width remains open here.
2. **[Mahler rows](mahler-distance.md).** With $a\ge2$, $h,D>0$, zero
   constant term and positive strides satisfying `Good` after reduction,
   `Rows.mixed_iff` combines known deletions and unknown replacements.
   The universal uniqueness criterion is $g+e+f<d_{\min}$. For every
   pattern of at most $g$ deletions, all candidates within $e$ and $f$
   row changes of the same received data must agree on the positive
   chain totals. To see sharpness, `Rows.puncture` allows
   deletion of up to $g$ disagreements of the attaining pair, and
   `exists_received_iff` splits the remaining disagreements. For the
   [six base-512 rows](../../scripts/continuation/MahlerDistance.lean), `Rows.one_of_each`
   gives uniqueness under one deletion and one replacement at cap seven.
   At cap eight that guarantee fails by equality. Each coordinate still
   has four readings. The metric charges a whole row for any changed tuple.
3. **[Crossing cuts](cut-discrepancy.md).** `Cuts.sharp` verifies the
   normalized half guarantee at seven copies and its failure at eight.
   The term must be chosen after seeing the placement. `Cuts.prescribed`
   gives every proposed term an admissible cut of rank one by placing
   all excluded sites on the line and all included sites at one.
   `Cuts.collapsed` proves that coincident sites can leave no admissible
   cuts. The [orbit and collinear controls](../../scripts/tensor/CutDiscrepancy.lean)
   check both sharpness on distinct sites in a prescribed fivefold orbit
   at the necklace radius and a nonempty menu with full rank.

## Deleting partition words

Here is a written consequence for the exact $2m$-row table, $m>0$.
How many row labels must be removed before some term can beat the
simultaneous rank floor? The minimum is **$m$ for odd $m$ and $m/2$
for even $m$**.

For a fixed term call a row near if its distance is at most
$\lfloor(m-1)/2\rfloor$. All near rows must be removed and this suffices
by the [rank formula](cut-synthesis-rank.md). Complementary rows have
distances summing to $m$, so each pair has one near row unless both
distances equal $m/2$. Ties require even $m$. Among the $m$ prefixes
of lengths zero through $m-1$, consecutive distances differ by one,
so at most $m/2$ prefixes tie. The alternating term ties at every
even length by [alternating_mismatches](../../TDCSG/Tensor/SeparatedMasksRank.lean),
attaining that bound. This argument removes every cut of each deleted
word. Whether a new placement realizes exactly the remaining words
is a separate geometric question.

## Reproduction

Run from the worktree root in Bash or Zsh.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG || exit 1
set -- TDCSG/Tiling/PatternRigidity*.lean TDCSG/Continuation/MahlerDistance*.lean \
  TDCSG/Tensor/CutDiscrepancy*.lean
for f in "$@" TDCSG/Tiling/PatternCapacityUpper.lean \
    scripts/*/{MenuReview,PatternRigidity,MahlerDistance,CutDiscrepancy}.lean
do
  caffeinate -i lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true "$f" || exit 1
done
{
  echo 'import TDCSG'
  echo '#print axioms TDCSG.Tiling.PatternCapacity.Supported.span_all'
  awk '/^namespace / {ns=$2} /^theorem / {print "#print axioms " ns "." $2}' "$@"
} | caffeinate -i lake env lean --stdin
```
