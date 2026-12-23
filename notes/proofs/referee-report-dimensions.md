# Independent review of three recovery bounds

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**All three results passed.** I read the definitions and proofs, rebuilt
`TDCSG` and proved [ten checks](../../scripts/reviews/DimensionReview.lean) through
`import TDCSG` before reading the specialist scripts and reports. I then
checked the scripts and compared the reports with the theorem statements.
The 55 public library theorems and ten review proofs use only
`propext`, `Classical.choice` and `Quot.sound` or a subset.

## What the tests distinguish

1. **[Known erasures](pattern-capacity.md).** `Supported.card_le` uses
   both diagonal and off-diagonal tests. With arbitrary amplitudes on
   the prescribed rows, `capacity` gives $\lfloor m/2\rfloor$ logical dimensions for
   $m\ge 2$. The decoder may depend on the loss and must recover every
   matrix unit. No row label survives. `eleven` gives exactly dimensions
   one through five. For the explicit encoder, `exchange_site` corrects
   $\{8,10\}$ and rejects $\{7,8\}$. The necessity in `recoverable_iff`
   needs $m\ge 4$. In `three_sites` the single logical letter survives
   total loss although no block survives. At zero sites `empty_table`
   excludes even one supported letter. The common table supplies the
   words. Coherent preparation is additional.
2. **[Coefficient fields](mahler-field.md).** At $a=2$, $h=9$, on the
   row $2+9j$, `ninth_roots` counts six conjugates over $\mathbb Q$ and one
   over $\mathbb C$. For zero constant term, `rational_threshold` gives the
   universal cancellation test exactly for $D<64$. In `complex_blind`
   an algebraic-integer example of degree two has total one at two
   and vanishes on the entire two-sided row. `bad_stride` exercises
   `Relative.blind` at $a=4$, $h=9$, $d=18$ where the reduced stride
   fails `Good`. The positive-stride and `Good` hypotheses remain in
   `Relative.orbit_iff` and `total_eq_of_samples`. These recover chain
   totals. Minimal sample counts remain open here.
3. **[Shared cuts](separated-masks.md).** `seven_copies` places 28
   distinct points in the left center's closed fivefold orbit at the
   necklace radius. Each site may use a different orbit element.
   Varying one shared cut gives eight crossing words, excludes the
   alternating mask and gives normalized rank threshold $1/2$.
   `outside_menu` reverses a normal to produce a nonempty proper cut
   outside every crossing word for any positive copy count with
   `ExactMenu`. Thus `ExactMenu.raw_iff` and `ExactMenu.recovery_iff`
   concern the designated menu and one fixed summand across its cuts.
   `prefix_rank_profile_injective` uses labelled observations.

A next test is to delete one interior prefix reading and compare the two
words obtained by exchanging unequal neighboring letters. Only that
prefix separates their rank profiles. This tests the loss of a labelled
observation separately from erasure of an encoded physical site.

## Reproduction

Run from the worktree root. The final command prints the axiom dependencies
for the library and review declarations.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG || exit 1
set -- TDCSG/Tiling/PatternCapacity*.lean TDCSG/Continuation/MahlerField*.lean \
  TDCSG/Tensor/SeparatedMasks*.lean scripts/reviews/DimensionReview.lean
for f in "$@" scripts/*/{PatternCapacity,MahlerField,SeparatedMasks}.lean
do
  caffeinate -i lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DwarningAsError=true "$f" || exit 1
done
{
  cat scripts/reviews/DimensionReview.lean
  awk '/^namespace / {ns=$2} /^theorem / {print "#print axioms " ns "." $2}' "$@"
} | caffeinate -i lake env lean --stdin
```
