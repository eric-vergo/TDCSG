# Referee report on movable fivefold cuts

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

At the switch radius $\sqrt{6-\sqrt5}$, widths 13 and 16 are sharp for realizing every prescribed walk with strict centered and movable witnesses, respectively. Some walks reach width 17. The exhibited retrace has 18 distinct rows, and 34 distinct rows are impossible at that width. `movable_menu_iff` proves the least radius for each prescribed walk at widths 3 through 16, on the closed-disk orbit of zero. [Lean statements](../../TDCSG/Tensor/MovableCut.lean)

## Verified scope

- `Sweep.movable` uses one bank of links before assigning occurrences or the initial word. The strict inequalities persist on an open neighborhood of independently movable sites. The witnesses are fixed there, and the menu includes every realizable word, even when an additional cut has an endpoint on its line. `movable_of_order` only needs a strict witness per distinct word. In `Retrace.table v`, `v` is the row at gap 0. Gap 25 starts the cyclic outward leg and has bits 0 through 8 toggled relative to `v`. [Sweep](../../TDCSG/Tensor/MovableCutSweep.lean) · [Sparse witnesses](../../TDCSG/Tensor/MovableCutSparse.lean) · [Retrace](../../TDCSG/Tensor/MovableCutRetrace.lean)
- `movable_bound` assumes distinct sites and containment of $2m$ distinct words. The threshold can move into a strict gap while keeping every site on its assigned side. At width 17, there are 34 sites in the half-plane away from zero and 34 disjoint reflected sites. The five sites that would be missed if the threshold reached the absolute projection of $2\phi u$ force the three outer sites on each ray to share a side history. The projection argument for `exists_separating_cut_of_full_menu` counts sign classes after deleting a redundant link and allows tied slopes. [Bound](../../TDCSG/Tensor/MovableCutBound.lean) · [Sign histories](../../TDCSG/Tensor/MovableCutBoundHistory.lean)
- Five downstream checks through `import TDCSG` show that the width-16 menu requires an offset for some row, the width-17 obstruction already holds for containment of the standard 34 rows, and the retrace both repeats a row and misses a specified word for every starting word. An exact width-one menu at radius 1 shows why the least-radius assertion needs a lower width restriction. Eight distinct even-parity rows on four bits fail the walk criterion despite the available sites. [Independent Lean checks](../../scripts/reviews/MovableCutReview.lean)

## Plate

The rendered SVG is legible at its declared 1440 × 826 size. Independent breadth-first enumeration in integer cyclotomic coordinates recovered all 71 points. Exact signs checked both split certificates and the link omissions. Comparing the SVG directly with the reconstructed data checked the disk centers and radii, 32 segments, 64 side-colored endpoints, seven unused sites, both cut lines and printed words, and the nine signed ray points including zero. The ray panel shows the intersection of the hypothetical strip with the ray line. The generated SVG matches the repository figure byte for byte. [Paired plate](movable-plate.md)

The largest number of distinct rows attainable at width 17 remains between 18 and 33. A first test toward sharpening the bound is whether the forced equal side histories require two links to be redundant across every width-17 placement. The scope of menus with strict witnesses sharing a common point away from zero also remains open here.

## Reproduction

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for src in MovableCutReview MovableCut MovableCutBound MovablePlate; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/*/"$src.lean" || exit
done
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean --run scripts/plates/MovablePlate.lean --check
```

The reported axiom dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`.
