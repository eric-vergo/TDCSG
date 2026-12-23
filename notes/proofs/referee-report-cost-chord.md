# Independent review of three translations, common words and mixed chords

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

All three claims hold under their stated hypotheses. The
[additional tests](../../scripts/reviews/CostChordReview.lean) use `import TDCSG`.

1. **[Three translations](three-translation-bound.md).** For the fixed mask
   $(2,-3,1)$ at $0,1,3$, `quadratic_failure` puts both estimates on the
   same finite signal of mass at most one. For any $K>0$ it has
   $K\varepsilon<|c(0)|^2$ and $3|c(0)|^3\le4802\varepsilon$ with
   $\varepsilon>0$. A constant signal has zero residual and Lean assigns
   its divergent norm sum the value zero (`unsummable_kernel`). The
   summability assumption matters. Three is the sharp natural power
   under dominance, including equality. For strict triangles the lower
   examples vary the weights. The general cubic upper bound remains open.
2. **[Common words](smoothing-shared-cost.md).** `run_gain_le` proves
   $K\le G^L$ for every grouping, including empty runs. Pair distances
   alone miss an obstruction. To exchange the two centers within strict
   tolerance one, a shortest word exists, yet any two runs fail
   (`exchange`). The center of the first run stays fixed during it and
   remains exactly one unit from the other center during the second.
   The grid bound is worst-case over targets. The explicit linear upper
   bound concerns one tuned family. Whether switching improves its
   growth rate remains open.
3. **[Mixed chords](critical-mixed-chord.md).** At orders $(4,5)$ and
   radius one, the left power $-2$ swaps $0,-2$. A zero power on the
   right tests $0$ successfully and fails at $-2$, so moving it changes
   activity while preserving the affine map (`left_half`, `zero_block`).
   The swap alone realizes a slope-$1/2$ record with no closed branch cover
   (`rational_cycle`). For a genuine cover the two seam words must differ
   because their outputs differ by $h\ne0$ (`distinct_seam`). At a
   transcendental first radius, every feasible fixed menu, slope and
   vector would have a positive gap above that radius, even after varying
   the phase and base (`menu_gap`). The gap may depend on the menu.
   Residue reduction preserves each disk test. The obstruction counts
   signed blocks and allows a visit to have no legal spelling at all.
   Algebraicity at seven remains open.

## Reproduction

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build +TDCSG
caffeinate -i lake env lean scripts/walls/MaskThree.lean
caffeinate -i lake env lean scripts/smoothing/SharedCost.lean
caffeinate -i lake env lean scripts/critical-radius/MixedChord.lean
caffeinate -i lake env lean scripts/reviews/CostChordReview.lean
```

All nine source modules passed direct recompilation. The axiom checks
on their 35 public theorems, the 13 named smoothing and chord examples
and all nine new tests found only `propext`, `Classical.choice` and
`Quot.sound`.
