# Independent review of erasure, orbit cuts and arithmetic sampling

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [three claims](support-menu.md) hold under the stated hypotheses.
The [independent checks](../../scripts/reviews/SupportMenuReview.lean) import
`TDCSG`. The following controls test where those hypotheses matter.

1. **Erasure.** On each opposite pair every diagonal matrix unit has
   scalar compression. The unit between patterns $00$ and $11$ has a
   logical cross entry of $1/2$, ruling out recovery (`diagonal_passes`).
   The decoder knows the erased set and acts on the full surviving
   register. Even zero columns pass detection, but fail the decoder's
   normalization condition (`normalization_matters`). For every finite
   binary family, DS and VC dimensions agree (`binary_dimensions`).
   The six-site code has distance two and both dimensions three.
2. **Orbit cuts.** For every $n\ge2$ and $r>0$, take $a=r/2$ and choose
   one $b\in(a,r)$ for both strict and closed reachability. For each
   fixed angle a single summand achieves the scaled factor one at
   every height. The two crossing directions together allow only
   $1/2$ (`crossing_and_parallel` and `Realization.recovery_iff`).
   At order four, setting $b=a$ preserves both cuts but a single left
   turn connects the two rows (`coincident_radii`). Projection margins
   alone cannot certify orbit separation.
3. **Residues.** At base 32 the rows $1+5j,2+5j$ sample roots of
   order five, giving coverage four. The finite blocks suffice for all
   zero-constant rational polynomials of degree at most $D$ exactly
   when $D<16$ (`rational_cutoff`). A complex combination of the
   readings of $X,X^2,X^4$ vanishes on both entire rows and survives
   at mode zero (`complex_failure`). At base $16=4^2$, the rows
   $4j,1+4j$ have apparent full coverage, but the reduced stride two
   fails `Good 4 2`. A degree-eight rational example passes every
   prescribed test while failing the chain test (`bad_stride`).
   The sharp degree cutoff leaves minimal block lengths open.

## Reproduction

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build +TDCSG
caffeinate -i lake env lean scripts/tiling/TilingDistance.lean
caffeinate -i lake env lean --run scripts/tensor/OrbitCrossing.lean
caffeinate -i lake env lean scripts/continuation/MahlerUnion.lean
caffeinate -i lake env lean scripts/reviews/SupportMenuReview.lean
```

All ten source files also passed direct Lean checks. The axiom audit of
their 74 public theorems and `TilingDistance.classify` found only
`propext`, `Classical.choice` and `Quot.sound`. The two numerical orbit
replays illustrate the signed margins. The general orbit proof uses
countability. The gate preparation is a written construction.
