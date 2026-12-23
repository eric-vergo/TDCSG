# Independent review of three sampling results

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

All three results passed. I inspected the Lean definitions and proofs and
checked fresh examples through `import TDCSG` before reading the three
reports and their scripts. The reports agree with the checked theorem
hypotheses and conclusions. The sampled axiom closures contain only
`propext`, `Classical.choice` and `Quot.sound`.

- **Fibonacci erasure.** `FactorLeak.weights_zero` uses the total and
  single-bit marginals of contiguous factors at one fixed slope.
  `record_distance` and `hull_distance` give distance one.
  `record_sample_distance_le_two` and `Puncture.distance_eq` give the
  sharp distance two for fixed return taps with a known erased set.
  The fresh `zero_orbit_valid`, `zero_orbit_row` and
  `zero_orbit_support` show that one legal zero-intercept fivefold
  path of 11 returns supplies all four rows at starts 0, 1, 2 and 3.
  The taps are 0, 2, 5 and 7 relative to each start. The row 0000 is
  impossible on a contiguous factor at this slope
  (`zero_row_not_contiguous`). The encoder corrects every singleton
  and fails on the first two taps (`zero_orbit_erasure`). The result
  assumes coherent encoding on the selected qubits. Approximate
  recovery and minimal tap spans remain open here.
- **Crossing tensor.** `CrossingPower.rank_bundle` and
  `mask_plane_iff` distinguish the physical sites from the
  independently addressable copies there. On the actual fivefold
  dense realization, `three_copies_bundled` checks term ranks 4 and
  16 on the two bundled cuts and rank 1 on the term's own mixed mask.
  `three_copies_plane` checks the exact term-count factors 1/2 and
  1/8 for the two supplied affine cuts and the independent menu,
  respectively, and rules out the mixed mask as an affine cut.
  Sharpness concerns the fixed expansion and these cut menus.
  `coefficients_eq_one` covers scalar reweighting of that expansion.
- **Mahler phases.** `Phase.tests_iff_dvd` gives the full kernel for
  positive strides with `Good a (d / gcd h d)`, zero constant
  coefficient and the stated degree bound. `Phase.integral_iff`
  and `Phase.blind` give the exact cutoff and an integral witness.
  Two congruent rows at base 32 still supply one complex phase and
  two real phases. The fresh `repeated_phase_card`,
  `repeated_phase_real_degree_three` and `repeated_phase_blind`
  verify this count, real recovery through degree three and blind
  inputs at degrees two and four, respectively. The control
  `bad_stride_all_phases` verifies that base 4 with stride 2 can
  miss a nonzero chain even under complete phase coverage. The
  prescribed sample counts suffice for exact recovery. Minimal counts
  and noise tolerance remain open here.

## Reproduction

From the continuation worktree at `codex/holonomy`:

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for file in TDCSG/Tiling/FactorLeak*.lean TDCSG/Tensor/CrossingPower*.lean \
  TDCSG/Continuation/MahlerPhase*.lean; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean "$file" || exit
done
for file in scripts/*/{SampleReview,FactorLeak,CrossingPower,MahlerPhase}.lean; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DautoImplicit=false "$file" || exit
done
```

The fresh declarations are in `TDCSG.SampleReview` in
[SampleReview.lean](../../scripts/reviews/SampleReview.lean).
