# Referee report on orbital capacity growth bounds

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The three Lean components support the claimed growth bounds. The site sets
come from orbits of closed disks about $-1$ and $1$. Capacity means an
isometric encoder on affine partition words with exact recovery after each
possible disclosed single-site loss. For $k\ge2$, `Fits.width` and
`Fits.sites` require width at least $2k$ and at least $8k$ distinct sites.
The bank quantifier fixes the endpoints before the grouping and initial mask.
[Capacity definitions and bounds](../../TDCSG/Tensor/CapacitySynthesisBasic.lean)

## Findings

- **Translation grid.** For both orders at least two and common order
  $L=\operatorname{lcm}(m,n)\ge3$, the origin supports dimension $k\ge2$
  at width $2k$ if $16k\le N^2$ and $r\ge16N+20$. The public translation
  theorem supplies a nonzero step and all its common-root multiples, in
  both signs, with radial margin 20. The slope argument needs the nonzero
  determinant and strictly positive real parts of the grid points. The
  sign choices and the positive coefficients give those real parts even
  with a vertical basis direction. The primitive count covers both
  boundaries of the coefficient box. The proof notes match the hypotheses.
  [Local translations](../../TDCSG/Supercritical/Translations.lean) ·
  [Grid bound](../../TDCSG/Tensor/GrowthGrid.lean) ·
  [Proof note](growth-grid.md)
- **Two half turns.** A seed supports dimension $k\ge2$ for some width
  exactly when $r>8k-2$, and width $2k$ suffices there. The upper count uses
  a strict horizontal projection for nonreal seeds inside the disk union.
  At $r=8k-2$ it gives at most $8k-1$ sites. Outside the union the orbit is
  a singleton, and real seeds are excluded by the line obstruction.
  The bank construction uses a positive height that can approach zero
  as the radius approaches the endpoint. The proof notes match the
  checked statements.
  [Half-turn threshold](../../TDCSG/Tensor/GrowthHalf.lean) ·
  [Proof note](growth-half.md)
- **Crystallographic upper bound.** For $L\in\{1,2,3,4,6\}$ the
  integer bound holds at arbitrary radii and for all seeds. The real
  dimension bound requires $\max(r,s)\ge0$ and $k\ge2$. The shifted
  coordinate intervals depend on the affine unit and the seed, so the
  estimate applies to arbitrary lattice translates. The proof note's
  count stated for $\max(r,s)\ge0$ is a specialization of the integer
  theorem. The sharp exponent two requires both orders at least two and
  $L\in\{3,4,6\}$. For $(1,3)$ the identity generator and the period-three
  generator give at most three sites at all radii and seeds, as the public
  probe `crystalOrderOne` checks. The upper-bound note, research
  directions and tiling agent brief now include the order qualification.
  [Upper bound](../../TDCSG/Tensor/GrowthUpper.lean) ·
  [Proof note](growth-upper.md) · [Research directions](../planning/physics-directions.md)

The short paper's abstract and §3.8 specify crystallographicity of the
least common multiple and require both orders at least two. The half-turn
paragraph gives the strict endpoint obstruction for nonreal seeds and the
line obstruction for real seeds. The crop claim agrees with `five_crop_iff`
for an infinite fivefold orbit, a positive crop radius and a nowhere dense
deletion above onset.
[Short paper](../physics.md) · [Fivefold crop](../../TDCSG/Tensor/CensoredSweepOrbit.lean)

The bounds price radius and site count. A sharp quadratic coefficient,
uniform cut clearance, generator-letter costs and preparation costs lie
beyond their scope. The noncrystallographic onset classification belongs
to the synthesis review.

## Verification

I read the library definitions and proofs, ran `lake build TDCSG`, and
froze the [independent script](../../scripts/reviews/GrowthBoundsReview.lean) before
reading the authors' notes, scripts and agent instructions. The fresh
public-import tests cover signed translation replay at a nonzero seed,
common-root powers at the stated margin, both mixed-order orientations,
the grid at common order twelve, and the primitive census at side five.
They also check endpoint failure at every width, arbitrarily small
positive radius excess with a nonreal seed, an exact three-site half-turn
orbit, an unequal-radius crystal count, and an exterior singleton. An
infinite $(7,8)$ orbit demonstrates the need for the crystallographic
restriction on the upper bound. The added order-one check verifies the
scope of the sharp exponent. All three author scripts passed the same strict
settings. The axiom reports for the probes and checked public declarations
list only `propext`, `Classical.choice` and `Quot.sound`. The umbrella build
passed with existing unused-tactic warnings in `CriticalRadius/Eight.lean`
and `CriticalRadius/Twelve.lean`. Separate kernel replay is with the lead
reviewer.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for target in GrowthBoundsReview GrowthGrid GrowthHalf GrowthUpper; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/*/"$target.lean"
done
```
