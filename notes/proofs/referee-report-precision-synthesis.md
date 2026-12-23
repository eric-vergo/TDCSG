# Independent review of fivefold wall length and finite readouts

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

I inspected the Lean definitions and dependency proofs, rebuilt the public
library, then proved and ran five new downstream tests before reading the
author's synthesis or replay. The synthesis and the public test of the
joint experiment agree with the stated hypotheses.
[Library](../../TDCSG/Walls/PrecisionSynthesis.lean) ·
[Synthesis](precision-synthesis.md) ·
[Independent tests](../../scripts/reviews/PrecisionSynthesisReview.lean)

## Wall cost and the experiment

`Suppresses` tests every anchor of every prescribed orbit. A component
uses the actual disk permutations and checks both endpoints and all
intermediate prefixes. The anchor is reached in the original orbit.
The censor applies to the subsequent paths from that anchor. The
compact restriction in `cost_eq_compact` preserves the infimum even
when it is infinite. Truncation preserves active components and can
reinstate at most an isolated exterior anchor. Above onset, one
infinite prescribed orbit forces positive cost. The quadratic lower
bound uses this orbit, and the compact upper construction works for
the whole countable family with a common constant. Countability is
sufficient for finite cost. The necklace example gives zero cost on
an uncountable open set consisting of finite-orbit seeds. The
dimension obstruction concerns the infinite-orbit portion of the seed
set and uses the countable union of isometric wall images. The
dimension-one boundary, attainment in the positive finite regime
and the upper rate near onset remain open in these artifacts.
[Safe-component review](referee-report-survival.md) ·
[Length review](referee-report-wall-length.md) ·
[Author examples](../../scripts/walls/PrecisionSynthesis.lean)

In `PrecisionChecks.joint_budget`, a strict budget gives a compact
wall chosen before the seed and both requests. For each eligible
choice, the two protected word lists share one anchor by taking
a common activation ball and avoiding every prefix of both lists.
The full component is finite. Both site tuples belong to its open
central crop and may overlap. The first tuple gives an exact and
locally stable affine menu. Its rank test recovers the whole labelled
profile with exactly $m$ deterministic adaptive queries in the worst
case. The mechanical test realizes the same rows with span $2m-2$
at slope $m/(2m+1)$, assigning an independent phase to each row.
The other tuple gives a width-$2k$ code for one disclosed erasure
when $0<\epsilon<\rho\sin(\pi/(4k))$, with
$0<\rho\le r-R$ and $m,k\ge2$. The excluded endpoint follows from
disk confinement even at other widths. The same wall can bound each
component individually while giving arbitrarily many sites in a
component chosen for each requested size. Physics §3.11 uses those
quantifiers and the same resource counts.
[Joint check](../../scripts/walls/PrecisionSynthesis.lean) ·
[Adaptive profile](../../TDCSG/Tensor/AdaptiveProfile.lean) ·
[Tap span](../../TDCSG/Tiling/TapDominoBasic.lean) ·
[Physics](../physics.md)

## Nine-turn provenance

| Direction | Result used in the synthesis |
| --- | --- |
| 11 | The dense-disk clearance converse reaches every smaller positive margin at width $2k$. The angular endpoint is excluded at any width. [Precision review](referee-report-precision.md#affine-clearance) |
| 10 | The base-512 classification fixes the 24 allowable positions, at least ten retained positions, degree at most eight and zero constant term. Exact recovery over $\mathbb Q(\zeta_3)$ can coexist with discontinuous inversion. [Precision review](referee-report-precision.md#phase-stability) |
| 3 | The full twice-in-order menu has exact deterministic adaptive profile budget $m$. The reversed six-bit menu has a different budget. [Adaptive proof](adaptive-profile.md) |
| 7 | The least uniform sparse-convolution power counts taps, and the fixed-polynomial power depends on unit-circle multiplicity. The first claim allows a constant depending on the tap pattern. [Sparse review](referee-report-sparse-power.md) |
| 8 | Open rim words with an unknown deletion and cyclic start have matching Lean rates along lengths with $N+1$ prime. The general all-length lower rate has a written proof. The seam-legal records have matched order $d^N/N^2$ at the calibrated resolutions. [Clock review](referee-report-clock-precision.md) |
| 2 | The mechanical reading matches the named columns of the affine table at the prescribed slope. The tap list is shared across independently chosen row phases. [Clock review](referee-report-clock-precision.md#mechanical-taps) |
| 9 | Finite affine-frame thresholds are attained and algebraic. Each lies below the attained free-right threshold, whose algebraicity stays open. [Frame review](referee-report-frame-order.md#finite-frames) |
| 4 | Cyclic routing attains the optimal hidden-loss Bell overlap. The sharp increasing-order value in Lean is for the rephased encoder. The polynomial identities are proved in Lean. Excluding attainment of the cyclic optimum over all increasing-order encoders uses a written reduction from general decoder saturation. [Frame review](referee-report-frame-order.md#hidden-loss) |
| 1 | Prefix protection, one-anchor survival for suitable thin censors, and wall length and capacity give the inputs for the joint test. [Survival review](referee-report-survival.md) · [Length review](referee-report-wall-length.md) |

The cross-track comparisons retain the normalization, selected supports,
calibration and observation order of their sources. The rank budget and
tap span in the joint experiment say nothing quantitative about disk
word length. The generalist briefing and routing guide point to the
new synthesis. Direction 11 links to the completed dense-disk proof.
Direction 1 uses positive-area thickening for its proposed uniform
size bound, a different model from the closed finite-length wall.
[Research directions](../planning/physics-directions.md) ·
[Routing guide](../planning/research-agents.md) ·
[Generalist briefing](../../.codex/agents/tdcsg_generalist.toml)

## Chord and length plate

The critical-radius panel plots unrestricted prefix images of the
whole chord against legal orbit points. I matched all 14 plotted
prefix segments and 1,001 orbit markers by independently evaluating
the turns and rounding the coordinates. The solid section of
`aba` marks the certified active third-branch interval $[3-2\varphi,1]$.
`outside_branch` confirms failure of the second turn at the other
end. The two inverse left turns in `AA` are legal across the critical
chord by `inverse_left`. Their image meets the image of `aba` at one
endpoint. In the common frame, the two full images occupy consecutive
equal intervals at every shift height. The right panel shows that
geometry at $r=R+1$ and marks one example hit.
[Rendered SVG](../figures/tiling/precision-plate.svg) ·
[Plate proof and generator](../../scripts/plates/PrecisionPlate.lean)

The finite `table` certificate matches two inputs per prefix in
cyclotomic coordinates. The affine formula extends each match to the
plane, with only a displacement parallel to the input chord. The
representatives include three pairs and the class of four consisting
of the empty prefix and all three full returns. I also checked the
eight classes by integer arithmetic in $\mathbb Z[\zeta]$, comparing
the rotation exponents and the transverse components of the
translations. The eight normalized projections of a suppressing
closed wall cover the interval $[-(r-R),r-R]$ and each projection
is $1$-Lipschitz. Thus `eight_test_cost` strengthens the linear
bound to $(r-R)/4$. This agrees with the synthesis, Physics §3.11,
and the displayed lower bound of $1/4$ for the zero orbit one unit
above onset. The
sharp constant and attainment are open.
[Plate guide](precision-plate.md) · [Physics](../physics.md)

## Independent tests and reproduction

The new tests use the actual zero orbit at $r=R+1$. Its infinite,
countable family of overlapping requests has positive cost and a
finite explicit strict budget. One compact wall within that budget
supports an arbitrary positive menu size together with a width-four
qubit at clearance $\sin(\pi/8)/2$ in one finite component. The
cutoff test excludes clearance $\sin(\pi/8)$ at every width in the unit crop.
A fixed compact wall keeps every component finite while the cropped
sizes are unbounded. The bounded open unit disk of seeds already
costs infinity by the dimension obstruction.

The umbrella build passed with replayed unused-tactic warnings in
`CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`. Both scripts
passed with warnings treated as errors. The five independent and
27 author axiom lists contain only `propext`, `Classical.choice` and
`Quot.sound`.

~~~sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for name in PrecisionSynthesisReview PrecisionSynthesis; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/*/"$name.lean" || exit
done
~~~

The plate passed the same strict Lean flags with `--run` and
`--check`. Its 16 printed axiom lists use only the same standard
axioms. A fresh `--plate` run in an isolated scratch directory
produced identical SVG bytes.

~~~sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
  -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true --run scripts/plates/PrecisionPlate.lean --check
~~~
