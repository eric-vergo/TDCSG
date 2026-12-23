# Independent review of fivefold wall length and capacity

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

I checked the wall definitions, proofs and public imports on `codex/holonomy`.
The three results agree on the same path convention. Every prefix uses the
actual disk permutations at one fixed common radius, including the empty
and full prefixes. The starting point is therefore subject to the wall.
The model citation agrees with the source. The value
$R=\sqrt{3+\varphi}$ is also available as `criticalRadius_five` in Lean.
[Original paper](https://arxiv.org/abs/2302.12950) ·
[Fivefold radius](../../TDCSG/CriticalRadius/Five.lean) ·
[Safe paths](../../TDCSG/Walls/ThinWallBasic.lean)

## Findings

- **Upper bound.** One closed nowhere dense wall avoids any prescribed finite
  set and serves the saturation of a prescribed countable family of seeds.
  At each anchor in the saturation the union of safe endpoints over all
  path radii is finite.
  The radius used to reach the anchor may be different. The factor $1800$
  comes from $100$ indexed families, at most $9L$ levels in each family,
  and a bound of $2L$ on each chord length, where $L=r+1\ge1$. Countably
  many extra points contribute zero length. Truncation gives a compact wall
  for all path radii up to a fixed cap. The proof bounds the extra endpoints
  outside the active disks by the anchor alone.
  [Construction](wall-price.md) ·
  [Length estimate](../../TDCSG/Walls/WallPriceLength.lean) ·
  [Compact truncation](../../TDCSG/Walls/WallPriceCompact.lean)
- **Lower bound.** At a fixed $r>R$ the orbit must be infinite, the wall
  closed, and every component based in that orbit finite. The prefix shift
  sets then cover the closed central ball. Projecting perpendicular to the
  chord gives $2(r-R)\le P\mathcal H^1(D)$, with $P$ the number of prefix
  words. The packing proof gives $cr^2\le\mathcal H^1(D\cap
  \overline B(0,r+1))$ for $r\ge R_0$. The written $c$ and $R_0$ match
  the witnesses in Lean. The image balls are disjoint for each fixed
  prefix and can overlap across prefixes.
  [Lower bound](wall-lower.md) ·
  [Projection proof](../../TDCSG/Walls/WallLowerLocal.lean) ·
  [Packing proof](../../TDCSG/Walls/WallLower.lean)
- **Capacity.** At equal order $n\ge3$ and common radius, an arbitrary
  forbidden set leaves an infinite full component exactly when that
  component has unbounded logical dimension for one disclosed bit loss.
  For dimension $k\ge2$ the exact minimum is $2k$ bits and $8k$ distinct
  sites. The bound $5u+5$ for a component with $u$ sites off one line counts
  arrivals using a safe predecessor. After any finite additional deletion,
  one anchor from the original component, chosen once for every width,
  retains unbounded capacity. The test over all anchors is identical to
  the finite-component test even with a length budget.
  [Capacity proof](wall-capacity.md) ·
  [Lean declarations](../../TDCSG/Walls/WallCapacity.lean)

The direction guides and specialist briefing now use the infimum of
total lengths when stating the quadratic growth law. The upper bound on
that infimum uses the compact wall at cap $r$. The leading constant,
attainment, the upper rate near onset and a uniform component-size bound
remain open in this review.
[Physics directions](../planning/physics-directions.md#1-which-patches-does-the-dynamics-select) ·
[Research routing](../planning/research-agents.md) ·
[Quasicrystal briefing](../../.codex/agents/tdcsg_quasicrystals.toml)

## Verification

[LengthReview.lean](../../scripts/reviews/LengthReview.lean) imports only `TDCSG`.
Its six named checks establish the following.

1. `protected_common_wall` protects zero, fragments its full saturation,
   has positive length above onset and leaves an unlimited component elsewhere.
2. `compact_two_sided` applies both length estimates to one compact wall
   protecting zero in an actual infinite orbit.
3. `one_anchor_zero_price` uses a finite wall of zero length to cut a
   protected anchor at all path radii while another anchor in the same
   infinite orbit retains unbounded capacity.
4. `exterior_truncation_changes_component` exhibits the reappearance of an
   exterior anchor after truncation.
5. `two_forced_restarts` deletes the current anchor twice, giving a
   different survivor after each deletion and the sharp width law at the
   final anchor.
6. `half_turn_line_counterprobe` gives two points on a real line whose
   images under the same order-two turn lie on that line. This tests
   the order hypothesis of the geometric line lemma.

The build succeeded with replayed unused-tactic warnings in
`CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`.
The independent script and the three author scripts passed with warnings
treated as errors. All printed axiom lists contain only `propext`,
`Classical.choice` and `Quot.sound`.
[Upper checks](../../scripts/walls/WallPrice.lean) ·
[Lower checks](../../scripts/walls/WallLower.lean) ·
[Capacity checks](../../scripts/walls/WallCapacity.lean)

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
for name in LengthReview WallPrice WallLower WallCapacity; do
  env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean \
    -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/*/"$name.lean" || exit
done
```
