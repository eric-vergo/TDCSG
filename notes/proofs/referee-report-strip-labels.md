# Independent review of the strip labels and plate

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The Lean results agree with the strip notes and plate. The mathematical
conclusion distinguishes two operations at width $2k$ for $k\ge2$.
Exchanging positive endpoints in both halves keeps the same point set
and the entire family of optimal one-loss encoders, while one endpoint
lift extends the menu and admits an additional optimal encoder.
The rank profile counts and read costs concern hidden binary tensor
terms and predetermined affine queries. Erasures concern the encoded
binary register. [Geometry](../../TDCSG/Tensor/StripLabelsGeometry.lean)
· [Relabelling](../../TDCSG/Tensor/StripLabelsMenu.lean)
· [Ranks](../../TDCSG/Tensor/StripLabelsRank.lean)
· [Read cost](../../TDCSG/Tensor/StripLabelsCost.lean)
· [Encoders](../../TDCSG/Tensor/StripLabels.lean)

## Downstream checks

I inspected the definitions and proof bodies and staged the statements
against `import TDCSG` before proving them or consulting the author
notes, scripts, or figure. The independent script checks eight targets.

- At width four with only the first pair exchanged, the sites stay
  injectively placed with six off the axis. Prefix 1 is unavailable and
  prefix 3 is available. The distinct terms `1000` and `0100` have
  identical profiles, while the actual prefix 3 witness distinguishes
  `0010` from `0001`.
- The ordinary strip needs four fixed reads. The one-pair strip has
  twelve profiles, needs three fixed reads to determine a profile, and
  cannot resolve every hidden term at any read budget.
- Precisely the positive endpoint at $(7,0)$ moves by $\mathrm{i}$.
  Row 7 is absent on the ordinary strip and has one fixed strict witness
  throughout an open neighborhood of the lifted strip.
- The same columns define an optimal encoder on the ordinary strip,
  each of the two tested relabellings, and the raised strip. They recover
  loss of bit 0 and fail for loss of bits 0 and 1. Any optimal encoder on
  the one-pair strip occupies row 2 and has zero amplitude on row 3 in
  every column. The raised strip has an optimal encoder outside that
  family.

[Independent Lean checks](../../scripts/reviews/StripLabelsReview.lean)

## Scope and figure

The general claim in §3.9 includes the needed bound $k\ge2$.
At $k=1$, the ordinary strip realizes the word `10` in row 1. Its
normalized basis state is an encoder of a one-dimensional logical space.
Every erased operator compresses to a scalar on that space, so the
encoder corrects every known singleton erasure. The fully exchanged
menu contains only the even rows and excludes `10`, so this encoder
fails the support condition there. The read-cost theorems concern
fixed queries. The perturbation proof for the rank obstruction treats
exchanges away from the final pair. Stability of the full raised menu
uses an open neighborhood for each placement. [Physics §3.9](../physics.md#39-which-measurements-still-identify-a-term)
· [Exact hypotheses and perturbation check](../../scripts/tensor/StripLabels.lean)

The two author scripts replayed successfully, including the exact
site coordinates, cut signs, menus, rank counts, read thresholds and
shared code in the plate. The generated SVG matches the checked-in
bytes. I rendered that SVG with `rsvg-convert` and inspected the
result. The three plots share their scales. The cut labels, menu
entries, nine-cell grid and lift marker are visible and agree with
the notes. The lines and points in the rendered figure use
floating-point screen coordinates. The mathematical checks use the
exact sites and cut signs. The local links in the strip passages and
proof notes resolve. The cited hypercube paper concerns doubly
resolving sets and coin weighing, as stated. [Strip note](strip-labels.md)
· [Plate note](strip-plate.md) · [Lu and Ye](https://arxiv.org/abs/2012.00396)

## Replay

`lake build TDCSG` completed and replayed existing unused-tactic warnings
in `CriticalRadius/Eight.lean` and `CriticalRadius/Twelve.lean`. The
independent and author scripts passed with warnings as errors. Their
axiom checks listed only `propext`, `Classical.choice` and `Quot.sound`.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake build TDCSG
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/reviews/StripLabelsReview.lean
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/tensor/StripLabels.lean
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true scripts/plates/StripPlate.lean
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2 caffeinate -i lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true --run scripts/plates/StripPlate.lean --check
```
