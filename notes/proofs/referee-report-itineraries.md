# Independent review of rim traces and directed returns

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

**Pass for both directions.** I read the four Lean modules, rebuilt
`TDCSG`, re-elaborated the modules and checked the
[independent tests](../../scripts/reviews/ItineraryReview.lean) before reading
the two reports and author scripts. The claims in
[rim traces](rim-trace.md) and [directed returns](directed-trap.md)
hold under the stated hypotheses.

## 8. Which side returns?

In [RimTrace](../../TDCSG/Smoothing/RimTrace.lean),
`conjugacy_word` advances the actual smooth word by two half steps.
The common order is positive, the rotation sign is positive and
$0<h\le 1/100$. Each bi-infinite ternary code has two physical lifts,
distinguished by the sign of the imaginary part. The switch count
determines whether a repeated block exchanges them. The fixed count
$9^m+1$ counts sites for $m>0$, including shorter periods dividing $m$.

* `ItineraryReview.doubled` uses one switch every four half steps and
  winding two above and zero below on stays. Two full words exchange the lifts.
  The starting point has least word period four.
* `boundary` checks order one at $h=1/100$, including 82 sites fixed
  by the second iterate. The [author tests](../../scripts/smoothing/RimTrace.lean)
  check 730 layer sites versus 128 strip sites at the third iterate.
  Repeating a periodic strip orbit supplies the past. An arbitrary
  forward strip itinerary alone gives no such argument.

[Entropy](../../TDCSG/Smoothing/RimTraceEntropy.lean) uses the complex
metric on sites of the two-sided layer. The lower bound separates
$9^m$ sites at one fixed resolution. The upper bound needs one side
and a finite extra window at each requested resolution. The resulting
$\log 9$ is per word of $4n$ letters. No uniform scale as $h\to0$
or whole-plane equality follows.

`reflected` also proves $\log 9$ for common **negative** rotation on
$\{\bar z:z\in K_h\}$. Complex conjugation intertwines the two half
steps and is a uniform isometry in both directions. This argument uses
the reflected starting set. Unequal signs remain a separate test.

## 9. Which walks can occur?

[DirectedTrap](../../TDCSG/CriticalRadius/DirectedTrap.lean) tests
closed walks in cell and coordinate without cut restrictions.
`Routes` supplies an executable successor at each point, including
seams. Injectivity is for the pair. Finitely many cells and a nonzero
direction then force infinitely many physical sites. The descent
keeps the finite endpoint order and all steps. Using this criterion at onset
requires a directed certificate there. It then implies algebraicity.

* `formal_only` adds both edges between cells 0 and 2 of the
  [tower](../../TDCSG/CriticalRadius/DirectedTrapTower.lean).
  Steps $1,-1$ close a graph walk. Neither added edge can land
  in its specified cell from a legal source. For irrational slopes
  the original graph is acyclic in cell and coordinate, so every
  closed walk of the enlarged graph fails a cut test.
* `half_cycle` checks the boundary of the irrationality hypothesis.
  At $\alpha=1/2$, eight selected moves return to cell 0 at zero
  with every source test satisfied.
* `eligible` and `seven_seam` use $\alpha=\cos(2\pi/7)$ and radius
  $1.624$. At arbitrarily small positive scale the unrestricted
  active return $4\to3\to2\to4$ coexists with an infinite disk
  orbit from the very same point. The choice to repeat cell 2
  at coordinate 3 is forbidden by the routing graph.
* `mixed_limit` finds a placement for $(5,10)$ and $\cos(2\pi/10)$
  at some $r\in[F,F+\varepsilon)$ with $0<\|v\|<\varepsilon$ for
  every $\varepsilon>0$. Neither attainment at $F$ nor placement
  at the sevenfold upper bound follows. The [author tests](../../scripts/critical-radius/DirectedTrap.lean)
  also exclude the golden slope at seven at every radius.

The tower reblocks into two ordinary translations at the same radius.
A stronger test would keep only edges executable somewhere and ask
whether longer cancelling walks still fail to share a starting point.

## Reproduction

Run from the project root. The review imports `TDCSG` and Mathlib's
entropy comparison for semiconjugacies. All three scripts passed with
warnings as errors. Their axiom checks printed only `propext`,
`Classical.choice` and `Quot.sound`.

```sh
export GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=2
caffeinate -i lake build TDCSG
for f in TDCSG/Smoothing/RimTrace*.lean TDCSG/CriticalRadius/DirectedTrap*.lean \
    scripts/reviews/ItineraryReview.lean scripts/smoothing/RimTrace.lean scripts/critical-radius/DirectedTrap.lean
do
  caffeinate -i lake env lean -DwarningAsError=true "$f" || exit 1
done
```
