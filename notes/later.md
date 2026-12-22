# Ideas for later

Authors: Eric Vergo, Claude Opus 5.6

Side ideas from the work on the blueprint. None of them is needed for the site. Each says what is known now.

## Small theorems

1. **Places from labels.** For a finite component of the center graph, the point has `5 · (labels) - (edges)` places: each label
   accounts for five places, and each edge glues two of them. It holds in both running examples, `5·6 - 5 = 25` and `5·131 - 144 = 511` (the 511 places are counted in
   floating point). A proof must say when two labels describe the same place, so special points such as the disk centers need care.
2. **The six-label component in Mathlib terms.** `TDCSGFigures.Examples.short_component` is about the computable definitions of the figures. The
   same statement for `TDCSG.Five.centerGraph` would remove the gap between the picture and the proof for this example.
3. **The computable tests agree with the definitions.** More generally: `TDCSGFigures.inWindow` and `TDCSGFigures.isGoodLevel` agree with
   `TDCSG.Five.InWindow` and `TDCSG.Five.IsGoodLevel` for every rational window center. This would cover all figures at once.
4. **Labels near the start.** The labels with `n_{k+2} = n_k - n_{k+1}` project to `√5 φ⁻ᵏ` for every `k`. The data file checks six of them.

## Questions

5. **Sizes of components that meet a wall.** In a random search over window centers, for radii from 2.09 to 2.14, every component found with
   a stair at a wall had 6 labels or at least 116. This is numerical and the search was limited. Is there a gap, and why?
6. **Which walls are touched?** In the 131-label component only 2 of 144 edges stand at a wall. How often does a walk touch a wall as `r` approaches the critical radius?
7. **The last wall.** For a fixed point and counter, the walls near floor 0 disappear one by one as `r` grows. Their order follows the continued fraction of `φ`: gaps between
   neighboring walls were 3, 5, 8 at `r = 1.8` and 55, 89, 144 at `r = 2.13` in a floating-point count. The three-gap theorem should explain this.

## Figures

8. **An explorer for one point.** Sliders for `r` and `x`, with the window, the component and the walls of all five counters. The search is already exact for rational values.
9. **A roomier six-label example.** At `r = 2.13`, `x = 0.073` in place of `0.07` (mirror image: `0.927`) roughly doubles the distance of the wall's line from the strip, to about 0.005 (floating point). The number is less simple.
10. **A film of all five counters as sound or as a score.** Each step moves one of five lines by one; the 14-step walk is short enough to read as notes.
11. **A kernel check of the 511 places** of `z = -0.6`, next to the 25 places of `z = 0.86`.
