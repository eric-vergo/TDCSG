# Coordinate barriers for orders 8, 10, and 12

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol

The cap barriers prove that every orbit is finite below the critical radius for orders 8,
10, and 12. The proof passes from normalized walks to finite orbits and uses
`infinite_GG_iff_exists_infinite_orbit` to deduce group finiteness. At and above the
cutoffs there are explicit infinite orbits. [Orbit criterion](../TDCSG/CriticalRadius/Attainment.lean) · [Exact critical radii](../TDCSG/CriticalRadius/Statements.lean)

| Order | Critical radius | Equality | Algebraicity |
| --- | --- | --- | --- |
| 8 | √(10 − 5√2) | `criticalRadius_eight` | `isAlgebraic_criticalRadius_eight` |
| 10 | √(4 − φ) | `criticalRadius_ten` | `isAlgebraic_criticalRadius_ten` |
| 12 | √(40 − 22√3) | `criticalRadius_twelve` | `isAlgebraic_criticalRadius_twelve` |

Here φ = (1 + √5)/2. The algebraicity statements use rational polynomials of degree four.
[Lean algebraicity proofs](../TDCSG/CriticalRadius/Algebraicity.lean)

## Normalized walk

Write the disk centers as `c ∈ {−1, 1}` and the radius as `r = 2R`. For a physical point
`z` in its current disk, set `v = u⁻¹(z − c)/2`, where `u` records the cumulative rotation
factor. A rotation about the current center multiplies both `z − c` and `u` by the same root
of unity, leaving `v` unchanged. Switching to the other disk is possible only when the point
belongs to both disks. It sends `v` to `v ± u⁻¹`. Thus the normalized positions lie in the
closed disk of radius `R` and follow steps by signed nth roots of unity. The orientation `u`
and center `c` take finitely many values, so finiteness of the normalized positions implies
finiteness of the physical orbit. A point outside both disks is fixed.

Take `x = Im v` and `y = Re v`. The possible step sizes below list absolute coordinate changes,
with signs given by the roots of unity. Put `X = (A+B)/2` and
`Y = √(Rcrit² − X²)`, where `Rcrit` is half the critical radius. Let `φ` be the golden ratio.

| Order | Step sizes | Parameters | Y |
| --- | --- | --- | --- |
| 8 | `(0,1), (A,U), (1,0)` | `A = U = √2/2`, `B = 1` | `3√2/4 − 1` |
| 10 | `(0,1), (A,U), (B,V)` | `A = sin 72° = φB`, `U = (φ−1)/2`, `B = sin 36°`, `V = φ/2` | `φ/2 − 3/4` |
| 12 | `(0,1), (A,U), (B,V), (1,0)` | `A = V = √3/2`, `B = U = 1/2` | `(9 − 5√3)/4` |

## Marked vertices and good levels

Fix `R < Rcrit` and choose a threshold `T = X − ε` with `ε > 0` sufficiently small.
The positive marks are the points with `|y| ≤ Y` in the cap `x ≥ T`. At orders 8 and
12, also mark the points with `|y| ≤ Y` and `T − 1 ≤ x ≤ R − 1`. A unit step in the
x-direction inside the disk moves between the cap and this translated interval. The negative
marks are the central inversions of the positive ones. The two sets are disjoint because
`T > 1/2` and `R < 1`. Every point in the disk with `x ≥ T` has `|y| ≤ Y` by the
bound `R² < T² + Y²`.

An edge from a positive mark either swaps a cap vertex with its translate or decreases
`x` by `A` and lands at an unmarked point. The y-displacement of an `A`-step is
`U > 2Y`, which prevents its endpoints from both lying in the marked strip. A step of
size 1 in the y-direction leaves the disk. For an outward `A`-step from the cap,
`T + A > R`. For the other exclusions the tight estimates at the limiting threshold
`T = X` are

- At order 10, the inward `B`-step from the positive cap is excluded by
  `(X−B)² + (V−Y)² = Rcrit²`.
- At orders 8 and 12, the outward `A`-step from a translated cap is excluded by
  `(X−1+A)² + (U−Y)² = Rcrit²`.

The margin `R < Rcrit` lets these estimates survive the small decrease from `X` to
`T` by continuity. At order 12 the y-displacement of a `B`-step is sufficient on
its own because `V − Y > R`. Central inversion gives the corresponding restrictions at
negative marks. [Shared geometry](../TDCSG/CriticalRadius/CapBarriers.lean) · [Three sets of constants](../TDCSG/CriticalRadius/EvenOrderBarriers.lean)

Along a walk, write `x = x₀ + hA + kB`, with integer counters `h,k`. A signed `A`-step
changes `h` by `±1`. The other nonzero x-steps are integer multiples of `B`, including
the horizontal unit steps at order 12. Correct the first counter to `h − mark`. The local
step restrictions ensure that any step touching a mark preserves the corrected counter.
Thus a step that crosses from corrected level `m` to `m+1` has both endpoints unmarked.
Its x-midpoint has absolute value less than `B/2−ε`, since both endpoints satisfy
`|x| < X−ε` and the step changes `x` by `A`.

The midpoint is `x₀ + (m+1/2)A + kB` for some integer `k`. Therefore level `m` cannot
be crossed if this expression has absolute value greater than `B/2−ε` for every integer
`k`. Such levels occur in both directions by density of the irrational rotation by `A/B`
modulo 1. The recurrence lemma is
[`Five.exists_abs_le_forall_lt_abs_add_mul`](../TDCSG/CriticalRadius/Five/Levels.lean#L143).
Good levels bound the corrected counter and hence `h`. The bound on `|x|` then bounds
`k`, so only finitely many x-coordinates are reachable from the seed.

Apply the same projection argument after multiplying the walk by a nonreal nth root of
unity. This preserves the disk and the step set, and the two projections determine the
complex point. Hence the normalized walk and the physical orbit are finite.
[Projected counter proof](../TDCSG/CriticalRadius/ProjectedBarriers.lean)
