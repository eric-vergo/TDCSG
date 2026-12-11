# Coordinate barriers for orders 8, 10, and 12

**Status.** Proposed lower-bound proof, pending Lean verification. The goal is to prove that
every orbit is finite strictly below the candidate critical radius. For matching rotation
orders, this suffices for group finiteness by
[`infinite_GG_iff_exists_infinite_orbit`](../TDCSG/CriticalRadius/Attainment.lean).
The existing [upper bounds](../TDCSG/CriticalRadius/Statements.lean) would then give equality.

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
`Y = √(Rcrit² − X²)`, where `Rcrit` is half the candidate critical radius in the existing
upper bound. Let `φ` be the golden ratio.

| Order | Step sizes | Parameters | Y |
| --- | --- | --- | --- |
| 8 | `(0,1), (A,U), (1,0)` | `A = U = √2/2`, `B = 1` | `3√2/4 − 1` |
| 10 | `(0,1), (A,U), (B,V)` | `A = sin 72° = φB`, `U = (φ−1)/2`, `B = sin 36°`, `V = φ/2` | `φ/2 − 3/4` |
| 12 | `(0,1), (A,U), (B,V), (1,0)` | `A = V = √3/2`, `B = U = 1/2` | `(9 − 5√3)/4` |

## Marked vertices and good levels

Fix `R < Rcrit` and choose `ε > 0` sufficiently small. Mark vertices with `x ≥ X−ε`
by `+1`. For orders 8 and 12 also mark their translates by `−1` in the x-coordinate when
both the vertex and its cap partner belong to the disk. Mark the central inversions of these
vertices by `−1` and all other vertices by `0`. The translated regions account for
horizontal unit steps. The regions of opposite sign are disjoint for small `ε`.

The marked vertices have `|y| < 0.1`. The local inequalities to prove are that every step
from a positive marked vertex either decreases `x` by `A` or swaps a cap vertex with its
translate, and that no `A`-step joins two marked vertices. The latter follows from
`U > 0.2`. Negative marks follow by central inversion. Vertical steps are excluded by the
bound on `|y|`. The tight exclusions are

- Order 10, the inward `B`-step from the positive cap:
  `(X−B)² + (V−Y)² = Rcrit²`.
- Orders 8 and 12, the outward `A`-step from a positive translated cap vertex:
  `(X−1+A)² + (U−Y)² = Rcrit²`.

At the limiting cap `x ≥ X`, these equalities bound the destination norm from below by
`Rcrit`. Use the strict margin `R < Rcrit` and continuity or compactness to retain the
exclusions after reducing the cap threshold by `ε`. Check the remaining step types
separately against the same cap and translated-cap inequalities.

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
complex point. The reachable set is therefore finite once the local exclusions and
good-level steps are formalized.
