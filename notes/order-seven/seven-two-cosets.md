# The order-seven two-coset threshold

Authors: Eric Vergo, OpenAI GPT-6.3 Astra, and OpenAI GPT-6.2 Sol

An order-seven switch walk of infinite spatial range in a closed disk of
radius `r`, covered by at most two translates of a dense additive subgroup
of `ℂ` with a proper integer height, exists exactly when `2√2 ≤ r`.
Properness means that simultaneous bounds on the norm and the absolute value
of the height leave only finitely many subgroup elements. Below `2√2`,
every such finite cover needs at least three translates. The unrestricted
critical radius is still unknown and is strictly below `2√2` by the
certified upper bound `1.623576492`.
[Exact threshold and cover bound](../../TDCSG/CriticalRadius/SevenTwoCosetThreshold.lean) ·
[Unrestricted upper bound](../../TDCSG/CriticalRadius/SevenChordCopy.lean)

Lean verifies the two lattice geometry statements in Section 3. Here
`q = Letter.factor 7 .a`, `A = q`, `B = q⁻¹`, `C = q³`,
`λ = B − A`, `μ = A − C`, and `Λ = ℤλ + ℤμ`.

1. `∀ z : ℂ, ∃ y : ℂ, y − z ∈ Λ ∧ ‖y‖ ≤ Real.sqrt 2 ∧ ‖y + 1‖ ≤ Real.sqrt 2`.
2. `∃ z : ℂ, ∀ y : ℂ, y − z ∈ Λ → Real.sqrt 2 ≤ ‖y‖ ∨ Real.sqrt 2 ≤ ‖y + 1‖`.

The statements are `TDCSG.Seven.LatticeWalk.exists_lens_translate` and
`TDCSG.Seven.LatticeWalk.exists_lens_obstruction` in
[SevenLatticeLens.lean](../../TDCSG/CriticalRadius/SevenLatticeLens.lean).
Sections 2 and 4 are verified in
[SevenLatticeHeight.lean](../../TDCSG/CriticalRadius/SevenLatticeHeight.lean) and
[SevenLatticeConnection.lean](../../TDCSG/CriticalRadius/SevenLatticeConnection.lean),
respectively. The construction in Section 5 is
`TDCSG.Seven.exists_two_coset_walk_at_two_mul_sqrt_two` in
[SevenLatticeUpper.lean](../../TDCSG/CriticalRadius/SevenLatticeUpper.lean).
The reduction in Section 1 and the final equivalence are
`TDCSG.Seven.exists_lattice_step_walk_of_two_coset_cover` and
`TDCSG.Seven.exists_two_coset_walk_iff` in
[SevenTwoCosetThreshold.lean](../../TDCSG/CriticalRadius/SevenTwoCosetThreshold.lean).

## Four translates and all seven directions

At $r \le 1.6236$, the first 45 steps of every injective alternating
order-seven switch path use all seven directions. An infinite-range
alternating walk contains an injective path formed from edges of that walk,
so it also uses all seven directions.
[Finite paths and infinite walks](../../TDCSG/CriticalRadius/SevenDirectionSearch.lean)

For the finite certificate, rotate the omitted direction to $1$, then record
the offsets in integer coordinates for the six remaining roots. The physical
steps are twice the signed roots, so two normalized offsets must be at most
$r$ apart. The exact pruning trace checks all six choices of the first step.
It rejects a branch only when a vertex repeats or an integer lower bound
certifies squared distance at least $2.6361$, above $(1.6236)^2$.
[Pruning trace](../../TDCSG/CriticalRadius/SevenDirectionCertificate.lean) ·
[Squared-distance bounds](../../TDCSG/CriticalRadius/SevenOffsetBounds.lean)

A finite cover of an infinite-range switch walk at $r \le 1.6236$ by cosets
of any subgroup with a proper integer height needs at least four
representatives. An injective alternating path supplies six rationally
independent displacements. Proper height bounds the subgroup rank by three.
Three representatives can contribute at most two independent differences,
which would bound the combined rank by five. This covers $r_c(7)$ and the
certified close-pair radius $1.623576492$, where a finite dense cover exists.
Whether a finite dense cover with proper height exists at the critical
radius remains open. Its existence would make that radius the least element
of $J_7$.
[Four-translate lower bound](../../TDCSG/CriticalRadius/SevenThreeCosets.lean) ·
[Certified close-pair cover](../../TDCSG/CriticalRadius/SevenChordCopy.lean) ·
[Isolation radii](../critical-radius/isolation-radii.md)

For dense subgroups with a proper integer height, the four-translate lower
bound extends through $r = 1.7$. If a direction were missing, projection onto
its axis would leave three step sizes up to sign. Alternation and the
radius bound force the projected range to be finite. A finite dense coset
cover gives the walk closure nonempty interior, which is incompatible with
a finite projection.
[Missing-direction obstruction under density](../../TDCSG/CriticalRadius/SevenMissingDirection.lean) ·
[Interior from a dense cover](../../TDCSG/CriticalRadius/DenseCosetInterior.lean)

### Indicators of a four-coset cover

Suppose a walk uses all seven directions and is covered by four representatives
of a subgroup $H$ with a proper integer height. Choose a representative $b_i$
for each vertex, with $b_0$ the initial one. All four are used, since an
unused representative would give a three-coset cover of the same walk.
The three differences $b-b_0$ for $b\ne b_0$ are independent over the
integers modulo $H$. Indeed, an integer relation modulo $H$ with a nonzero
coefficient $m$ would let us multiply each direction displacement by $m$
and eliminate that representative difference. The six independent scaled
displacements would then lie in the group generated by $H$ and just two
additional differences, whose rank is at most five.

Orient each step from the left layer to the right. Its representative
difference modulo $H$ is the physical displacement $2\zeta^d$ for its
label $d$. Independence makes the integer representative coordinates of
this difference depend only on $d$. The seven coordinate vectors sum to
zero because $\sum_d 2\zeta^d=0$. For each nonempty subset of the three
noninitial representatives, sum the coordinates in that subset. This gives
a function $t$ of the direction taking values in $\{-1,0,1\}$ and summing
to zero. Along the walk its alternating increments reproduce the subset
indicator of the vertex representative. The trace starts at zero and stays
in $\{0,1\}$. Since every representative occurs, each of the seven traces
is nonzero and the traces distinguish the subsets. The direction functions
are therefore distinct as well.
[Lean indicator extraction](../../TDCSG/CriticalRadius/SevenCosetIndicators.lean)

### Five translates through radius $1.6236$

A 19-step certificate rules out seven distinct nonzero direction functions
of this kind on an injective alternating path at $r\le1.6236$. Start the
path on the left and rotate its first direction to $\zeta$, relabelling the
seven functions by the same rotation. The search records positions in
integer root coordinates and keeps two bit sets of possible functions
according to whether the current indicator value is zero or one. Every
branch is excluded by a repeated position and side, an exact squared
distance bound, or fewer than seven functions surviving the indicator
updates.
[Indicator bit sets](../../TDCSG/CriticalRadius/SevenIndicatorBits.lean) ·
[19-step certificate](../../TDCSG/CriticalRadius/SevenIndicatorCertificate.lean)

An infinite-range walk has an injective alternating path. Its first 45
steps use all seven directions, so any four-coset cover would supply the
seven indicator traces on its first 19 steps. Consequently every finite
cover by cosets of a subgroup with a proper integer height needs at
least five representatives at $r\le1.6236$. This includes the order-seven
critical radius and the certified close-pair radius.
[Five-translate lower bound](../../TDCSG/CriticalRadius/SevenFourCosets.lean)

## 1. Reduce to four directions

Apply
[`Seven.exists_nonprojecting_switch_ray`](../../TDCSG/CriticalRadius/SevenTwoCosets.lean)
to extract an injective sequence of position and side pairs. The sides
alternate, the displacement from the left side is twice a seventh
root, and the reverse displacement from the right side is minus twice a seventh
root. The direction labels take at most four values. A two-valued real
projection on the root directions is impossible even after discarding the
first step.

Lean checks all subsets of `Fin 7` with at most four elements. Each admits a
reflection about an index `m` with at most two equivalence classes, or is a
rotation or reflection of the indices `{0, 1, −1, −3}` for the
counterclockwise generator `ζ = q⁻¹`. For a label `j`, its reflection
class has representative `min (j − m) (m − j)`, with differences in
`Fin 7`. Multiplication by the root of index `−m` makes the real projection
constant on each such class. The projection obstruction therefore forces
the rotation or reflection into the four lattice directions.
[Direction classification](../../TDCSG/CriticalRadius/SevenDirectionGeometry.lean)

Subtract the disk center from each position and divide by two. Apply the
rotation or reflection to normalize the directions to `{A, B, C, 1}`
with clockwise `q = exp(−2πi/7)`. Left-to-right edges now take
`x ↦ x + V`, and reverse edges take `x ↦ x − V`, for `V` in this
four-element set. Norms are bounded by `R = r/2`. The change of coordinates
is injective, so the ray still has infinite spatial range. For the level
description below one may discard the first vertex if it starts on the
right.

## 2. Separate the integer levels

Write `A = c − is`, `B = c + is`, and `C = −d − it` with positive
`c, s, d, t`. Put `w = c + d`, `h = s − t`, and `D = 1 − A`.
Then `λ = (0, 2s)` and `μ = (w, −h)` form a real basis.
Let `H₀ = Λ + ℤD`. The displacement `D` has infinite order modulo `Λ`
because `1, q, q⁻¹, q³` are linearly independent over `ℚ`. Multiply a
putative relation by `q` to obtain a relation among powers of degree at most
four and use the degree-six minimal polynomial of `q`.
Expose the coefficient height `k : H₀ →+ ℤ` with kernel `Λ` and
`k(D) = 1`. The construction in
[`FrameTileConverse`](../../TDCSG/CriticalRadius/FrameTileConverse.lean)
provides the properness argument. Bounded norm and bounded height bound both
integer coordinates in the real basis. The subgroup is dense by
[`dense_of_mem_rotation_differences`](../../TDCSG/CriticalRadius/DenseGenerators.lean),
since it contains twice each of `D`, `D − λ`, and `D + μ`.

Starting at a left position `x₀`, the level `k` has left positions in
`x₀ + kD + Λ` and right positions in `x₀ + kD + A + Λ`. Edges labeled
`A, B, C` preserve the level and a left-to-right edge labeled `1`
increases it by one. The reverse edge decreases it by one. By properness the
walk must have unbounded level in at least one sign. To cross between levels
`k` and `k+1` it must have a left endpoint in `x₀ + kD + Λ` with
`‖y‖, ‖y + 1‖ ≤ R`. Consequently the lens
`K_R = {y : ‖y‖ ≤ R and ‖y + 1‖ ≤ R}` meets every coset in an integer tail.

For `R < √2`, use the point `z` from Section 3 whose entire lattice coset
misses the strict lens. By
[`CosetWalk.exists_large_height_near`](../../TDCSG/CriticalRadius/CosetWalk.lean),
applied to the height or its negative, there is a subgroup element `g`
arbitrarily far in the appropriate tail with
`‖x₀ + g − z‖ < √2 − R`. A crossing at its level has left endpoint
`y ∈ x₀ + g + Λ` in `K_R`. The point `y − (x₀ + g − z)` belongs to
`z + Λ` and lies strictly within each radius-`√2` disk by the triangle
inequality. This contradicts the obstruction.

## 3. Prove the exact lens covering radius

After translating the lens by `1/2`, its equation at radius `√2` becomes
`(|x| + 1/2)² + y² ≤ 2`. Let
`L = (1 + 2d)/(2(1 + w))` and `u = c + L − 1/2`.
With `θ = 2c` we have `θ³ + θ² − 2θ − 1 = 0`,
`d = (θ² + θ − 1)/2`, and `L = θ² − 1`.
In particular `L(2c + L) = 1`, and the definition of `L` gives
`(1 − L)(2d + 1 − L) = 1`. The unit norms then give the two contacts
`(u + 1/2)² + s² = 2` and `(w − u + 1/2)² + t² = 2`.
Rational bounds imply `0 < u < w/2`, `w > 1`, and `0 < h < t < s`.

For the obstruction use `z = u − 1/2 + is`. In column zero the minimum
absolute vertical coordinate is `s`. In column `−1` the ordinate is
`s + h` modulo `2s`, whose nearest representative to zero is `−t`.
Any other column has absolute shifted horizontal coordinate at least `w`.
Thus every translate has at least one endpoint at distance `√2` or more.

For covering, reduce the shifted horizontal coordinate to `[0,w]` by
`μ`-translations. If `x ≤ u`, use the current column and reduce the
ordinate to `[−s,s]` with a `λ`-translation. If `w − u ≤ x`, use
column `−1`, again reducing to `[−s,s]`. Both cases fit by the first
contact and horizontal monotonicity. For the middle interval write
`x = (1 − a)u + a(w − u)` with `a ∈ [0,1]`. The height allowances in
the two columns are at least `b = (1 − a)s + at` and
`b' = as + (1 − a)t` by convexity of the squared Euclidean norm and
the two contacts. They satisfy `b + b' = 2s − h` and `b,b' ≥ t > h`.
Take the ordinate `y ∈ [−s,s]` in the current column. If `|y| ≤ b`
it fits there. If `y < −b`, then `y + h ∈ [−b',b']`.
If `y > b`, then `y + h − 2s ∈ [−b',b']`. These last two
representatives lie in column `−1` and fit by the second allowance.

## 4. Connect the two crossings within each level

At radius `√2`, an incoming right endpoint `y` has
`‖y‖, ‖y − 1‖ ≤ √2`. An outgoing left endpoint `x` has
`‖x‖, ‖x + 1‖ ≤ √2`. When they are at the same level,
`y − x − A ∈ Λ`. A column consists of right positions of real part
`X` and left positions of real part `X − c`. In a common column opposite
sides differ vertically by odd multiples of `s`. For allowed endpoints the
difference is at most `2√2 < 5s`. A difference of `s` gives a direct
`A` or `B` edge. A difference of `3s` gives a path of three
`A,B` edges, with vertical increments all of size `s` towards the other
endpoint. Indeed the lower endpoint is at most `√2 − 3s < −s` and the
upper endpoint at least `3s − √2 > s`. Each intermediate ordinate is at
most as large in absolute value as the endpoint on the same side, so both
intermediate positions are in the disk.

The incoming column `X` belongs to `[1 − √2, √2]`, and the outgoing
column `X'` belongs to `[c − √2, c − 1 + √2]`. Their difference is
a multiple of `w`. The rational bounds on the coordinates give
`X' − X ≤ c − 2 + 2√2 < w` and
`X − X' ≤ 2√2 − c < 2w`. Thus either the columns coincide or the
incoming column is immediately to the right of the outgoing column.

In the adjacent case write `Z = X'` for the lower column coordinate.
Then `c − √2 ≤ Z ≤ √2 − w`. The lower column's right side at real part
`Z` connects via the reverse `C` edge to the higher column's left side
at real part `Z + d`. Both real parts have absolute value less than
`0.8`. Choose a right ordinate `Y ∈ [−t/2 − s, −t/2 + s]`
in the correct class modulo `2s`. The left ordinate is `Y + t`, so
both absolute ordinates are at most `s + t/2 < 1`. Both bridge endpoints
lie inside the disk. Connect the incoming right endpoint to the bridge's left
endpoint in the higher column, and its right endpoint to the outgoing left
endpoint in the lower column, using the same-column argument.

## 5. Build an infinite walk at the threshold

Choose `y_k ∈ (kD + Λ) ∩ K_{√2}` for each natural `k` by Section 3.
From the left position `y_k` take the edge labeled `1` to the right
position `y_k + 1` in level `k+1`. Section 4 connects it in that
level to `y_{k+1}` on the left. Arbitrarily high levels are reachable
from `y_0`, so the finite-degree switch graph has an infinite reachable set.
Apply [`SwitchWalk.exists_injective_walk`](../../TDCSG/CriticalRadius/SwitchWalk.lean)
and double the positions to recover a walk of radius `2√2` with centers
`−1,1`. An injective sequence of pairs has infinite spatial range because
there are only two sides.

The left positions after doubling are in `2H₀ ⊆ H₀` and the right
positions are in `2A + 2H₀ = 2 + 2H₀ ⊆ 2 + H₀`. These cosets are
distinct by
[`two_notMem_of_rotation_differences`](../../TDCSG/CriticalRadius/DenseGenerators.lean),
since `H₀` contains both `2(1 − A)` and `2(1 − B)`.
The same walk satisfies every larger radius bound.
