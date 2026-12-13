# Referee report on supercritical geometry

Referee — OpenAI GPT-6.3 Astra, independent of the agents who wrote the eight modules below.

**Verdict.** I found no mathematical or statement defect in the reviewed modules.
For admissible orders, universal infinitude at a radius at least two gives universal
density at each strictly larger radius. At order five the separate triangle argument
includes the endpoint $2\sqrt{4-\sqrt5}$. The general argument leaves endpoint density
undecided.

## Scope

I reviewed `ChordGeometry`, `Descent`, `Density`, `FiveBound`, `FiveTriangle`,
`FiveCover`, `Family` and `FamilyThresholds` under `TDCSG/Supercritical`. I followed
their use in `Equality`, `FiveExact`, `CoreTransfer` and `FiveEndpoint` and checked
the public symmetry lemmas in `CriticalRadius/FoldedWalk`.

I wrote `Translations`, `TranslationContraction`, `TranslationDensity`, `Existence`,
`Necklace`, `Thresholds`, `Domains`, `Midpoints`, `FiveCore`, `FirstRadius` and
`OtherOrders`. I exclude those modules from this independent assessment. In
particular, the fivefold endpoint uses my midpoint subdivision and half-unit ball
lemmas. My checks of the composed statement include those dependencies, while a
separate reviewer must assess their proofs independently.

## Mathematical checks

1. **Descent and boundaries.** A nearest power about one centre puts a point at
   distance $d$ from that centre within squared distance
   $d^2+4-4d\cos(\pi/m)$ of the other. For $d\ge2$ the estimate never increases
   the squared distance when $m\ge3$. It drops by at least one when $m\ge4$.
   Thus alternating centres suffices even when one order is three. The open-seed
   argument fixes a smaller radius before descending. This supplies the strict
   margin required to reverse a path in an orbit closure. It avoids any continuity
   assumption about a disk permutation on its circle.

2. **Frontier geometry.** A chord of offset $|d|\le1$ crosses its rotation at
   distance $|d|/\cos(\pi/m)\le2$ from the centre. Since the larger radius is
   strictly above two, this is an interior crossing, including the limiting case
   $m=3$ and $|d|=1$. For a chord meeting the open core with $1<d<2$, a nearest
   turn gives a projection of the centre separation in $[1,2]$. The rotated foot
   lies inside the other disk and its chord has absolute offset at most one there.
   The transfer uses parallelism at that interior foot. The resulting contradiction
   removes the frontier from the core. Connectedness then applies because the orbit
   actually meets the core. This proves the strict-radius assertion of `Density`.

3. **The unit ball.** For orders at least five the cosine bound $3/4$ suffices.
   Within distance $3/2$ of a centre one turn block reaches norm at most one.
   For $3/2\le d<2$, a turn toward the other centre gives squared distance at
   most $4+d^2-3d\le2<9/4$, reducing to the first case. The transport of
   infinitude from zero to every seed in `FiveBound` assumes equal orders.

4. **The fivefold certificate.** At radius two the orbits are finite, so a
   minimum distance to the left centre exists in the symmetrized orbit.
   Negation bounds the real part after the sector turn, and conjugation selects
   the upper half. The resulting triangle has vertices $-1,0,i\tan(\pi/5)$.
   The proof transports the bound on the norm back through each symmetry.
   It never requires the reflected point to belong to the original orbit.

   The four subtriangles use words of lengths $6,0,7,3$ in vertex and then
   central order. Each word's allowed set intersects a closed disk with the
   inverse image of the next allowed set under a global affine turn. This makes
   checking the three vertices sufficient, including boundary contacts.
   Doubled coordinates require squared disk radius
   $4(2\sqrt{4-\sqrt5})^2=80-32\varphi$, where $\varphi=(1+\sqrt5)/2$.
   The doubled target has squared radius one. The certificate checks these
   inequalities by exact arithmetic. The final transfer uses the dense set of
   seeds whose paths avoid the circles when reversing the approach to the ball.

5. **Physical and spin parameters.** For distinct centres $a,b$, normalization
   multiplies distances by $2/|a-b|$. All four physical infima therefore scale
   by $|a-b|/2$. The empty-set branch uses the real infimum convention.
   The spin loci use the squared norms for the two radii, with the equal-radius
   comparison restricted to the encoded ray. The ray theorem concerns positive
   radii and excludes coincident physical centres from the normalization.

## Checks on built Lean modules

I imported the compiled modules into a fresh Lean process. Five independent
`example` statements elaborated with the following conclusions.

- Under the explicit order and least-common-multiple assumptions, if every seed
  of `diskUnion r r` has infinite orbit and $2\le r<s$, then for every seed $p$
  of `diskUnion s s`, this union is contained in `closure (orbit m n s s p)`.
- At orders at least five and radius at least two, every seed of `diskUnion r r`
  reaches a point of norm at most one.
- Each point of the triangle with its tangent coordinate written out reaches
  norm at most $1/2$ at the explicit radical radius.
- At that radius every seed of the full closed union has orbit closure **equal**
  to the union.
- The infimum for universal infinitude written using `orbitAt` and the two
  physical closed balls equals half the centre separation times the corresponding
  infimum written using `orbit` and `diskUnion`.

For example, this endpoint check can be run after importing
`TDCSG.Supercritical.FiveEndpoint`.

```lean
open TDCSG TDCSG.Supercritical
open scoped Real

example (p : ℂ) (hp : p ∈ diskUnion (2 * √(4 - √5)) (2 * √(4 - √5))) :
    closure (orbit 5 5 (2 * √(4 - √5)) (2 * √(4 - √5)) p) =
      diskUnion (2 * √(4 - √5)) (2 * √(4 - √5)) := by
  rw [← necklaceRadius_five] at hp ⊢
  exact (denseOrbit_iff_closure_eq hp).mp (allDense_necklaceRadius_five.2 _ hp)
```

Lean's `#print axioms` listed only `propext`, `Classical.choice` and `Quot.sound`
for `chordGeometry_false`, `orbit_meets_core`, `orbit_subset_closure_of_lt`,
`allDense_of_allInfinite_of_lt`, `allInfiniteAt_closedUnion_iff`,
`spinRadii_allInfinite_eq_Ici`, `exists_five_triangle_two`, `five_cover`,
`orbit_meets_unit`, `allInfinite_of_infinite_origin`, `five_properties_iff`
and `allDense_necklaceRadius_five`.

## Symmetry API and regression coverage

The three public results in `FoldedWalk` transport orbit membership under negation
and conjugation and preserve the symmetrized orbit under conjugation. All three
retain the nonzero order hypothesis and equal orders and radii. I compared their
proof bodies and checked the project for names that could become ambiguous.
Occurrences of those three names were confined to `FoldedWalk` and `FiveTriangle`.
The new client compiled and its application of symmetry preserves the original
seed's norm target. I found no conflicting declaration or use.

The full library build covers the other importers separately. My independent
checks cover the geometry modules and the fresh statements above. They do not
certify the completion of the separate full library build.
