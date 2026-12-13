# Finite return orbits and integral dependence

Eric Vergo and OpenAI GPT-6.3 Astra

In [FiniteHolonomy.lean](../../TDCSG/Continuation/FiniteHolonomy.lean),
let `Γ : AnalyticPath.LoopFamily x` contain the constant loop and be
closed under reversal and concatenation. Take `a : Γ.common`, a germ
that lifts on each of these paths. Write `Γ.fixed` for the subalgebra
of germs fixed by all those lifts. The statements in the namespace
`AnalyticPath.LoopFamily` are

```lean
theorem finite_iff_relation :
    (Γ.orbit a).Finite ↔ ∃ p : Γ.fixed[X], p ≠ 0 ∧ aeval a p = 0

theorem finite_iff_isIntegral :
    (Γ.orbit a).Finite ↔ IsIntegral Γ.fixed a

theorem map_minpoly (h : (Γ.orbit a).Finite) :
    (minpoly Γ.fixed a).map (algebraMap Γ.fixed Γ.common) =
      ∏ b ∈ h.toFinset, (X - C b)

theorem least_degree (h : (Γ.orbit a).Finite) :
    IsLeast {n | ∃ p : Γ.fixed[X], p ≠ 0 ∧ aeval a p = 0 ∧ p.natDegree = n}
      (Γ.orbit a).ncard
```

## Proof

1. The domain condition is stable under continuation. To continue the
   endpoint of $\gamma$ along $\delta$, split the lift along
   $\gamma*\delta$ at the join. Reversal gives the inverse, and sums,
   products and complex constants are preserved. The theorem
   `mem_orbit` identifies the orbit with the endpoints of actual lifts.
   In particular the orbit contains the starting germ.
2. Every member of the common domain has an analytic representative
   because it lifts on the constant loop. If a product is zero near the
   base point, one factor has zeros arbitrarily near it in the punctured
   neighborhood. Isolated zeros then force that factor to vanish as a
   germ. This step gives an integral domain, which would fail for
   arbitrary function germs.
3. Apply each automorphism to a relation over the fixed algebra. All
   returns are roots of its image in the common domain, and the image
   remains nonzero by injectivity. The theorem `finite_and_ncard_le`
   bounds the number of distinct roots by the degree.
4. For a finite orbit, continuation permutes the linear factors of its
   product polynomial. Each coefficient therefore lifts to the fixed
   algebra, preserving monicity and degree. The bound in step 3 gives
   minimality. Moreover `aeval_eq_zero_iff_dvd` proves that this
   polynomial divides every relation in the fixed algebra by descending
   divisibility by a monic polynomial. For infinite orbits Lean's
   minimal polynomial is zero, and the only relation is zero.

## Scope

The constructor `LoopFamily.within` takes all loops inside any specified
set containing the base point. The fixed algebra contains every entire
germ by `entire_mem_fixed`. In particular the coordinate is available as
a coefficient. The theorem does not assert algebraicity over rational
functions of that coordinate. It presupposes liftability on the whole
chosen family. The [polynomial approximation criterion](holonomy-polynomial.md)
for a single path requires matching endpoint limits as well as estimates
at every precision. Section 4 of the [paper](../holonomy.md) instead
takes all individually admissible loops from a given starting germ, with
no closure assumption on that set of loops.
