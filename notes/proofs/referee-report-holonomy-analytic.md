# Independent referee report on analytic continuation and holonomy

Authors Eric Vergo and OpenAI GPT-6.3 Astra

**Reviewer role.** I independently checked the analytic results in
[the paper](../holonomy.md) §§1–6 and the
[path](holonomy-bridge.md), [polynomial](holonomy-polynomial.md) and
[finite orbit](holonomy-finite.md) proofs against the Lean definitions
and compiled modules. I found no blocking mathematical defect.

**Verdict.** Every analytic lift transports whole germs by a complex
algebra isomorphism on its path's domain. Polynomial sequences also
characterize the graph without assuming a lift. These conclusions alone
give neither a finite algorithm nor a polynomial relation over
$\mathbb C(z)$. Even a genuine change of branch may be impossible to
implement by any allowed change of input.

## Hypotheses that matter

1. [Lift](../../TDCSG/Continuation/BridgeLift.lean) requires an actual
   continuous path of analytic elements over the prescribed path.
   Equality at the join is neighborhood equality. The
   [algebra isomorphism](../../TDCSG/Continuation/BridgeAlgebra.lean)
   transports the coefficients as well as the argument. Splitting a lift
   proves necessity of the second domain test under concatenation.
   Reversal gives the inverse on the reverse domain.
2. [PolynomialTransport](../../TDCSG/Continuation/Polynomial.lean)
   requires a finite open time cover, disk containment, all precision
   levels, and both endpoint germs of the limits. Every active disk
   contains its path point in its interior. Thus the limit used there
   exists on a neighborhood. Overlapping times force agreement on the
   disk intersection. Separate visits can carry different branches.
   Only each individual [polynomial code](../../TDCSG/Continuation/PolynomialCode.lean)
   is finite rational data.
3. [Finite holonomy](../../TDCSG/Continuation/FiniteHolonomy.lean)
   uses a common domain for a family closed under concatenation and
   reversal and containing the constant loop. The constant loop both
   puts the initial germ in its orbit and guarantees analyticity in the
   common ring. The isolated zeros argument is needed to exclude zero
   divisors. The orbit product has invariant coefficients, and its
   monicity lets divisibility descend to the fixed ring. Distinct roots
   here mean distinct germs. The fixed ring contains every entire
   function, including transcendental functions of the coordinate.
4. [Finite affine holonomy](../../TDCSG/Continuation/PolynomialHolonomy.lean)
   allows all individually liftable loops. The permutation argument
   uses affine postcomposition of a lift, so it needs no common domain.
   A positive exponent is essential. At a working center the minimum
   exponent works by the product argument, and raising that equality
   gives all multiples at the same center. The named theorem
   `FiniteAffine.exponent_iff` quantifies existentially over centers.
   The proof of uniqueness of a rotation excludes the constant center
   germ, allowing a nonconstant germ taking that value at the base.
5. For [inverse elements](../../TDCSG/Continuation/BridgeInverse.lean)
   the inverse equation holds locally. Regularity and local inversion
   explain why a marked value can determine the full branch in this
   case. [Cyclic realization](../../TDCSG/Continuation/BridgeCyclic.lean)
   constructs a loop for each rotation. Strict output motions need a
   generating center and the initial value strictly inside its disk.
   The [observable test](../../TDCSG/Continuation/BridgeObservable.lean)
   restricts the moving inverse values to the disk of analyticity.
   [Input transport](../../TDCSG/Continuation/BridgeTransport.lean)
   preserves the marked value. Finally, [path fullness](../../TDCSG/Continuation/Bridge.lean)
   concerns germs of motions themselves with both projections inside
   the open union. It allows the realizing word to vary with time.

## Checks against the compiled modules

I compiled fresh Lean examples using the individual modules.

1. I identified polynomial transport with equality under the partial
   isomorphism on the two domains. From transport of $a$ to $b$ I
   derived transport of $a^2+a$ back to itself along the path followed
   by its reverse. On the constant loop at zero I ruled out transport
   from $z$ to the zero germ by differentiating the implied equality.
   The two marked values coincide.
2. For $q(z)=(z+1)^2$ I used the inverse taking value $0$ over $1$.
   I obtained one changing loop with a strict output motion using
   order two and radius two. Input motions exist at that base
   point, yet none of them implements this return. Separately I derived
   exactly five return germs from a working fifth power and a distinct
   return, using primality and divisibility.
3. In an arbitrary loop family I checked that the unit has orbit size
   one. Given a nonzero quadratic relation and a loop changing the
   germ, I derived integrality, least degree two and the two explicit
   linear factors. This last test assumes those two hypotheses. I did
   not construct a common loop family for the square-root example.

For the infinite case, Lean may fail to infer subtraction on
`Γ.fixed[X]` directly. This tested example supplies the polynomial ring
instance locally and derives injectivity using the absence of relations.

```lean
import TDCSG.Continuation.FiniteHolonomy
open TDCSG.Continuation
open TDCSG.Continuation.AnalyticPath Filter Topology Metric Polynomial
noncomputable section
variable {x : ℂ} (Γ : LoopFamily x)

private abbrev polyRing (R : Type) [CommRing R] : CommRing R[X] := inferInstance

example (a : Γ.common) (h : (Γ.orbit a).Infinite) :
    Function.Injective (aeval a : Γ.fixed[X] →ₐ[Γ.fixed] Γ.common) := by
  let : CommRing Γ.fixed[X] := polyRing Γ.fixed
  intro p q hp
  by_contra hn
  exact h ((Γ.finite_iff_relation a).mpr
    ⟨p - q, sub_ne_zero.mpr hn, by rw [map_sub, hp, sub_self]⟩)
```

I checked axiom dependencies for the main equivalences, composition,
polynomial relations, minimal polynomial and divisibility, inverse
homeomorphism, cyclic realization through the changing loop, observable
test, affine classification, orbit and exponent laws, input obstruction,
path classification and fivefold exit. The checks reported only
`propext`, `Classical.choice` and `Quot.sound`. This review excludes
the aggregate build, tensor results and a fresh audit of the underlying
radius classification.
