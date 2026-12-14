# Independent review of residue continuation and jet separation

Eric Vergo and OpenAI GPT-6.2 Sol · Apache 2.0, see [LICENSE](../../LICENSE)

The residue and jet criteria recover the graph of analytic continuation
along any continuous complex path. The public import is `TDCSG`. I checked
the chart axioms, the cover and endpoint quantifiers, the return-orbit
claims and the distinction between finite chart covers and finite tests.
[Residue guide](holonomy-residue.md) · [Holonomy article](../holonomy.md)

## Algebra and analytic readings

`ResidueChart` supplies a positive-radius disk, an abstract commutative
unital complex algebra, a coordinate and three algebraic conditions.
At each interior $c$, $Z-c$ is a nonunit and every element has a scalar
remainder modulo $Z-c$. If two remainders differ, $Z-c$ divides a nonzero
scalar and would be a unit. The resulting character sends $Z$ to $c$ and
fixes all scalars. The scale condition ranges over every element and
every exceptional scalar, where exceptional means that subtracting the
scalar leaves a nonunit. Each interior reading is exceptional for its
element, so the condition bounds the readings uniformly over the disk.

In the difference quotient for $a$, the quotient element for division
by $Z-c$ supplies a second reading. It is continuous by the same argument
using a bounded quotient of its own. This proves the complex derivative
at every interior point. The argument allows zero divisors in the chart
and makes the derivative independent of the quotient chosen. In the
closed-disk realization, evaluation of a unit cannot vanish. In the
opposite direction, inversion of a nowhere-zero restriction extends
analytically near every point of the disk. The exceptional scalars of
each element are exactly its values on the closed disk, including the
boundary. The norm bound follows from compactness. The abstract chart
conditions demand only interior nonunits of the coordinate.
[Chart definitions and proof](../../TDCSG/Continuation/ResidueChart.lean)

The guide's bounded singleton indicator shows why bounding the chosen
element alone fails. In the full function algebra on the disk division
is pointwise, with an arbitrary value of the quotient at the division
point. Every value of every function is exceptional there. For example,
the function $1/(z-c)$ with an assigned value at $c$ has unbounded
exceptional scalars. I checked this as a direct argument.
[Boundedness example](holonomy-residue.md#a-local-algebra-test)

## Time covers and whole germs

`ResidueTransport` requires a finite relatively open time cover of the
closed parameter interval. Each patch contains the path image of its time
set in its open disk. A pair has to agree on the full disk intersection
when its time sets intersect. In the forward proof a shared time gives
equality of germs at that path point, which extends over the convex
intersection. In the reverse proof a chosen active patch represents the
lift throughout a time neighborhood, giving its continuity. Each patch
active at an endpoint has to give the entire prescribed germ. This
condition applies to arbitrary ambient germs, and the criterion implies
that any accepted endpoints admit analytic representatives. The domain
equivalence and continuation equivalence then give the graph of the
algebra isomorphism, with its reverse-path domain.
[Scalar transport](../../TDCSG/Continuation/Residue.lean)

`JetTransport` compares one point on the disk intersection for each
simultaneous pair and uses the same point at all depths. It allows the
finite coefficient list to depend on the depth. Coefficient uniqueness
makes those lists consistent. The proof that divisibility by $(Z-c)^n$
is equivalent to order at least $n$ handles depth zero and infinite
order. The reverse implication repeatedly divides an element with zero
scalar residue, then computes the order of the quotient reading without
cancelling a chart element. Equality of the readings as analytic
germs follows from all the Taylor coefficients. At the endpoints the
equivalence requires analytic representatives. A fresh downstream test
uses complex conjugation at zero. Its iterated complex derivatives,
defined by Lean's total derivative operator, give the zero jet at every
depth. The jet predicate accepts it on the constant path, and the
scalar predicate rejects its germ. This verifies the need for the
analytic endpoint hypotheses in `lift_iff_jetTransport`.
[Jet criterion](../../TDCSG/Continuation/ResidueJets.lean)

Distinct visits to the same point need not agree. The square-root loop
is based at one, avoids zero, starts with value one and returns with
value minus one. The loop admits the negative branch under both criteria
and rejects the original branch under both. Comparing every spatial
overlap would wrongly force equality of the endpoint germs. The reciprocal
obstruction covers every visit to zero from a nonzero start, including
arrival at the terminal time. Multiplication by the coordinate would give
a lift of one along the prefix to that visit, with terminal value zero.
[Branch change and pole](../../TDCSG/Continuation/ResidueExamples.lean)

## Finite measurements

At any interior point, zero and the depth-$n$ power of the coordinate
difference share the zero jet of depth $n$. Their germs differ by the
nonzero centered monomial of degree $n$. The result also holds at depth
zero, where the second germ is one. If a germ in the common domain of a
loop family is integral over the fixed algebra, its finite return orbit
admits a separating depth. Each distinct pair supplies one differing
coefficient and a common depth exceeds the finitely many selected indices.
The depth is independent of the representing charts and can depend on
the germ. Orbit membership itself is characterized by scalar transport
along a loop of the family. [Finite separation](../../TDCSG/Continuation/ResidueHolonomy.lean)

The discriminant calculation in the guide is a written argument. For the
polynomial with one factor per distinct return, its discriminant has
order twice the sum of all pairwise difference orders. Each summand is
nonnegative because these are holomorphic germs. A depth one greater
than half that order separates every pair. The returns
$\pm(z-1)^n\sqrt z$ on the generated loop family have difference of
order $n$ at one. Both branches lift on a generator and its reverse,
which gives the asserted two-element orbit on concatenations. Their
discriminant has order $2n$. This checks the bound and sharpness as
written and leaves a repeated-factor input relation as a separate problem.
[Discriminant argument](holonomy-residue.md#a-sharp-discriminant-bound-written-argument)

The common kernel of the interior characters survives arbitrary jet
depth. In the guide's product with a scalar factor at a boundary point
$v$, every $v-c$ in that factor is invertible for $c$ interior. The
exceptional scalars of the product are the union of the exceptional
scalars of its factors, so the scale axiom still holds. This is an
ambiguity even when one knows the exact coordinate spectrum. It also
limits the proposed use of a derivation $D$ with $DZ=1$. A derivation
kills an idempotent $e$, since $(1-2e)De=0$ and $(1-2e)^2=1$. For the
idempotent of the boundary scalar factor, $eZ=ve$ forces $eDZ=0$, so this
chart cannot carry such a derivation. An overlap test using a differential
equation needs a chart model with differentiation available. The next
test is to construct it on closed-disk extensions and recover overlap
agreement for $y'=y$ from a single scalar residue. This would give a
finite readout to compare with affine Taylor records.
[Invisible ideal](holonomy-residue.md#how-many-coefficients) · [Taylor records](tensor-taylor.md)

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
completed 9,810 jobs with 20 existing unused-tactic warnings in the
order-eight and order-twelve critical-radius modules.
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake test`
passed 4,654 engine checks. PILean checked 16 animations with zero engine
errors and zero label gaps below three pixels.

Twelve fresh `import TDCSG` examples checked the exponential along the
segment from zero to one through both criteria, including a direct
one-chart scalar witness. They also checked its nonzero Taylor coefficient
at every order, constants on arbitrary paths, a depth-$n+1$ constant jet,
the nonunit at the boundary of a chart with a unit outside its closed
disk, depth zero and depth 37, a reciprocal ending at zero, both branches
of the square root, distinct endpoint germs with the same marked value,
and the nonanalytic conjugation example.

```lean
import TDCSG

open Filter Topology TDCSG.Continuation.AnalyticPath
open ComplexConjugate

example : JetTransport (Path.segment (0 : ℂ) 1) Complex.exp Complex.exp :=
  (lift_iff_jetTransport analyticAt_cexp analyticAt_cexp).mp
    (entire _ fun _ ↦ analyticAt_cexp)

example (n : ℕ) : ResidueChart.taylor Complex.exp 0 n ≠ 0 := by
  rw [ResidueChart.taylor, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.exp_zero]
  exact div_ne_zero one_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)

private theorem conj_not_differentiableAt (z : ℂ) :
    ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) z := by
  intro h
  have he := (h.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have hi := congrArg (fun f : ℂ →L[ℝ] ℂ ↦ f Complex.I) he
  have h1 := congrArg (fun f : ℂ →L[ℝ] ℂ ↦ f 1) he
  change fderiv ℂ (conj : ℂ → ℂ) z Complex.I = conj Complex.I at hi
  change fderiv ℂ (conj : ℂ → ℂ) z 1 = conj (1 : ℂ) at h1
  have hm := (fderiv ℂ (conj : ℂ → ℂ) z).map_smul Complex.I (1 : ℂ)
  simp [smul_eq_mul, h1, hi] at hm
  have hcontra := congrArg Complex.im hm
  norm_num at hcontra

example : JetTransport (Path.refl (0 : ℂ)) (conj : ℂ → ℂ) (fun _ ↦ 0) ∧
    ¬ ResidueTransport (Path.refl (0 : ℂ)) (conj : ℂ → ℂ) (fun _ : ℂ ↦ (0 : ℂ)) := by
  have hd : deriv (conj : ℂ → ℂ) = 0 :=
    funext fun z ↦ deriv_zero_of_not_differentiableAt (conj_not_differentiableAt z)
  have ht : ResidueChart.taylor (conj : ℂ → ℂ) 0 =
      ResidueChart.taylor (fun _ ↦ 0) 0 := by
    funext n
    cases n <;> simp [ResidueChart.taylor, iteratedDeriv_succ', hd]
  have hp := (lift_iff_jetTransport (γ := Path.refl (0 : ℂ))
    (f := fun _ ↦ 0) (g := fun _ ↦ 0) analyticAt_const analyticAt_const).mp
      (entire _ fun _ ↦ analyticAt_const)
  obtain ⟨S, hc, hm, h₀, h₁⟩ := hp
  refine ⟨⟨S, hc, hm, (by simpa only [ht] using h₀), h₁⟩, ?_⟩
  intro h
  obtain ⟨f, _, hf, _, he, _, _⟩ := h.lift
  exact conj_not_differentiableAt 0 (hf.differentiableAt.congr_of_eventuallyEq
    (Germ.coe_eq.mp he).symm)
```

I enumerated 80 public declarations, including all 28 explicitly stated
theorems and the generated declarations. Every root's type was accepted
through `#check`, and `#print axioms` reported only `propext`,
`Classical.choice` and `Quot.sound`. The source contains no proof
placeholders, `native_decide` or extra axiom declarations. Every root was
present under its declaration kind in the 332,723,162-byte export, which
contains 37,911 theorems, 9,905 definitions, 954 inductive types, 1,045
constructors and 956 recursors. Lean 4.36.0 accepted that export in the
empty default kernel with `leanchecker --from-export`.

| Defining module | Theorems | Definitions | Inductive types | Constructors | Recursors |
| --- | ---: | ---: | ---: | ---: | ---: |
| `TDCSG.Continuation.Residue` | 9 | 13 | 1 | 1 | 1 |
| `TDCSG.Continuation.ResidueChart` | 17 | 15 | 1 | 1 | 1 |
| `TDCSG.Continuation.ResidueExamples` | 2 | 0 | 0 | 0 | 0 |
| `TDCSG.Continuation.ResidueHolonomy` | 3 | 0 | 0 | 0 | 0 |
| `TDCSG.Continuation.ResidueJets` | 11 | 4 | 0 | 0 | 0 |

The author reported that a combined `leanchecker` run on the five
modules terminated with a segmentation fault, exit status 139, without
a rejected declaration. The author's `leanchecker --from-export` run
accepted the 28 explicit public theorem roots. The independent export
above includes the generated declarations. Its successful replay uses
a different input mode. The combined-module crash was not diagnosed.

## Reproducing the replay

Use the [Taylor separation replay procedure](referee-report-taylor-separation.md#reproducing-the-replay)
with the following selector. Add a `#check` command for each enumerated
name to verify the types exposed by `import TDCSG`. Match each name in the
export by its declaration kind and allow only the three axioms listed
above. Run the example block above with
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`
and your scratch file's path.

```lean
  let selected (m : Name) := [
    `TDCSG.Continuation.Residue, `TDCSG.Continuation.ResidueChart,
    `TDCSG.Continuation.ResidueExamples, `TDCSG.Continuation.ResidueHolonomy,
    `TDCSG.Continuation.ResidueJets].contains m
```
