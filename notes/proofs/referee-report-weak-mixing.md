# Referee report on weak mixing for fivefold disk turns

Eric Vergo and OpenAI GPT-6.3 Astra · Apache 2.0, see [LICENSE](../../LICENSE)

The [weak mixing theorem](walls-weak-mixing.md) passes independent
review. For $r>0$ let $P_r$ be normalized area on the closed disk
union. The action has only constants in finite-dimensional invariant
subspaces of complex $L^2(P_r)$ exactly when $r\ge S=2\sqrt{4-\sqrt5}$.
`TDCSG.Five.weak_mixing_iff` gives the same equivalence for every
exponent in Lean's extended nonnegative reals, including zero and infinity.
At zero the assertion concerns a vector space of almost everywhere equivalence classes.
It uses no norm estimate.

## Pointwise propagation

[WeakMixingSpan](../../TDCSG/Walls/WeakMixingSpan.lean) works with a
finite-dimensional complex target. For each generator there is one
fixed linear map satisfying the field equation everywhere on the plane.
The maps need neither inverses nor relations on their ambient space.
For a subspace $D$, let $P_D$ consist of points in the open region
with a neighborhood whose field values lie in $D$. Choose $D$ of
least dimension with $P_D$ nonempty. This allows dimension zero.

For $x$ in the relative closure of $P_D$, strict density gives a point
of its strict orbit in $P_D$. Reverse this path. Every strict step is
locally an open rotation, and inverse turns can be taken by forward
powers inside the same ball. The image constraint at $x$ has dimension
at most $\dim D$. It overlaps $P_D$ on a nonempty open set, so the
intersection of the two subspaces has dimension at least $\dim D$.
Thus $x\in P_D$. Connectedness gives the full region, and intersecting
once more proves the claim for the original constraint. The path may
leave the region. No assumption on continuity or measurability of the
field enters this step.

For $r>1$ the two open disks overlap on a nonempty open set. Removing
a finite set leaves the intersection nonempty and each disk connected. The witnesses $r,-r$ lie strictly outside
one disk and inside the other. Small neighborhoods still contain open
patches after the deletions. On each patch the inactive turn forces
the field into its matrix's fixed subspace. Propagation proves both
generator equalities throughout the punctured union.

## From fields to functions

[WeakMixing](../../TDCSG/Walls/WeakMixing.lean) handles separate null
exceptions for the generator equations. The group is a countable
image of finite words on four letters by
[`countable_GG`](../../TDCSG/Walls/MeasureTransport.lean). Intersecting
the set of good points with all its group preimages gives an invariant
conull set, since every word preserves the measure. Its complement is
also invariant. Extending the field by zero there makes both equations
hold everywhere. The general lemma needs concentration on the open
union minus the finite exceptional set and gives one conull set on
which **every** group element preserves the field. It needs neither
finiteness of the measure nor measurability of the field.

For fivefold turns the [strict endpoint theorem](../../TDCSG/Continuation/Five.lean)
identifies exactly eight exceptional seeds within the open union.
[Strict density above the threshold](../../TDCSG/Walls/PhaseSeparationThreshold.lean)
holds for every open seed. Both the necklace and the closed union
minus the open union are null for area, hence also for $P_r$.
The [probability and ergodicity results](walls-measure-transport.md)
apply at equality. The field constancy theorem uses null
measurability and a countable family of measurable sets separating
the target points. Such a family lets the zero-or-one conclusion hold
simultaneously for enough inverse images to fix the field value.

Representatives of a finite basis give a measurable vector field.
For each generator, the coordinate expansions of the pullbacks are
almost everywhere identities, as are evaluation of the finite sums
and scalar multiplication. After proving constancy of this vector,
one further expansion suffices for any chosen member. No intersection
over an uncountable space of functions is taken. Pullback by $g^{-1}$
gives the same criterion, since inversion permutes the group.

Below $S$ a measurable invariant set of intermediate probability
exists by failure of ergodicity. The measure is finite, so its
indicator belongs to every $L^p$ and spans a nonconstant invariant
line. In the converse proof an almost everywhere constant indicator
with value zero forces the set to be null, and any nonzero value
forces it to be conull. This works for invariance modulo null sets.
At $S$ the indicator of the whole plane gives a nonzero invariant
line for every exponent, so the positive assertion has genuine
instances.

The theorem concerns the full group. It gives neither a decay rate nor
a spectral gap. The [Fibonacci waves](walls-golden-modes.md) supply
almost invariant vectors. For the stronger question of convergence
along escaping group elements, one test is to find distinct elements
with positive, summable moved probabilities.

## Public checks

`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake build TDCSG`
completed 9,984 jobs. The 20 unused-tactic warnings came from the existing
eightfold and twelvefold critical-radius files. Both new modules also
passed individual `lake env lean` checks. Their sources contain no proof
placeholders, additional axioms or `native_decide`.
The `lake test` run passed 4,654 engine checks. PILean checked all
16 animations with zero errors and no labels closer than three pixels.

All six public roots were theorems, two from `WeakMixingSpan` and four
from `WeakMixing`. They passed `#check` and `#print axioms` through
`import TDCSG`. Each appeared as a theorem in the 304,069,602-byte
export. The export contained 35,524 theorems, 9,560 definitions, 952
inductive types, 1,051 constructors and 954 recursors. Both the printed
axioms and the export gave exactly `propext`, `Classical.choice` and
`Quot.sound`. Lean 4.36.0 accepted the export in its empty default kernel.

## Reproducing the checks

Use the [wall replay procedure](referee-report-walls-orbit.md#reproducing-the-replay)
and the [declaration-kind extension](referee-report-walls-star.md#reproducing-the-replay)
with this selector. Include `#check` for each name alongside `#print axioms`.

```lean
  let selected (m : Name) := [`TDCSG.Walls.WeakMixing, `TDCSG.Walls.WeakMixingSpan].contains m
```

Save the examples below in a fresh Lean file and run
`GIT_ALLOW_PROTOCOL=file caffeinate -i env LEAN_NUM_THREADS=2 lake env lean`
with its path. These checks use all six public results. They include
inverse pullbacks in $L^2$, the null exceptional set, singular generator
maps, a two-coordinate field, a nonzero invariant line at the endpoint
and one set giving nonconstant invariant indicators for all exponents
below it.

<details>
<summary>Downstream examples</summary>

```lean
import TDCSG

open TDCSG TDCSG.Five TDCSG.Supercritical TDCSG.Continuation TDCSG.CriticalRadius
open MeasureTheory Set Filter

local notation "S" => necklaceRadius 5
local notation "P" => diskProbability

example : Countable (GG 5 5 S S) ∧ IsProbabilityMeasure (P S) ∧
    fiveNecklace.ncard = 8 ∧ P S fiveNecklace = 0 ∧
    P S (closedUnion S \ openUnion S) = 0 := by
  have ac : P S ≪ volume := ProbabilityTheory.cond_absolutelyContinuous
  exact ⟨countable_GG 5 S, isProbabilityMeasure_diskProbability (by linarith
    [two_lt_necklaceRadius_five]), fiveNecklace_ncard, ac (fiveNecklace_finite.measure_zero _),
    ac (volume_closedUnion_sdiff_openUnion S)⟩

example (F : ℂ → ℂ)
    (h : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∀ x, F (diskPerm 5 c S x) = 0)
    {x : ℂ} (hx : x ∈ openUnion S \ fiveNecklace) : F x = 0 := by
  have hd : ∀ z ∈ openUnion S \ fiveNecklace, closedUnion S ⊆ closure (strictOrbit 5 S z) := by
    intro z hz
    by_contra he
    exact hz.2 (five_exceptional_set.subset ⟨hz.1, fun eq ↦ he eq.ge⟩)
  have hc : leftCenter ∈ ({leftCenter, rightCenter} : Set ℂ) := by simp
  exact (invariant_of_strict_dense (F := F) (by decide) (by linarith
    [two_lt_necklaceRadius_five]) fiveNecklace_finite hd
    (fun c h' ↦ ⟨0, h c h'⟩) hc hx).symm.trans (h _ hc x)

example {F : ℂ → Fin 2 → ℂ} (hm : NullMeasurable F (P S))
    (h : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ),
      ∀ᵐ x ∂P S, F (diskPerm 5 c S x) = A (F x)) : ∃ v, ∀ᵐ x ∂P S, F x = v :=
  ae_eq_const_of_equivariant le_rfl hm h

example (W : Submodule ℂ (Lp ℂ 2 (P S))) [FiniteDimensional ℂ W]
    (hi : ∀ g : GG 5 5 S S, ∀ f ∈ W,
      Lp.compMeasurePreserving g⁻¹.val (diskInvariant_diskProbability S g⁻¹) f ∈ W)
    (f : Lp ℂ 2 (P S)) (hf : f ∈ W) : ∃ v, ∀ᵐ x ∂P S, f x = v :=
  weak_mixing le_rfl W (fun g ↦ by simpa using hi g⁻¹) f hf

private def Spectral (r : ℝ) (p : ENNReal) : Prop :=
  ∀ W : Submodule ℂ (Lp ℂ p (P r)), FiniteDimensional ℂ W →
    (∀ g : GG 5 5 r r, ∀ f ∈ W,
      Lp.compMeasurePreserving g.val (diskInvariant_diskProbability r g) f ∈ W) →
    ∀ f ∈ W, ∃ v, ∀ᵐ x ∂P r, f x = v

example (p : ENNReal) (r : ℝ) (hr : 0 < r) :
    Spectral r p ↔ 2 * Real.sqrt (4 - Real.sqrt 5) ≤ r :=
  (weak_mixing_iff hr p).trans (by rw [necklaceRadius_five])

example : Spectral S 0 ∧ Spectral S ⊤ ∧ ¬ Spectral 2 2 := by
  have h (p : ENNReal) : Spectral S p :=
    (weak_mixing_iff (by linarith [two_lt_necklaceRadius_five] : 0 < S) p).2 le_rfl
  exact ⟨h _, h _, fun e ↦ two_lt_necklaceRadius_five.not_ge
    ((weak_mixing_iff (by norm_num : (0 : ℝ) < 2) 2).1 e)⟩

example {r : ℝ} (hr : 0 < r) (hlt : r < S) :
    ∃ U : Set ℂ, MeasurableSet U ∧ ∀ p : ENNReal, ∃ f : Lp ℂ p (P r),
      (∀ᵐ x ∂P r, f x = U.indicator (fun _ ↦ (1 : ℂ)) x) ∧
      (∀ g : GG 5 5 r r, Lp.compMeasurePreserving g.val (diskInvariant_diskProbability r g) f = f) ∧
      ¬ ∃ v, ∀ᵐ x ∂P r, f x = v := by
  let := isProbabilityMeasure_diskProbability hr
  have hm := diskInvariant_diskProbability r
  by_contra hn
  refine hlt.not_ge ((ergodicSMul_diskProbability_iff hr).mp ((ergodicSMul_iff ..).mpr
    ⟨⟨fun g _ hU ↦ (hm g).measure_preimage hU.nullMeasurableSet⟩, ?_⟩))
  intro U hU hi
  by_contra he
  refine hn ⟨U, hU, fun p ↦ ?_⟩
  let f := indicatorConstLp p hU (measure_ne_top (P r) U) (1 : ℂ)
  refine ⟨f, indicatorConstLp_coeFn, fun g ↦ ?_, ?_⟩
  · unfold f
    rw [Lp.indicatorConstLp_compMeasurePreserving]
    exact (indicatorConstLp_inj _ _ _ _ one_ne_zero).mpr (hi g)
  rintro ⟨v, hv⟩
  have h : ∀ᵐ x ∂P r, U.indicator (fun _ ↦ (1 : ℂ)) x = v :=
    indicatorConstLp_coeFn.symm.trans hv
  apply he
  rw [eventuallyEmptyOrUniv_iff]
  by_cases h0 : v = 0
  · right
    filter_upwards [h] with x hx hxU
    rw [indicator_of_mem hxU, h0] at hx
    exact one_ne_zero hx
  · left
    filter_upwards [h] with x hx
    by_contra hxU
    rw [indicator_of_notMem hxU] at hx
    exact h0 hx.symm

example (p : ENNReal) : ∃ f : Lp ℂ p (P S),
    f ≠ 0 ∧ (∀ g : GG 5 5 S S,
      Lp.compMeasurePreserving g.val (diskInvariant_diskProbability S g) f = f) ∧
    ∃ v, ∀ᵐ x ∂P S, f x = v := by
  let := isProbabilityMeasure_diskProbability (by linarith [two_lt_necklaceRadius_five] : 0 < S)
  let f := indicatorConstLp p MeasurableSet.univ (measure_ne_top (P S) univ) (1 : ℂ)
  have h1 : ∀ᵐ x ∂P S, f x = 1 := by
    simpa using (show ∀ᵐ x ∂P S, f x = univ.indicator (fun _ ↦ (1 : ℂ)) x from
      indicatorConstLp_coeFn)
  have hi (g : GG 5 5 S S) :
      Lp.compMeasurePreserving g.val (diskInvariant_diskProbability S g) f = f := by
    unfold f
    rw [Lp.indicatorConstLp_compMeasurePreserving]
    exact (indicatorConstLp_inj _ _ _ _ one_ne_zero).mpr (by simp)
  refine ⟨f, ?_, hi, ?_⟩
  · intro he
    rw [he] at h1
    obtain ⟨x, hx, hx'⟩ := (h1.and (Lp.coeFn_zero ℂ p (P S))).exists
    exact one_ne_zero (hx.symm.trans hx')
  · let := FiniteDimensional.span_singleton ℂ f
    refine weak_mixing le_rfl (Submodule.span ℂ {f}) ?_ f
      (Submodule.mem_span_singleton_self f)
    intro g w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change Lp.compMeasurePreservingₗ ℂ g.val (diskInvariant_diskProbability S g) (a • f) ∈ _
    rw [map_smul, show Lp.compMeasurePreservingₗ ℂ g.val
      (diskInvariant_diskProbability S g) f = f from hi g]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)

example {r : ℝ} (hr : S < r) (F : ℂ → ℂ)
    (hF : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ A : ℂ →ₗ[ℂ] ℂ,
      ∀ x, F (diskPerm 5 c r x) = A (F x))
    (h : ∀ z ∈ Metric.ball leftCenter 1, F z = 0) : ∀ z ∈ Metric.ball leftCenter r, F z = 0 := by
  have hs := superRadius_five_eq_necklaceRadius.trans_lt hr
  have hd : ∀ z ∈ Metric.ball leftCenter r,
      Metric.ball leftCenter r ⊆ closure (strictOrbit 5 r z) := fun z hz y hy ↦
    strict_dense_of_superRadius_lt five_admissible hs (Or.inl hz)
      (Or.inl (Metric.ball_subset_closedBall hy))
  refine mem_of_strict_dense (by decide) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected hd hF ⊥ ⟨leftCenter, Metric.mem_ball_self
      (by linarith [two_lt_necklaceRadius_five]), ?_⟩
  exact interior_maximal (fun z hz ↦ (show F z = 0 from h z hz)) Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num))

example {r : ℝ} (hr : S < r) {μ : Measure ℂ}
    (hm : ∀ g : GG 5 5 r r, MeasurePreserving g.val μ μ)
    (hu : ∀ᵐ x ∂μ, x ∈ openUnion r)
    (F : ℂ → ℂ) (hF : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), ∃ A : ℂ →ₗ[ℂ] ℂ,
      ∀ᵐ x ∂μ, F (diskPerm 5 c r x) = A (F x)) :
    ∀ᵐ x ∂μ, ∀ g : GG 5 5 r r, F (g.val x) = F x :=
  ae_invariant_of_strict_dense (by decide) (by linarith [two_lt_necklaceRadius_five])
    finite_empty (fun _ hx ↦ strict_dense_of_superRadius_lt five_admissible
      (superRadius_five_eq_necklaceRadius.trans_lt hr) hx.1) hm (by simpa using hu) hF
```

</details>
