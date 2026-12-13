/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BridgeTransport
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# The surface of inverse germs

For an entire function, evaluation identifies its inverse elements homeomorphically
with the regular points of its source. Analytic continuation starting at one such
element stays in this surface.
-/

@[expose] public section

open Filter Set Topology

namespace TDCSG.Continuation.Element

noncomputable section

variable {q f : ℂ → ℂ} {x : ℂ} (hq : ∀ w, AnalyticAt ℂ q w)

/-- The inverse law holds on a neighborhood, including all Taylor coefficients. -/
def Inverts (hq : ∀ w, AnalyticAt ℂ q w) (e : Element) : Prop :=
  post hq e = of (analyticAt_id (𝕜 := ℂ) (z := e.base))

theorem inverts_of_iff {hf : AnalyticAt ℂ f x} :
    Inverts hq (of hf) ↔ q ∘ f =ᶠ[𝓝 x] id :=
  of_eq_iff (hf := (hq _).comp hf) (hg := analyticAt_id)

variable {hq} {e : Element}

theorem Inverts.apply (h : Inverts hq e) : q e.value = e.base :=
  (value_post hq e).symm.trans (congrArg value h)

theorem Inverts.regular (h : Inverts hq e) : deriv q e.value ≠ 0 := by
  rcases e with ⟨z, p⟩
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  have he := ((inverts_of_iff hq (hf := hf)).mp h).deriv_eq
  rw [deriv_comp z (hq _).differentiableAt hf.differentiableAt, deriv_id] at he
  intro hz
  change deriv q (f z) = 0 at hz
  simp [hz] at he

theorem Inverts.along (s : C(unitInterval, Element)) (h : Inverts hq (s 0)) (t : unitInterval) :
    Inverts hq (s t) :=
  entire_unique (g := id) (fun _ ↦ analyticAt_id)
    ⟨post hq ∘ s, (continuous_post hq).comp s.continuous⟩ h t

variable (hq)

/-- The inverse germ taking the value `x` at `q x`. -/
def branch (hx : deriv q x ≠ 0) : Element := of ((hq x).analyticAt_localInverse hx)

theorem value_branch (hx : deriv q x ≠ 0) : (branch hq hx).value = x :=
  ((hq x).hasStrictDerivAt.eventually_left_inverse hx).self_of_nhds

theorem inverts_branch (hx : deriv q x ≠ 0) : Inverts hq (branch hq hx) :=
  (inverts_of_iff hq).mpr ((hq x).hasStrictDerivAt.eventually_right_inverse hx)

variable {hq}

theorem Inverts.eq_branch (h : Inverts hq e) (hx : deriv q x ≠ 0) (he : e.value = x) :
    e = branch hq hx := by
  rcases e with ⟨z, p⟩
  obtain ⟨f, hf, rfl⟩ := p.exists_rep
  change f z = x at he
  have hb : q x = z := he ▸ h.apply
  subst z
  have ht : Tendsto f (𝓝 (q x)) (𝓝 x) := by simpa only [he] using hf.continuousAt.tendsto
  apply (of_eq_iff (hf := hf) (hg := (hq x).analyticAt_localInverse hx)).mpr
  filter_upwards [ht.eventually ((hq x).hasStrictDerivAt.eventually_left_inverse hx),
    (inverts_of_iff hq (hf := hf)).mp h] with w hw hw'
  exact hw.symm.trans (congrArg ((hq x).hasStrictDerivAt.localInverse _ _ _ hx) hw')

variable (hq)

theorem continuous_branch :
    Continuous (fun x : {z // deriv q z ≠ 0} ↦ branch hq x.property) := by
  rw [continuous_def]
  intro U hu
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, hx⟩ h
  let f := (hq x).hasStrictDerivAt.localInverse _ _ _ hx
  have hf : AnalyticAt ℂ f (q x) := (hq x).analyticAt_localInverse hx
  have hr : q ∘ f =ᶠ[𝓝 (q x)] id := (hq x).hasStrictDerivAt.eventually_right_inverse hx
  have hl : ∀ᶠ z in 𝓝 x, f (q z) = z := (hq x).hasStrictDerivAt.eventually_left_inverse hx
  have hs : Tendsto Subtype.val (𝓝 (⟨x, hx⟩ : {z // deriv q z ≠ 0})) (𝓝 x) :=
    continuous_subtype_val.continuousAt
  have ht := (hq x).continuousAt.tendsto.comp hs
  filter_upwards [ht.eventually (hu f _ hf h), ht.eventually hf.eventually_analyticAt,
    ht.eventually hr.eventuallyEq_nhds, hs.eventually hl] with z hz ha hi hv
  have he : Inverts hq (of ha) := (inverts_of_iff hq).mpr hi
  change branch hq z.property ∈ U
  rw [← he.eq_branch z.property hv]
  exact hz ha

/-- Evaluation and local inversion in the topology of function elements. -/
def inverseHomeomorph :
    {e // Inverts hq e} ≃ₜ {z // deriv q z ≠ 0} where
  toFun e := ⟨e.val.value, e.property.regular⟩
  invFun z := ⟨branch hq z.property, inverts_branch hq z.property⟩
  left_inv e := Subtype.ext (e.property.eq_branch e.property.regular rfl).symm
  right_inv z := Subtype.ext (value_branch hq z.property)
  continuous_toFun := (continuous_value.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_branch hq).subtype_mk _

end

end TDCSG.Continuation.Element
