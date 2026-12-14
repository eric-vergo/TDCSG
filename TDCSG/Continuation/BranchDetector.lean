/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BranchDetectorChain
public import TDCSG.Continuation.BranchDetectorGram
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected

/-!
# Constant fidelity of branches related by a single loop

In finite dimension the only constant transition probability on a neighbourhood
is one. The endpoint readings then agree as rays. There is no assumption about
lifting the second germ along the same loop.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace TDCSG.Continuation.AnalyticPath.BranchDetector

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Metric Set
open scoped TensorProduct

variable [FiniteDimensional ℂ E] {x : ℂ} {γ : Path x x} {f g : ℂ → E} {c : ℝ}

private theorem span_polarize (hf : AnalyticAt ℂ f x) (T : E →ₗ[ℂ] E)
    (h : ∀ᶠ z in 𝓝 x, ⟪f z, T (f z)⟫_ℂ = 0) :
    ∃ S : Submodule ℂ E, (∀ᶠ z in 𝓝 x, f z ∈ S) ∧ ∀ u ∈ S, ∀ v ∈ S, ⟪u, T v⟫_ℂ = 0 := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and h)
  let U := ball x r
  have ht : AnalyticOnNhd ℂ (T ∘ f) U := fun z hz ↦
    ((LinearMap.toContinuousLinearMap T).analyticAt _).comp (he hz).1
  have hh (z : ℂ) (hz : z ∈ U) (w : ℂ) (hw : w ∈ U) : ⟪f z, T (f w)⟫_ℂ = 0 := by
    have hp := polarize (he hz).1 (ht z hz)
      ((isOpen_ball.eventually_mem hz).mono fun y hy ↦ (he hy).2)
    have hl : AnalyticOnNhd ℂ (fun y ↦ ⟪f z, T (f y)⟫_ℂ) U := fun y hy ↦
      ((innerSL ℂ (f z)).analyticAt _).comp (ht y hy)
    exact hl.eqOn_of_preconnected_of_eventuallyEq (g := fun _ ↦ 0)
      (fun _ _ ↦ analyticAt_const) (convex_ball _ _).isPreconnected hz hp hw
  let S := Submodule.span ℂ (f '' U)
  refine ⟨S, (isOpen_ball.eventually_mem (mem_ball_self (x := x) hr)).mono
    (fun z hz ↦ Submodule.subset_span (mem_image_of_mem _ hz)), ?_⟩
  intro u hu v hv
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨z, hz, rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨w, hw, rfl⟩ := hv; exact hh z hz w hw
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp [inner_add_right, h₁, h₂]
    | smul _ _ _ h₁ => simp [inner_smul_right, h₁]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [inner_add_left, h₁, h₂]
  | smul _ _ _ h₁ => simp [inner_smul_left, h₁]

/-- Polarization compresses the tensor swap to a scalar on the whole local span.
In particular the identity holds for all pure tensors in that span. -/
theorem swap_compression (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : ∀ᶠ z in 𝓝 x, ‖⟪f z, g z⟫_ℂ‖ ^ 2 = c * (‖f z‖ * ‖g z‖) ^ 2) :
    ∃ S : Submodule ℂ (E ⊗[ℂ] E), (∀ᶠ z in 𝓝 x, f z ⊗ₜ[ℂ] g z ∈ S) ∧
      ∀ u v a b : E, u ⊗ₜ[ℂ] v ∈ S → a ⊗ₜ[ℂ] b ∈ S →
        ⟪u, b⟫_ℂ * ⟪v, a⟫_ℂ = (c : ℂ) * ⟪u, a⟫_ℂ * ⟪v, b⟫_ℂ := by
  let t : E →L[ℂ] E →L[ℂ] E ⊗[ℂ] E := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (TensorProduct.mk ℂ E E))
  let T := (TensorProduct.comm ℂ E E).toLinearMap - (c : ℂ) • LinearMap.id
  have ht : AnalyticAt ℂ (fun z ↦ f z ⊗ₜ[ℂ] g z) x := (t.analyticAt_bilinear _).comp (hf.prod hg)
  have hid (u v a b : E) : ⟪u ⊗ₜ[ℂ] v, T (a ⊗ₜ[ℂ] b)⟫_ℂ = 0 ↔
      ⟪u, b⟫_ℂ * ⟪v, a⟫_ℂ = (c : ℂ) * ⟪u, a⟫_ℂ * ⟪v, b⟫_ℂ := by
    simp only [T, LinearMap.sub_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right, inner_smul_right,
      TensorProduct.inner_tmul, sub_eq_zero, mul_assoc]
  have hz : ∀ᶠ z in 𝓝 x, ⟪f z ⊗ₜ[ℂ] g z, T (f z ⊗ₜ[ℂ] g z)⟫_ℂ = 0 := by
    filter_upwards [h] with z he
    rw [hid, ← inner_conj_symm (g z) (f z), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      he, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    push_cast
    change (c : ℂ) * ((‖f z‖ : ℂ) * (‖g z‖ : ℂ)) ^ 2 =
      (c : ℂ) * (‖f z‖ : ℂ) ^ 2 * (‖g z‖ : ℂ) ^ 2
    ring
  obtain ⟨S, hs, hh⟩ := span_polarize ht T hz
  exact ⟨S, hs, fun u v a b hu ha ↦ (hid _ _ _ _).mp (hh _ hu _ ha)⟩

/-- One loop and a constant squared normalized overlap force the same ray locally. -/
theorem rigidity (h : Along γ f g) (hf : f x ≠ 0) (hg : g x ≠ 0)
    (he : ∀ᶠ z in 𝓝 x, ‖⟪f z, g z⟫_ℂ‖ ^ 2 = c * (‖f z‖ * ‖g z‖) ^ 2) :
    c = 1 ∧ ∀ᶠ z in 𝓝 x, ∃ a : ℂ, a ≠ 0 ∧ g z = a • f z := by
  have hp : 0 < (‖f x‖ * ‖g x‖) ^ 2 := by positivity
  have hx := he.self_of_nhds
  have hc : 0 < c := by
    have h₀ : 0 ≤ c := (nonneg_of_mul_nonneg_left (hx ▸ sq_nonneg _) hp)
    refine h₀.lt_of_ne fun hzero ↦ not_orthogonal h hg ?_
    filter_upwards [he] with z hz
    rw [← hzero, zero_mul, sq_eq_zero_iff, norm_eq_zero] at hz
    rw [← inner_conj_symm, hz, map_zero]
  have hc' : c ≤ 1 := by
    rw [← mul_le_mul_iff_left₀ hp, ← hx, one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_inner_le_norm _ _)
  obtain ⟨ha, hb⟩ := h.analytic
  have h1 : c = 1 := by
    by_contra hn
    obtain ⟨S, hs, ht⟩ := swap_compression ha hb he
    have hk (u v : E) (hu : u ≠ 0) (hm : u ⊗ₜ[ℂ] v ∈ S) (hz : ⟪u, v⟫_ℂ = 0) : v = 0 := by
      have hh := ht u v u v hm hm
      rw [hz, zero_mul] at hh
      exact inner_self_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (inner_self_ne_zero.mpr hu)))
    obtain ⟨u, hu, hr⟩ := chain h hf hg hs hk
    let : ProperSpace E := FiniteDimensional.proper ℂ E
    exact no_compact_chain hc (hc'.lt_of_ne hn) hu (isCompact_sphere (0 : E) 1)
      (fun n ↦ by simp [hu]) (fun i j ↦ ht _ _ _ _ (hr i) (hr j))
  refine ⟨h1, ?_⟩
  filter_upwards [he, ha.continuousAt.eventually_ne hf, hb.continuousAt.eventually_ne hg]
    with z hz hf' hg'
  rw [h1, one_mul, sq_eq_sq₀ (norm_nonneg _) (by positivity)] at hz
  exact (norm_inner_eq_norm_iff hf' hg').mp hz

private theorem lift_within {y : ℂ} {p : Path x y} {U : Set ℂ} {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a U) (hp : ∀ t, p t ∈ U) : Lift p a a := by
  have h₀ : x ∈ U := p.source ▸ hp 0
  have h₁ : y ∈ U := p.target ▸ hp 1
  have he (t : unitInterval) {z : ℂ} (hz : z ∈ U) (ht : p t = z) :
      Element.of (ha _ (hp t)) = Element.of (ha _ hz) := by subst z; rfl
  exact ⟨a, a, ha _ h₀, ha _ h₁, rfl, rfl,
    ⟨⟨fun t ↦ Element.of (ha _ (hp t)), (Element.continuous_sectionOf ha).comp
      (p.continuous.subtype_mk hp)⟩, he 0 h₀ p.source, he 1 h₁ p.target⟩, fun _ ↦ rfl⟩

/-- Move the base point by adjoining a short approach and its reverse. -/
theorem Along.nearby (h : Along γ f g) : ∀ᶠ y in 𝓝 x, ∃ p : Path y y, Along p f g := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨ha, hb⟩ := h.analytic
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and hb.eventually_analyticAt)
  filter_upwards [ball_mem_nhds x hr] with y hy
  obtain ⟨p, hp⟩ := JoinedIn.of_segment_subset
    ((convex_ball x r).segment_subset hy (mem_ball_self hr))
  refine ⟨(p.trans γ).trans p.symm, fun L ↦ ?_⟩
  have hl := (LinearMap.toContinuousLinearMap L).analyticAt
  have h₁ : AnalyticOnNhd ℂ (L ∘ f) (ball x r) := fun z hz ↦ (hl _).comp (he hz).1
  have h₂ : AnalyticOnNhd ℂ (L ∘ g) (ball x r) := fun z hz ↦ (hl _).comp (he hz).2
  exact ((lift_within h₁ hp).trans (h L)).trans (lift_within h₂ hp).symm

/-- Nonzero germs are enough. A zero at the marked point is allowed and the
common ray is then read on a punctured neighbourhood. -/
theorem rigidity_germ (h : Along γ f g) (hg : ¬ ∀ᶠ z in 𝓝 x, g z = 0)
    (he : ∀ᶠ z in 𝓝 x, ‖⟪f z, g z⟫_ℂ‖ ^ 2 = c * (‖f z‖ * ‖g z‖) ^ 2) :
    c = 1 ∧ ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 ∧ ∃ a : ℂ, a ≠ 0 ∧ g z = a • f z := by
  have hf : ¬ ∀ᶠ z in 𝓝 x, f z = 0 := by
    intro hf
    let b := Module.finBasis ℂ E
    have hh (i) : ∀ᶠ z in 𝓝 x, b.coord i (g z) = 0 :=
      lift_zero (h (b.coord i)) (hf.mono fun z hz ↦ by simp [hz])
    apply hg
    filter_upwards [eventually_all.mpr hh] with z hz
    apply b.ext_elem
    exact fun i ↦ (hz i).trans (by simp)
  have ha := h.analytic.1.eventually_eq_zero_or_eventually_ne_zero.resolve_left hf
  have hb := h.analytic.2.eventually_eq_zero_or_eventually_ne_zero.resolve_left hg
  have hh : ∀ᶠ z in 𝓝[≠] x, c = 1 ∧ f z ≠ 0 ∧ ∃ a : ℂ, a ≠ 0 ∧ g z = a • f z := by
    filter_upwards [ha, hb, h.nearby.filter_mono nhdsWithin_le_nhds,
      (eventually_eventually_nhds.mpr he).filter_mono nhdsWithin_le_nhds]
      with z h₁ h₂ hp hz
    obtain ⟨p, hp⟩ := hp
    obtain ⟨hc, hd⟩ := rigidity hp h₁ h₂ hz
    exact ⟨hc, h₁, hd.self_of_nhds⟩
  exact ⟨hh.exists.choose_spec.1, hh.mono fun _ hz ↦ hz.2⟩

end

end TDCSG.Continuation.AnalyticPath.BranchDetector
