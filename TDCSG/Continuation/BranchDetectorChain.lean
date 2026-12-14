/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BranchDetectorPolarization
public import TDCSG.Continuation.BranchDetectorAdjugate
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Algebraic successors from one continuation

The homogeneous equations of either endpoint are preserved. At each nonzero solution,
a left inverse and an adjugate produce another nonzero solution satisfying the same
bilinear incidence as the given pair. The resulting chain need not consist of lifts.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace TDCSG.Continuation.AnalyticPath.BranchDetector

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped TensorProduct

variable {x : ℂ} {γ : Path x x} {f g : ℂ → E}

theorem Along.expression (h : Along γ f g) {p : E → ℂ} (hp : Expression p) :
    Lift γ (p ∘ f) (p ∘ g) := by
  induction hp with
  | const a => exact entire γ (f := fun _ ↦ a) (fun _ ↦ analyticAt_const)
  | linear L => exact h L
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | mul _ _ h₁ h₂ => exact h₁.mul h₂

/-- A point satisfying the homogeneous polynomial equations of a germ. -/
def Satisfies (x : ℂ) (f : ℂ → E) (v : E) : Prop :=
  ∀ (p : E → ℂ) (n : ℕ), Expression p → (∀ (a : ℂ) u, p (a • u) = a ^ n * p u) →
    (∀ᶠ z in 𝓝 x, p (f z) = 0) → p v = 0

theorem Satisfies.smul {v : E} (hv : Satisfies x f v) (a : ℂ) : Satisfies x f (a • v) := by
  intro p n hp hd he
  rw [hd, hv p n hp hd he, mul_zero]

variable {S : Submodule ℂ (E ⊗[ℂ] E)} {v : E}

private theorem system (hv : v ≠ 0)
    (hk : ∀ y : E, v ⊗ₜ[ℂ] y ∈ S → ⟪v, y⟫_ℂ = 0 → y = 0) :
    ∃ (B : E →ₗ[ℂ] E →ₗ[ℂ] E) (q : E), B v = LinearMap.id ∧
      ∀ u y : E, u ⊗ₜ[ℂ] y ∈ S → ∃ r : ℂ, B u y = r • q := by
  obtain ⟨ℓ, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let T := (TensorProduct.lift (ℓ.smulRight (innerₛₗ ℂ v))).prod S.mkQ
  let A := T.comp (TensorProduct.mk ℂ E E v)
  have ha : A.ker = ⊥ := by
    refine eq_bot_iff.mpr fun y hy ↦ ?_
    have he : (ℓ v * ⟪v, y⟫_ℂ, S.mkQ (v ⊗ₜ[ℂ] y)) = (0, 0) := hy
    exact hk y ((Submodule.Quotient.mk_eq_zero S).mp (congrArg Prod.snd he))
      (by simpa [hl] using congrArg Prod.fst he)
  obtain ⟨R, hr⟩ := A.exists_leftInverse_of_injective ha
  refine ⟨(TensorProduct.mk ℂ E E).compr₂ (R.comp T), R (1, 0), hr, ?_⟩
  intro u y hy
  refine ⟨ℓ u * ⟪v, y⟫_ℂ, ?_⟩
  change R (ℓ u * ⟪v, y⟫_ℂ, S.mkQ (u ⊗ₜ[ℂ] y)) = _
  rw [← map_smul, show S.mkQ (u ⊗ₜ[ℂ] y) = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hy]
  simp

variable [FiniteDimensional ℂ E]

private theorem tensor_expression {P : E → E}
    (hp : ∀ L : E →ₗ[ℂ] ℂ, Expression (fun u ↦ L (P u)))
    (L : E ⊗[ℂ] E →ₗ[ℂ] ℂ) : Expression (fun u ↦ L (u ⊗ₜ[ℂ] P u)) := by
  let b := Module.finBasis ℂ E
  have he (u : E) : L (u ⊗ₜ[ℂ] P u) = ∑ i, b.coord i (P u) * L (u ⊗ₜ[ℂ] b i) := by
    conv_lhs => rw [← b.sum_repr (P u)]
    simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
      smul_eq_mul, Module.Basis.coord_apply]
  simp only [he]
  exact Expression.sum _ fun i ↦ (hp _).mul
    (.linear (L.comp ((TensorProduct.mk ℂ E E).flip (b i))))

/-- A successor exists at every nonzero point satisfying the homogeneous
equations of the initial germ, even if the second germ cannot be lifted again. -/
theorem successor (h : Along γ f g) (hg : g x ≠ 0)
    (hs : ∀ᶠ z in 𝓝 x, f z ⊗ₜ[ℂ] g z ∈ S) (hv : v ≠ 0) (hv' : Satisfies x f v)
    (hk : ∀ y : E, v ⊗ₜ[ℂ] y ∈ S → ⟪v, y⟫_ℂ = 0 → y = 0) :
    ∃ w : E, w ≠ 0 ∧ Satisfies x f w ∧ v ⊗ₜ[ℂ] w ∈ S := by
  obtain ⟨B, q, hb, hq⟩ := system hv hk
  obtain ⟨D, P, hd, hp, hd', hp', hdv, hpv, hpq, he⟩ := adjugate_formula B hb q
  have hy := h.analytic.2.continuousAt.eventually_ne hg
  have hr : ∀ᶠ z in 𝓝 x, D (f z) ≠ 0 → q ≠ 0 ∧ ∃ r : ℂ, P (f z) = r • g z := by
    filter_upwards [hs, hy] with z hz hz' hn
    obtain ⟨a, ha⟩ := hq _ _ hz
    have heq := he _ _ _ ha
    have hn' := smul_ne_zero hn hz'
    have ha' : a ≠ 0 := by
      rintro rfl
      exact hn' (by rw [heq, zero_smul])
    have hq' : q ≠ 0 := by
      intro hzero
      exact hn' (by rw [heq, hpq hzero, smul_zero])
    refine ⟨hq', a⁻¹ * D (f z), ?_⟩
    rw [mul_smul, heq, inv_smul_smul₀ ha']
  have aux (p : E → ℂ) (n : ℕ) (he : Expression p)
      (hh : ∀ (a : ℂ) u, p (a • u) = a ^ n * p u)
      (hz : ∀ᶠ z in 𝓝 x, D (f z) ≠ 0 → p (f z) = 0) : p v = 0 := by
    have hh' := hv' (fun u ↦ D u * p u) (Module.finrank ℂ E + n) (hd.mul he)
      (fun a u ↦ by rw [hd', hh, pow_add]; ring) (by
        filter_upwards [hz] with z hz'
        exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr hz'))
    rwa [hdv, one_mul] at hh'
  refine ⟨P v, ?_, ?_, ?_⟩
  · intro hz
    rw [hpv] at hz
    apply one_ne_zero (α := ℂ)
    rw [← hdv]
    apply hv' D _ hd hd'
    filter_upwards [hr] with z hz'
    by_contra hn
    exact (hz' hn).1 hz
  · intro p n hpoly hhom hz
    have hz' := lift_zero (h.expression hpoly) hz
    apply aux (fun u ↦ p (P u)) ((Module.finrank ℂ E - 1) * n) (hpoly.comp hp)
      (fun a u ↦ by rw [hp', hhom, pow_mul])
    filter_upwards [hr, hz'] with z heq hz'' hn
    obtain ⟨_, r, hrg⟩ := heq hn
    rw [hrg, hhom, show p (g z) = 0 from hz'', mul_zero]
  · apply (Submodule.Quotient.mk_eq_zero S).mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro L
    refine aux (fun u ↦ L (S.mkQ (u ⊗ₜ[ℂ] P u))) ((Module.finrank ℂ E - 1) + 1)
      (tensor_expression hp (L.comp S.mkQ)) ?_ ?_
    · intro a u
      rw [hp', TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← mul_smul,
        map_smul, map_smul, smul_eq_mul, pow_succ]
    · filter_upwards [hr, hs] with z heq hsz hn
      obtain ⟨_, r, hrg⟩ := heq hn
      rw [hrg, TensorProduct.tmul_smul, map_smul,
        show S.mkQ (f z ⊗ₜ[ℂ] g z) = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hsz,
        smul_zero, map_zero]

/-- An infinite unit-vector chain from the incidence on just one loop. -/
theorem chain (h : Along γ f g) (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hs : ∀ᶠ z in 𝓝 x, f z ⊗ₜ[ℂ] g z ∈ S)
    (hk : ∀ u y : E, u ≠ 0 → u ⊗ₜ[ℂ] y ∈ S → ⟪u, y⟫_ℂ = 0 → y = 0) :
    ∃ u : ℕ → E, (∀ n, ‖u n‖ = 1) ∧ ∀ n, u n ⊗ₜ[ℂ] u (n + 1) ∈ S := by
  let X := {v : E // v ≠ 0 ∧ Satisfies x f v}
  let a : X := ⟨f x, hf, fun _ _ _ _ hz ↦ hz.self_of_nhds⟩
  have step (v : X) : ∃ w : X, v.val ⊗ₜ[ℂ] w.val ∈ S := by
    obtain ⟨w, hw, hw', hs'⟩ := successor h hg hs v.property.1 v.property.2
      (fun y ↦ hk _ y v.property.1)
    exact ⟨⟨w, hw, hw'⟩, hs'⟩
  choose T hT using step
  let u (n : ℕ) := (T^[n] a).val
  refine ⟨fun n ↦ ((‖u n‖ : ℂ)⁻¹) • u n, ?_, ?_⟩
  · intro n
    have hu : u n ≠ 0 := (T^[n] a).property.1
    simp [norm_smul, hu]
  · intro n
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    refine S.smul_mem _ (S.smul_mem _ ?_)
    unfold u
    rw [Function.iterate_succ_apply']
    exact hT _

end

end TDCSG.Continuation.AnalyticPath.BranchDetector
