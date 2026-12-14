/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SimplexDetectorLower
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Positive simplex effects

The scaled effect is a sum of positive terms on the selected plane, the remaining
simplex directions and the unused ambient directions. Summing over labels uses
the centering equation and the simplex frame operator.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open InnerProductSpace

namespace TDCSG.Physics.Holography.SimplexDetector

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {k a b t y D : ℝ} {v : H} {w : ι → H}

/-- The positive operator taking `z` to `⟪x, z⟫ • x`. -/
def ray (x : H) : H →ₗ[ℂ] H := (rankOne ℂ x x).toLinearMap

private theorem ray_apply (x z : H) : ray x z = ⟪x, z⟫_ℂ • x := rfl

private theorem ray_proj {x : H} (hx : ⟪x, x⟫_ℂ = 1) : (ray x).IsSymmetricProjection := by
  refine ⟨?_, isSymmetric_rankOne_self x⟩
  change ray x * ray x = ray x
  ext z
  change ray x (ray x z) = _
  rw [ray_apply x z, map_smul, ray_apply, hx, one_smul]

/-- Normalized frame operator of the simplex. -/
def plane (k : ℝ) (w : ι → H) : H →ₗ[ℂ] H :=
  ((k / (k + 1) : ℝ) : ℂ) • ∑ i, ray (w i)

/-- An unnormalized effect. Divide by the label count `k + 1`.
On unused ambient dimensions every normalized effect is the same scalar. -/
def scaledEffect (k t y : ℝ) (v : H) (w : ι → H) (i : ι) : H →ₗ[ℂ] H :=
  ray (v + (t : ℂ) • w i) + ((y - t ^ 2 : ℝ) : ℂ) • ray (w i) +
    (((k - y) / (k - 1) : ℝ) : ℂ) • (plane k w - ray (w i)) +
    (1 - plane k w - ray v)

namespace Frame

variable (h : Frame k v w)
include h

private theorem k_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.pos.ne'

private theorem m_ne : (k : ℂ) + 1 ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by linarith [h.pos])

private theorem l_ne : (k : ℂ) - 1 ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr (by linarith [h.large])

private theorem plane_apply (i : ι) : plane k w (w i) = w i := by
  have hg (j : ι) : ray (w j) (w i) =
      (if j = i then (1 + 1 / (k : ℂ)) • w i else 0) - (1 / (k : ℂ)) • w j := by
    rw [ray_apply, h.gram]
    split
    next he => rw [he, add_smul, one_smul, add_sub_cancel_right]
    next => rw [neg_smul, zero_sub]
  simp only [plane, LinearMap.smul_apply, LinearMap.sum_apply, hg, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.smul_sum, h.center, smul_zero,
    sub_zero, smul_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
  rw [show (k : ℂ) / (k + 1) * (1 + 1 / k) = 1 by
    have := h.k_ne
    have := h.m_ne
    field_simp, one_smul]

private theorem plane_perp : plane k w v = 0 := by
  simp only [plane, LinearMap.smul_apply, LinearMap.sum_apply, ray_apply, h.perp', zero_smul,
    Finset.sum_const_zero, smul_zero]

private theorem plane_proj : (plane k w).IsSymmetricProjection := by
  constructor
  · change plane k w * plane k w = plane k w
    ext z
    change plane k w (plane k w z) = plane k w z
    have he : plane k w z = ((k / (k + 1) : ℝ) : ℂ) • ∑ i, ⟪w i, z⟫_ℂ • w i := by
      simp only [plane, LinearMap.smul_apply, LinearMap.sum_apply, ray_apply]
    rw [he]
    simp only [map_smul, map_sum, h.plane_apply]
  · exact LinearMap.IsSymmetric.smul (by simp)
      (LinearMap.isSymmetric_sum _ fun i _ ↦ isSymmetric_rankOne_self (w i))

private theorem rest_proj : (1 - plane k w - ray v).IsSymmetricProjection := by
  have hid : (1 : H →ₗ[ℂ] H).IsSymmetricProjection := ⟨mul_one _, .one⟩
  have hperp := h.plane_proj.sub_of_range_le_range hid (by
    intro x _
    exact ⟨x, rfl⟩)
  apply (ray_proj h.unit).sub_of_range_le_range hperp
  rintro _ ⟨x, rfl⟩
  refine ⟨ray v x, ?_⟩
  rw [LinearMap.sub_apply, one_apply_eq_self, ray_apply, map_smul, h.plane_perp, smul_zero,
    sub_zero]

private theorem residue_proj (i : ι) : (plane k w - ray (w i)).IsSymmetricProjection := by
  apply (ray_proj (h.diag i)).sub_of_range_le_range h.plane_proj
  rintro _ ⟨x, rfl⟩
  refine ⟨ray (w i) x, ?_⟩
  rw [ray_apply, map_smul, h.plane_apply]

theorem positive (ht : t ^ 2 ≤ y) (hy : y ≤ k) (i : ι) :
    (scaledEffect k t y v w i).IsPositive := by
  have hr : (ray (v + (t : ℂ) • w i)).IsPositive := isPositive_rankOne_self _
  refine ((hr.add ((ray_proj (h.diag i)).isPositive.smul_of_nonneg ?_)).add
    ((h.residue_proj i).isPositive.smul_of_nonneg ?_)).add h.rest_proj.isPositive
  · exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr ht)
  · exact (RCLike.ofReal_nonneg (K := ℂ)).mpr
      (div_nonneg (sub_nonneg.mpr hy) (by linarith [h.large]))

private theorem sum_ray (t : ℝ) (x : H) :
    ∑ i, ray (v + (t : ℂ) • w i) x = (Fintype.card ι : ℂ) • ray v x +
      (t : ℂ) ^ 2 • ∑ i, ray (w i) x := by
  have he (i : ι) : ray (v + (t : ℂ) • w i) x = ray v x +
      ((t : ℂ) * ⟪v, x⟫_ℂ) • w i + ((t : ℂ) * ⟪w i, x⟫_ℂ) • v +
      (t : ℂ) ^ 2 • ray (w i) x := by
    simp only [ray_apply, inner_add_left, inner_smul_left, Complex.conj_ofReal]
    module
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul, ← Finset.smul_sum, ← Finset.sum_smul, ← Finset.mul_sum,
    ← sum_inner, h.center, inner_zero_left, mul_zero, zero_smul, smul_zero, add_zero]

/-- Summing the scaled effects gives the label count times the ambient identity. -/
theorem sum_scaledEffect (t y : ℝ) :
    ∑ i, scaledEffect k t y v w i = ((k : ℂ) + 1) • (1 : H →ₗ[ℂ] H) := by
  have hc : (Fintype.card ι : ℂ) = (k : ℂ) + 1 := by exact_mod_cast h.count
  ext x
  simp only [LinearMap.sum_apply, scaledEffect, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, h.sum_ray,
    ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    hc, one_apply_eq_self]
  simp only [plane, LinearMap.smul_apply, LinearMap.sum_apply]
  push_cast
  have hk := h.m_ne
  have hl := h.l_ne
  match_scalars <;> field_simp <;> ring

private theorem action (i j : ι) (g : ℝ) (hg : ⟪w i, w j⟫_ℂ = g) :
    scaledEffect k t y v w i (state a b v w j) =
      state (a + t * b * g) (t * a + y * b * g) v w i +
        (((k - y) / (k - 1) * b : ℝ) : ℂ) • (w j - (g : ℂ) • w i) := by
  simp only [scaledEffect, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    one_apply_eq_self, state, ray_apply, inner_add_left, inner_smul_left,
    Complex.conj_ofReal, h.perp, h.perp', h.unit, hg, map_add, map_smul,
    h.plane_perp, h.plane_apply]
  push_cast
  module

theorem correct (i : ι) :
    ‖scaledEffect k t y v w i (state a b v w i) -
      ((k : ℂ) + 1) • state a b v w i‖ ^ 2 =
      axis k a b t ^ 2 + planar k a b t y ^ 2 := by
  rw [h.action i i 1 (by rw [h.diag, Complex.ofReal_one])]
  rw [show state (a + t * b * 1) (t * a + y * b * 1) v w i +
        (((k - y) / (k - 1) * b : ℝ) : ℂ) • (w i - ((1 : ℝ) : ℂ) • w i) -
        ((k : ℂ) + 1) • state a b v w i =
        -state (axis k a b t) (planar k a b t y) v w i by
      unfold axis planar state
      push_cast
      module, norm_neg, h.norm_state]

private theorem pythagoras (i j : ι) (g x z c : ℝ) (hg : ⟪w i, w j⟫_ℂ = g) :
    ‖state x z v w i + (c : ℂ) • (w j - (g : ℂ) • w i)‖ ^ 2 =
      x ^ 2 + z ^ 2 + c ^ 2 * (1 - g ^ 2) := by
  have hg' : ⟪w j, w i⟫_ℂ = g := by rw [← inner_conj_symm, hg, Complex.conj_ofReal]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [state, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, Complex.conj_ofReal, hg, hg', h.unit, h.perp, h.perp',
    h.diag]
  simp
  ring

theorem incorrect {i j : ι} (hne : i ≠ j) :
    ‖scaledEffect k t y v w i (state a b v w j)‖ ^ 2 = wrong k a b t y := by
  have hg : ⟪w i, w j⟫_ℂ = ((-(1 / k) : ℝ) : ℂ) := by
    rw [h.gram, ite_eq_right hne]
    push_cast
    rfl
  rw [h.action i j _ hg, h.pythagoras i j _ _ _ _ hg]
  unfold wrong axis
  have := h.pos.ne'
  field_simp
  ring

private theorem normalized_bounds (hs : axis k a b t ^ 2 + planar k a b t y ^ 2 = D)
    (hw : wrong k a b t y ≤ D) :
    let F := fun i ↦ ((k + 1 : ℝ) : ℂ)⁻¹ • scaledEffect k t y v w i
    (∑ i, F i) = 1 ∧
      ∀ i j, ‖F i (state a b v w j) - (if i = j then state a b v w j else 0)‖ ^ 2 ≤
        D / (k + 1) ^ 2 := by
  let m := ((k + 1 : ℝ) : ℂ)
  have hm : 0 < k + 1 := by linarith [h.pos]
  have hm' : m ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  dsimp only
  constructor
  · rw [← Finset.smul_sum, h.sum_scaledEffect, ← Complex.ofReal_one, ← Complex.ofReal_add,
      inv_smul_smul₀ hm']
  intro i j
  let target := if i = j then state a b v w j else 0
  have he : ‖scaledEffect k t y v w i (state a b v w j) - m • target‖ ^ 2 ≤ D := by
    by_cases hij : i = j
    · subst j
      unfold target m
      rw [ite_eq_left rfl, Complex.ofReal_add, Complex.ofReal_one, h.correct, hs]
    · unfold target
      rw [ite_eq_right hij, smul_zero, sub_zero, h.incorrect hij]
      exact hw
  change ‖m⁻¹ • scaledEffect k t y v w i (state a b v w j) - target‖ ^ 2 ≤ _
  rw [← show m⁻¹ • (scaledEffect k t y v w i (state a b v w j) - m • target) =
      m⁻¹ • scaledEffect k t y v w i (state a b v w j) - target by
        rw [smul_sub, inv_smul_smul₀ hm'], norm_smul, norm_inv, mul_pow, inv_pow]
  have hm₁ : ‖m‖ = k + 1 := by
    unfold m
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  rw [hm₁, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right he (sq_nonneg _)

/-- The normalized effects attain the bound simultaneously on all columns. -/
theorem attain (c : Certificate k a b t y D) :
    Feasible (state a b v w) (D / (k + 1) ^ 2) := by
  refine ⟨_, fun i ↦ ?_, h.normalized_bounds c.size c.miss⟩
  apply (h.positive c.parabola c.cap i).smul_of_nonneg
  rw [← Complex.ofReal_inv]
  exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (inv_nonneg.mpr (by linarith [h.pos]))

/-- Dropping positivity still gives symmetric maps summing to the identity. -/
theorem symmetric_family (hs : axis k a b t ^ 2 + planar k a b t y ^ 2 = D)
    (hw : wrong k a b t y ≤ D) :
    ∃ F : ι → H →ₗ[ℂ] H, (∀ i, (F i).IsSymmetric) ∧ (∑ i, F i) = 1 ∧
      ∀ i j, ‖F i (state a b v w j) - (if i = j then state a b v w j else 0)‖ ^ 2 ≤
        D / (k + 1) ^ 2 := by
  refine ⟨_, fun i ↦ ?_, h.normalized_bounds hs hw⟩
  have hr : (ray (v + (t : ℂ) • w i)).IsSymmetric := isSymmetric_rankOne_self _
  exact LinearMap.IsSymmetric.smul (by simp)
    (((hr.add (.smul (by simp) (ray_proj (h.diag i)).isSymmetric)).add
      (.smul (by simp) (h.residue_proj i).isSymmetric)).add h.rest_proj.isSymmetric)

/-- The least simultaneous squared error with leakage. -/
theorem optimal (c : Certificate k a b t y D) :
    IsLeast {E | Feasible (state a b v w) E} (D / (k + 1) ^ 2) := by
  refine ⟨h.attain c, ?_⟩
  rintro E ⟨F, hp, hF, he⟩
  exact h.lower c hp hF fun i ↦ by simpa using he i i

end Frame

end TDCSG.Physics.Holography.SimplexDetector
