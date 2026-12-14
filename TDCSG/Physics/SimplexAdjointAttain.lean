/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SimplexAdjointLower
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Attainment for the full closed range of common overlaps

The optimizer equalizes correct and incorrect errors. The two singular cases
are handled directly, including when the input span fills the ambient space.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace TensorProduct

namespace TDCSG.Physics.Holography.SimplexDetector.Adjoint

variable {ι H K : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {k a b r E : ℝ} {u : ι → H} {e : ι → K}

variable {T c t y : ℝ}

/-- The wrong-label error splits into a scaled copy of the correct error and
one residual square. The sign in front of the planar component matters. -/
theorem wrong_split (hk : 2 ≤ k) :
    k ^ 2 * wrong k a b t y =
      axis k a b t ^ 2 + planar k a b t y ^ 2 +
        (k ^ 2 - 1) * (k * ((k - y) / (k - 1) * b) - planar k a b t y) ^ 2 := by
  have : 0 < k := by linarith
  have : 0 < k - 1 := by linarith
  unfold wrong planar
  field_simp
  ring

/-- At the candidate both kinds of squared error have the same numerator. -/
theorem equalize (hk : 2 ≤ k) (hb : 0 < b) (ht : 0 < T)
    (hn : T ^ 2 = (k * a) ^ 2 + b ^ 2)
    (hc : c * (T + (k - 1) * b) = k * (k * a ^ 2 - b ^ 2)) :
    ∃ t y, axis k a b t ^ 2 + planar k a b t y ^ 2 = c ^ 2 ∧
      wrong k a b t y = c ^ 2 := by
  let t := (k * a - k * a * c / T) / b
  let y := k + 1 - (t * a - b * c / T) / b
  have hx : axis k a b t = k * a * c / T := by
    unfold axis t
    rw [div_mul_cancel₀ _ hb.ne']
    ring
  have hy : planar k a b t y = -(b * c / T) := by
    unfold planar y
    rw [sub_sub_cancel, div_mul_cancel₀ _ hb.ne']
    ring
  have hs : axis k a b t ^ 2 + planar k a b t y ^ 2 = c ^ 2 := by
    rw [hx, hy]
    field_simp
    linear_combination -c ^ 2 * hn
  have hk' : 0 < k := by linarith
  have hl : 0 < k - 1 := by linarith
  have hd : k * ((k - y) / (k - 1) * b) - planar k a b t y = c := by
    rw [hy]
    unfold y t
    field_simp
    linear_combination c * hn - T * hc
  refine ⟨t, y, hs, ?_⟩
  apply mul_left_cancel₀ (sq_pos_of_pos hk').ne'
  rw [wrong_split hk, hs, hd]
  ring

private theorem interior (hk : 2 ≤ k) (hc : (Fintype.card ι : ℝ) = k + 1)
    (hr : -1 / k < r) (hr' : r < 1) (hu : Common u r) (he : Orthonormal ℂ e) :
    Symmetric u e (value k r) := by
  have hk' : 0 < k := by linarith
  have hm : 0 < k + 1 := by linarith
  have ha : 0 < 1 + k * r := by linarith [(div_lt_iff₀ hk').mp hr]
  have hb := Real.sqrt_pos_of_pos (div_pos (mul_pos hk' (sub_pos.mpr hr')) hm)
  obtain ⟨hn, hw, _, hT, ht, _⟩ := weights hk hr.le hr'.le
  obtain ⟨v, w, h, rfl⟩ := hu.frame hk hc (Real.sqrt_pos_of_pos (div_pos ha hm)) hb hn hw
  obtain ⟨t, y, hs, hd⟩ := equalize (c := amplitude k r) hk hb ht hT (by
    unfold amplitude
    have : 0 < k - 1 := by linarith
    rw [div_mul_cancel₀ _ (by positivity)]
    linear_combination k * hw + k * hn)
  obtain ⟨F, hs, hf, hF⟩ := h.symmetric_family hs hd.le
  exact ⟨F, hs, hf, (bounds_iff hu he F).mpr hF⟩

theorem value_left (hk : 2 ≤ k) : value k (-1 / k) = 1 / (k + 1) ^ 2 := by
  have : 0 < k := by linarith
  unfold value amplitude
  rw [show k + k * (k - 1) * (-1 / k) = 1 by field_simp; ring,
    show k * (1 - -1 / k) / (k + 1) = 1 by field_simp; ring, Real.sqrt_one,
    show 1 + (k - 1) * 1 = k by ring]
  field_simp

theorem value_right (hk : 2 ≤ k) : value k 1 = k ^ 2 / (k + 1) ^ 2 := by
  have : 0 < k := by linarith
  unfold value amplitude
  rw [show k + k * (k - 1) * 1 = k ^ 2 by ring, Real.sqrt_sq this.le]
  simp
  field_simp

omit [DecidableEq ι] in
/-- Any positive witness also passes the symmetry constraint. -/
theorem of_positive (h : Realizable u e E) : Symmetric u e E := by
  obtain ⟨F, hF, hf, he⟩ := h
  exact ⟨F, fun i ↦ (hF i).isSymmetric, hf, he⟩

omit [Fintype ι] in
private theorem column_unit (hu : Common u r) (j : ι) : ‖u j‖ ^ 2 = 1 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hu, ite_eq_left rfl, RCLike.one_re]

/-- The coincident endpoint only needs the uniform measurement. -/
theorem right (hk : 2 ≤ k) (hc : (Fintype.card ι : ℝ) = k + 1)
    (hu : Common u 1) (he : Orthonormal ℂ e) : Realizable u e (value k 1) := by
  rw [realizable_iff hu he, value_right hk]
  have hm : 0 < k + 1 := by linarith
  have hm' := Complex.ofReal_ne_zero.mpr hm.ne'
  let m := ((k + 1 : ℝ) : ℂ)
  have hc' : (Fintype.card ι : ℂ) = m := by unfold m; exact_mod_cast hc
  have hid : (1 : H →ₗ[ℂ] H).IsSymmetricProjection := ⟨mul_one _, .one⟩
  refine ⟨fun _ ↦ m⁻¹ • 1, fun _ ↦ hid.isPositive.smul_of_nonneg ?_, ?_, ?_⟩
  · unfold m
    rw [← Complex.ofReal_inv]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (inv_nonneg.mpr hm.le)
  · rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, hc', smul_inv_smul₀ hm']
  intro i j
  rw [LinearMap.smul_apply, one_apply_eq_self]
  split
  · rw [← one_smul ℂ (u j), smul_smul, mul_one, ← sub_smul, norm_smul, mul_pow,
      column_unit hu, mul_one, show m⁻¹ - 1 = ((-k / (k + 1) : ℝ) : ℂ) by
        unfold m
        rw [Complex.ofReal_div, Complex.ofReal_neg]
        field_simp
        push_cast
        ring, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, neg_sq]
  · rw [sub_zero, norm_smul, mul_pow, column_unit hu, mul_one, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, inv_pow, sq_abs, ← one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

open InnerProductSpace

/-- The centered endpoint has a tight frame on its span. The unused complement
is split uniformly between the labels. -/
theorem left (hk : 2 ≤ k) (hc : (Fintype.card ι : ℝ) = k + 1)
    (hu : Common u (-1 / k)) (he : Orthonormal ℂ e) : Realizable u e (value k (-1 / k)) := by
  rw [realizable_iff hu he, value_left hk]
  have hk' : 0 < k := by linarith
  have hk'' := Complex.ofReal_ne_zero.mpr hk'.ne'
  have hm : 0 < k + 1 := by linarith
  have hm' := Complex.ofReal_ne_zero.mpr hm.ne'
  let m := ((k + 1 : ℝ) : ℂ)
  have hc' : (Fintype.card ι : ℂ) = m := by unfold m; exact_mod_cast hc
  have hzero : ∑ j, u j = 0 := by
    have h : ‖∑ j, u j‖ ^ 2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
      simp [inner_total hc hu, show 1 + k * (-1 / k) = 0 by field_simp; ring]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  let P := fun i ↦ ((k / (k + 1) : ℝ) : ℂ) • ray (u i)
  have hp (i : ι) : (P i).IsPositive :=
    (show (ray (u i)).IsPositive from isPositive_rankOne_self _).smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr (div_nonneg hk'.le hm.le))
  have hcol (i j : ι) :
      P i (u j) = (if i = j then u j else 0) - m⁻¹ • u i := by
    change ((k / (k + 1) : ℝ) : ℂ) • (⟪u i, u j⟫_ℂ • u i) = _
    rw [smul_smul, hu, Complex.ofReal_div]
    split
    next h =>
      subst i
      rw [mul_one, show (k : ℂ) / m = 1 - m⁻¹ by
        unfold m
        field_simp
        push_cast
        ring, sub_smul, one_smul]
    next =>
      rw [zero_sub, ← neg_smul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
        show (k : ℂ) / m * (-1 / k) = -m⁻¹ by unfold m; field_simp]
  have happ (j : ι) : (∑ i, P i) (u j) = u j := by
    simp only [LinearMap.sum_apply, hcol, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.smul_sum, hzero, smul_zero, sub_zero]
  have hproj : (∑ i, P i).IsSymmetricProjection := by
    refine ⟨?_, LinearMap.isSymmetric_sum _ fun i _ ↦ (hp i).isSymmetric⟩
    change (∑ i, P i) * (∑ i, P i) = ∑ i, P i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext x
    change (∑ i, P i) (((k / (k + 1) : ℝ) : ℂ) • (⟪u i, x⟫_ℂ • u i)) =
      ((k / (k + 1) : ℝ) : ℂ) • (⟪u i, x⟫_ℂ • u i)
    rw [map_smul, map_smul, happ]
  have hid : (1 : H →ₗ[ℂ] H).IsSymmetricProjection := ⟨mul_one _, .one⟩
  have hq := hproj.sub_of_range_le_range hid (fun x _ ↦ ⟨x, rfl⟩)
  refine ⟨fun i ↦ P i + m⁻¹ • (1 - ∑ j, P j), fun i ↦ (hp i).add
    (hq.isPositive.smul_of_nonneg ?_), ?_, ?_⟩
  · unfold m
    rw [← Complex.ofReal_inv]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (inv_nonneg.mpr hm.le)
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, hc', smul_inv_smul₀ hm', add_sub_cancel]
  intro i j
  rw [LinearMap.add_apply, hcol, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    happ, sub_self, smul_zero, add_zero, sub_right_comm, sub_self, zero_sub,
    norm_neg, norm_smul, mul_pow, column_unit hu, mul_one, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, inv_pow, sq_abs, one_div]

/-- Sharp squared error for all common real overlaps, singular endpoints included. -/
theorem optimal (hk : 2 ≤ k) (hc : (Fintype.card ι : ℝ) = k + 1)
    (hr : -1 / k ≤ r) (hr' : r ≤ 1) (hu : Common u r) (he : Orthonormal ℂ e) :
    IsLeast {E | Symmetric u e E} (value k r) := by
  refine ⟨?_, fun _ h ↦ lower hk hc hr hr' hu he h⟩
  rcases hr.eq_or_lt with rfl | h
  · exact of_positive (left hk hc hu he)
  rcases hr'.eq_or_lt with rfl | h'
  · exact of_positive (right hk hc hu he)
  exact interior hk hc h h' hu he

/-- The same optimum holds with two separate ambient action tests. -/
theorem optimal_tested (hk : 2 ≤ k) (hc : (Fintype.card ι : ℝ) = k + 1)
    (hr : -1 / k ≤ r) (hr' : r ≤ 1) (hu : Common u r) (he : Orthonormal ℂ e) :
    IsLeast {E | Tested u e E} (value k r) := by
  simp_rw [tested_iff hu he]
  exact optimal hk hc hr hr' hu he

/-- Positivity costs nothing at either singular endpoint. -/
theorem positive_endpoint (hk : 2 ≤ k) (hc : (Fintype.card ι : ℝ) = k + 1)
    (hr : r = -1 / k ∨ r = 1) (hu : Common u r) (he : Orthonormal ℂ e) :
    IsLeast {E | Realizable u e E} (value k r) := by
  have h : -1 / k ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rcases hr with rfl | rfl
  · exact ⟨left hk hc hu he, fun _ hE ↦ lower hk hc le_rfl h hu he (of_positive hE)⟩
  · exact ⟨right hk hc hu he, fun _ hE ↦ lower hk hc h le_rfl hu he (of_positive hE)⟩

end TDCSG.Physics.Holography.SimplexDetector.Adjoint
