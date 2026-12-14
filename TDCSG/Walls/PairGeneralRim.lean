/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairGeneralAngles

/-!
# Interior estimates for a pair after a split turn

A common translation is broken into pairs of rotations, each beginning
at the right disk. The distance from the rim grows with the number of
pairs already performed. The estimates apply also to odd orders.
-/

@[expose] public noncomputable section

open Complex Set
open scoped ComplexConjugate

namespace TDCSG.Supercritical.PairFrame

variable {n k : ℕ} {r s T : ℝ} {v a c e : ℂ}

/-- Each pair of rotations subtracts this displacement. -/
def displacement (e : ℂ) := 2 * (1 + e)

/-- The two disk tests for each pair of rotations, and the final interior bound. -/
def Corridor (r T : ℝ) (k : ℕ) (e x : ℂ) : Prop :=
  (∀ j : Fin k, ‖x - (j.val : ℂ) * displacement e - 1‖ < r ∧
    ‖x - (j.val : ℂ) * displacement e - 1 - 2 * e‖ < r) ∧
    ‖x - (k : ℂ) * displacement e‖ < r - (T + 1)

theorem isOpen_corridor (r T : ℝ) (k : ℕ) (e : ℂ) : IsOpen {x | Corridor r T k e x} := by
  simp only [Corridor, ofPred_and, ofPred_forall]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i ↦ ?_) (isOpen_lt (by fun_prop) (by fun_prop))
  exact IsOpen.inter (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))

private theorem inward_bound {p : ℝ} (hp : 1 ≤ p) (hr : 100 * p ≤ r)
    (ha : ‖a‖ = 1) (hs : -2 ≤ s) (hs' : s ≤ r + 0.05)
    (hc : ‖c‖ ≤ 4 * p) (hproj : 0.48 * p ≤ (a * conj c).re) :
    ‖(s : ℂ) * a - c‖ < r - 0.3 * p := by
  rcases le_total s 0 with h | h
  · refine lt_of_le_of_lt (norm_sub_le _ _) ?_
    rw [norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos h]
    linarith
  have he : ‖(s : ℂ) * a - c‖ ^ 2 = s ^ 2 + ‖c‖ ^ 2 - 2 * s * (a * conj c).re := by
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, norm_mul, ha,
      mul_one, Complex.norm_of_nonneg h, mul_assoc, mul_re, ofReal_re, ofReal_im]
    ring
  have hsq : s ^ 2 - 2 * s * (a * conj c).re ≤
      (r + 0.05) * (r + 0.05 - 0.96 * p) := by
    nlinarith only [mul_le_mul_of_nonneg_left hs' h, mul_le_mul_of_nonneg_left hproj h,
      mul_le_mul_of_nonneg_left hs' (show 0 ≤ r + 0.05 - 0.96 * p by linarith)]
  apply (sq_lt_sq₀ (norm_nonneg _) (by linarith : 0 ≤ r - 0.3 * p)).mp
  rw [he]
  nlinarith only [hsq, hp, hr, (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ 4 * p)).mpr hc,
    mul_le_mul_of_nonneg_left hr (show 0 ≤ p by linarith),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ r by linarith)]

private theorem step_bounds (ha : ‖a‖ = 1) (ha' : 0.24 ≤ a.re)
    (he : ‖e‖ = 1) (he' : 0.19 ≤ (a * conj e).re)
    (hs : -2 ≤ s) (hs' : s ≤ r + 0.05) (j : ℕ) (hr : 100 * (j + 1 : ℝ) ≤ r) :
    let x := -1 + (s : ℂ) * a - (j : ℂ) * displacement e - 1
    ‖x‖ < r - 0.3 * (j + 1 : ℝ) ∧ ‖x - 2 * e‖ < r - 0.3 * (j + 1 : ℝ) := by
  have hj := Nat.cast_nonneg (α := ℝ) j
  let c := 2 + (j : ℂ) * displacement e
  have hcn : ‖c‖ ≤ 2 + j * 4 := by
    refine le_trans (norm_add_le _ _) ?_
    rw [Complex.norm_ofNat, norm_mul, Complex.norm_natCast]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hj
    rw [displacement, norm_mul, Complex.norm_ofNat]
    linarith [norm_add_le (1 : ℂ) e, norm_one (α := ℂ)]
  have hcr : (a * conj c).re = 2 * a.re + 2 * j * (a.re + (a * conj e).re) := by
    have hh : a * conj c = 2 * a + 2 * (j : ℂ) * (a + a * conj e) := by
      simp only [c, displacement, map_add, map_mul, map_ofNat, map_natCast, map_one]
      ring
    rw [hh]
    simp [mul_re, mul_im]
  have hcr' : (a * conj (c + 2 * e)).re = (a * conj c).re + 2 * (a * conj e).re := by
    rw [map_add, map_mul, map_ofNat, mul_add, mul_left_comm a (2 : ℂ)]
    simp [mul_re]
  have hx : -1 + (s : ℂ) * a - (j : ℂ) * displacement e - 1 = s * a - c := by
    unfold c
    ring
  dsimp only
  rw [hx, sub_sub]
  constructor
  · exact inward_bound (by linarith) hr ha hs hs' (by linarith) (by nlinarith)
  · apply inward_bound (by linarith) hr ha hs hs'
    · refine le_trans (norm_add_le _ _) ?_
      rw [norm_mul, Complex.norm_ofNat, he]
      linarith
    · nlinarith

private theorem corridor_of_direction (hT : 2 ≤ T) (hk : 4 * (T + 10) ≤ k)
    (hr : 100 * (k + 1 : ℝ) ≤ r) (ha : ‖a‖ = 1) (ha' : 0.24 ≤ a.re)
    (he : ‖e‖ = 1) (he' : 0.19 ≤ (a * conj e).re)
    (hs : -2 ≤ s) (hs' : s ≤ r + 0.05) :
    Corridor r T k e (-1 + (s : ℂ) * a) := by
  have hb := step_bounds ha ha' he he' hs hs'
  constructor
  · intro j
    have hj : (j.val : ℝ) < k := by exact_mod_cast j.isLt
    obtain ⟨h₁, h₂⟩ := hb j.val (by linarith)
    have hlt : r - 0.3 * (j.val + 1 : ℝ) < r := by linarith [Nat.cast_nonneg (α := ℝ) j.val]
    exact ⟨h₁.trans hlt, h₂.trans hlt⟩
  · have h := (hb k hr).1
    let x := -1 + (s : ℂ) * a - (k : ℂ) * displacement e
    change ‖x - 1‖ < _ at h
    change ‖x‖ < _
    have hx := norm_add_le (x - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at hx
    linarith

/-- A placement across the left rim with both post-turn sites in the open
set of points admitting all the prescribed translations. -/
theorem exists_general_rim (hn : Admissible n n) (hk : 4 * (superRadius n n + 10) ≤ k)
    (hr : 100 * (k + 1 : ℝ) ≤ r) (hv : v ≠ 0) (hd : 2 * ‖v‖ ≤ r + 2) :
    ∃ u w ζ e : ℂ, u ^ n = 1 ∧ ζ ^ n = 1 ∧ ζ ≠ 1 ∧ (-e) ^ n = 1 ∧
      ‖w - 1‖ < r - ‖v‖ ∧ r < ‖w + u * v + 1‖ ∧ ‖w - u * v + 1‖ < r ∧
      Corridor r (superRadius n n) k e (w + u * v) ∧
      Corridor r (superRadius n n) k e (-1 + ζ * (w - u * v + 1)) := by
  obtain ⟨u, ζ, e, a, hu, hz, hne, he, heq, he', ha, hb, ha', hb', hae, hbe⟩ :=
    pair_directions hn hv
  have hT := two_le_superRadius hn
  let δ := min ‖v‖ 0.05
  have hv' := norm_pos_iff.mpr hv
  have hδ : 0 < δ := lt_min hv' (by norm_num)
  have hδv : δ ≤ ‖v‖ := min_le_left _ _
  have hδ' : δ ≤ 0.05 := min_le_right _ _
  let s := r + δ
  let t := s - 2 * ‖v‖
  have hs : r < s := lt_add_of_pos_right _ hδ
  have hs' : s ≤ r + 0.05 := add_le_add le_rfl hδ'
  have ht : -2 ≤ t := by dsimp [t]; linarith
  have ht' : t < r := by dsimp [t, s]; linarith
  let w := -1 + ((s - ‖v‖ : ℝ) : ℂ) * a
  have hx : w + u * v = -1 + (s : ℂ) * a := by
    unfold w
    rw [heq, ofReal_sub]
    ring
  have hy : w - u * v = -1 + (t : ℂ) * a := by
    dsimp [w, t]
    rw [heq]
    push_cast
    ring
  refine ⟨u, w, ζ, e, hu, hz, hne, he, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show w - 1 = ((s - ‖v‖ : ℝ) : ℂ) * a - 2 by unfold w; ring]
    refine lt_trans (inward_bound (p := 1) le_rfl (r := r - ‖v‖) (by linarith)
      ha (by linarith) (by linarith) (by norm_num) ?_) (by linarith)
    simp [mul_re]
    linarith
  · rw [hx, neg_add_cancel_comm, norm_mul, ha, mul_one,
      Complex.norm_of_nonneg (by linarith : 0 ≤ s)]
    exact hs
  · rw [hy, neg_add_cancel_comm, norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith, ht'⟩
  · rw [hx]
    exact corridor_of_direction hT hk hr ha (by linarith) he' hae (by linarith) hs'
  · rw [hy, neg_add_cancel_comm, mul_left_comm ζ (t : ℂ)]
    exact corridor_of_direction hT hk hr hb hb' he' hbe ht (by linarith)

end TDCSG.Supercritical.PairFrame
