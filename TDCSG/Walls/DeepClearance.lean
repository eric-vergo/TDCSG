/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DeepShort

/-!
# Uniform clearance on the middle levels
-/

@[expose] public section

open Complex
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.Label

/-- The outward horizontal direction chosen by the level. -/
def deepGap (a : Label) : ℂ := if weight a = 2 then -1 else 1

theorem norm_deepGap (a : Label) : ‖deepGap a‖ = 1 := by
  unfold deepGap
  split <;> simp

private theorem adjacent_re (i : Fin 5) :
    |(dir i - dir (i + 1)).re| ≤ (2 * φ - 1) / 2 := by
  have h₁ : (dir 1).re = (φ - 1) / 2 := by rw [show dir 1 = zeta by simp [dir], re_zeta]
  have h₂ : (dir 2).re = -φ / 2 := re_zeta_sq
  have h₃ : (dir 3).re = -φ / 2 := re_zeta_pow_three
  have h₄ : (dir 4).re = (φ - 1) / 2 := re_zeta_pow_four
  have hp : 3 / 2 < φ := by nlinarith [Real.one_lt_goldenRatio, Real.goldenRatio_sq]
  rw [sub_re, abs_le]
  fin_cases i <;> norm_num [h₁, h₂, h₃, h₄,
    show (1 + 1 : Fin 5) = 2 by rfl, show (2 + 1 : Fin 5) = 3 by rfl,
    show (3 + 1 : Fin 5) = 4 by rfl, show (4 + 1 : Fin 5) = 0 by rfl] <;>
    (try constructor) <;> linarith

private theorem adjacent_bound {d : Label} (hd : IsGoldenRoot 0 d) (a : Label)
    {r : ℝ} (hr : 0 < r) (hr' : r < 2 * (φ - 1)) :
    r * (proj d * conj (deepGap a)).re < ‖proj d‖ ^ 2 := by
  have hh : |(proj d).re| ≤ (2 * φ - 1) / 2 := by
    obtain ⟨i, rfl | rfl⟩ := hd
    · change |(proj (basis i - basis (i + 1))).re| ≤ _
      rw [map_sub, proj_basis, proj_basis]
      exact adjacent_re i
    · rw [map_neg, neg_re, abs_neg]
      change |(proj (basis i - basis (i + 1))).re| ≤ _
      rw [map_sub, proj_basis, proj_basis]
      exact adjacent_re i
  have hu : (proj d * conj (deepGap a)).re ≤ (2 * φ - 1) / 2 := by
    unfold deepGap
    split
    · simpa using (neg_le_abs (proj d).re).trans hh
    · simpa using (le_abs_self (proj d).re).trans hh
  rw [hd.norm_proj, pow_zero, mul_one, shortChord_sq]
  refine (mul_le_mul_of_nonneg_left hu hr.le).trans_lt ?_
  exact (mul_lt_mul_of_pos_right hr' (by linarith [Real.one_lt_goldenRatio] :
    0 < (2 * φ - 1) / 2)).trans_eq (by nlinarith [Real.goldenRatio_sq])

private theorem unit_bound (i : Fin 5) {r : ℝ} (hr : 0 < r) (hr' : r < 2 * (φ - 1)) :
    r * -(dir i).re < 1 := by
  have h := (component_dir_bounds i 0).1
  rw [dir_zero, map_one, mul_one] at h
  refine (mul_le_mul_of_nonneg_left (by linarith : -(dir i).re ≤ φ / 2) hr.le).trans_lt ?_
  exact (mul_lt_mul_of_pos_right hr' (half_pos Real.goldenRatio_pos)).trans_eq
    (by nlinarith [Real.goldenRatio_sq])

private theorem clearance_of_component {d v : ℂ} {r : ℝ} (hr : 0 < r) (hv : ‖v‖ = 1)
    (he : r * (d * conj v).re < ‖d‖ ^ 2) :
    r < ‖2 * d - r * v‖ := by
  apply (sq_lt_sq₀ hr.le (norm_nonneg _)).mp
  rw [Complex.sq_norm, normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
    norm_mul, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos hr,
    hv, mul_one, map_mul, conj_ofReal, mul_mul_mul_comm, mul_re (2 * (r : ℂ))]
  simp only [re_ofNat, im_ofNat, mul_re, mul_im, ofReal_re, ofReal_im,
    mul_zero, zero_mul, add_zero, sub_zero]
  rw [mul_re] at he
  linarith

/-- The horizontal test point lies strictly outside all other middle-level disks. -/
theorem deep_clearance {u x y : ℂ} (hu : GenericShift u) {a b : Label}
    (ha : GridClosed u x a) (hb : GridClosed u y b) (hda : Deep a) (hdb : Deep b)
    (hne : a ≠ b) {r : ℝ} (hr : 0 < r) (hr' : r < 2 * (φ - 1)) :
    r < ‖2 * (proj b - proj a) - r * deepGap a‖ := by
  rcases lt_or_ge ‖proj b - proj a‖ (2 * (φ - 1)) with hp | hp
  · apply clearance_of_component hr (norm_deepGap _)
    by_cases hw : weight a = weight b
    · rw [← map_sub]
      exact adjacent_bound (deep_short_same hu ha hb hda hw hne hp) a hr hr'
    rcases hda with ha' | ha' <;> rcases hdb with hb' | hb'
    · exact (hw (ha'.trans hb'.symm)).elim
    · obtain ⟨i, he⟩ := deep_short_cross hu ha hb ha' hb' hp
      rw [he, map_add, proj_basis, add_sub_cancel_left, norm_dir, one_pow]
      simpa [deepGap, ha'] using unit_bound i hr hr'
    · rw [norm_sub_rev] at hp
      obtain ⟨i, he⟩ := deep_short_cross hu hb ha hb' ha' hp
      rw [show deepGap a = 1 by simp [deepGap, ha'], he, map_add, proj_basis,
        show proj b - (proj b + dir i) = -dir i by abel, norm_neg, norm_dir, one_pow]
      simpa using unit_bound i hr hr'
    · exact (hw (ha'.trans hb'.symm)).elim
  · have h := norm_le_norm_sub_add (2 * (proj b - proj a)) (r * deepGap a)
    rw [norm_mul, norm_mul (r : ℂ), Complex.norm_ofNat, norm_deepGap, norm_real,
      Real.norm_eq_abs, abs_of_pos hr] at h
    linarith

end TDCSG.Five.Label

end
