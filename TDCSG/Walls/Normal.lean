/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Lattice
import TDCSG.CriticalRadius.Five.Levels

/-!
# Exposing normals for small displacements

For every nonzero label of weight zero with ‖proj a‖ < 1/2 there is a linear
functional positive on proj a and strictly negative on two directions with
opposite coefficient signs.
-/

@[expose] public section

open Complex Filter Topology
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five

open Label

private theorem dir_bounds {i j : Fin 5} (hne : i ≠ j) :
    -1 < (dir (i - j)).re ∧ (dir (i - j)).re ≤ 1 / 2 := by
  have hu : φ < 2 := by nlinarith [Real.goldenRatio_sq]
  have hl : 0 < φ := Real.goldenRatio_pos
  rcases re_dir_of_ne_zero (sub_ne_zero.mpr hne) with h | h <;> constructor <;> linarith

private theorem two_positive {a : Label} (hw : weight a = 0) (ha : a ≠ 0)
    (hs : ‖proj a‖ < 1 / 2) :
    ∃ i j, 0 < a i ∧ 0 < a j ∧ i ≠ j := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
    by_contra! h
    apply ha
    funext i
    have hi := Finset.single_le_sum (f := fun j ↦ -a j)
      (fun j _ ↦ neg_nonneg.mpr (h j)) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib, ← weight_apply, hw, neg_zero] at hi
    exact le_antisymm (h i) (neg_nonpos.mp hi)
  by_contra! h
  let g (j : Fin 5) := (a j : ℝ) * ((dir (j - i)).re - 1 / 2)
  have hnon (j) (_ : j ∈ Finset.univ) : 0 ≤ g j := by
    by_cases hj : j = i
    · subst j
      simp [g]
      positivity
    exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast
      (show a j ≤ 0 from le_of_not_gt fun h' ↦ Ne.symm hj (h i j hi h')))
      (sub_nonpos.mpr (dir_bounds hj).2)
  have he : (∑ j, g j) = (proj a * conj (dir i)).re := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Int.cast_sum, ← weight_apply, hw, Int.cast_zero, zero_mul, sub_zero]
    simp [proj_apply, Finset.sum_mul, mul_assoc, dir_mul_conj_dir, re_sum]
  have hb := Finset.single_le_sum hnon (Finset.mem_univ i)
  rw [he] at hb
  have hu := re_le_norm (proj a * conj (dir i))
  rw [norm_mul, norm_conj, norm_dir, mul_one] at hu
  have hai : (1 : ℝ) ≤ a i := by exact_mod_cast (show 1 ≤ a i by omega)
  simp only [g, sub_self, dir_zero, one_re] at hb
  linarith

private theorem one_transverse {p : ℂ} (hp : p ≠ 0) {i j : Fin 5} (hne : i ≠ j)
    (hi : (dir i * conj p).im = 0) (hj : (dir j * conj p).im = 0) : False := by
  have he : ((dir i * conj p) * conj (dir j * conj p)).im = 0 := by
    rw [mul_im, conj_im, hi, hj]
    ring
  rw [map_mul, starRingEnd_self_apply, show dir i * conj p * (conj (dir j) * p) =
    dir i * conj (dir j) * (p * conj p) by ring, dir_mul_conj_dir, mul_conj] at he
  have hz : (dir (i - j)).im = 0 := by
    simpa [mul_im, hp] using he
  have hu := Complex.sq_norm (dir (i - j))
  rw [norm_dir, Complex.normSq_apply, hz] at hu
  obtain ⟨hl, hr⟩ := dir_bounds hne
  nlinarith

private theorem shared_negative (a : Label) (s : Fin 5 → ℝ)
    (hz : ∑ k, (a k : ℝ) * s k = 0)
    {i j : Fin 5} (hi : 0 < a i) (hj : a j < 0) (hsi : s i < 0) (hsj : s j ≠ 0) :
    ∃ k l, 0 < a k ∧ a l < 0 ∧
      ((s k < 0 ∧ s l < 0) ∨ (0 < s k ∧ 0 < s l)) := by
  by_cases h : ∃ l, a l < 0 ∧ s l < 0
  · obtain ⟨l, hl, hl'⟩ := h
    exact ⟨i, l, hi, hl, .inl ⟨hsi, hl'⟩⟩
  push Not at h
  obtain ⟨k, hk⟩ : ∃ k, 0 < (a k : ℝ) * s k := by
    by_contra! hn
    exact (Finset.sum_neg' (fun k _ ↦ hn k) ⟨i, Finset.mem_univ i,
      mul_neg_of_pos_of_neg (by exact_mod_cast hi) hsi⟩).ne hz
  rcases mul_pos_iff.mp hk with ⟨hka, hks⟩ | ⟨hka, hks⟩
  · exact ⟨k, j, by exact_mod_cast hka, hj, .inr ⟨hks, lt_of_le_of_ne (h j hj) (Ne.symm hsj)⟩⟩
  exact (not_lt.mpr (h k (by exact_mod_cast hka)) hks).elim

private theorem transverse_pair (a : Label) (s : Fin 5 → ℝ)
    (hz : ∑ k, (a k : ℝ) * s k = 0)
    {i j : Fin 5} (hi : 0 < a i) (hj : a j < 0) (hsi : s i ≠ 0) (hsj : s j ≠ 0) :
    ∃ k l, 0 < a k ∧ a l < 0 ∧
      ((s k < 0 ∧ s l < 0) ∨ (0 < s k ∧ 0 < s l)) := by
  rcases lt_or_gt_of_ne hsi with h | h
  · exact shared_negative a s hz hi hj h hsj
  obtain ⟨k, l, hk, hl, he⟩ := shared_negative a (fun m ↦ -s m)
    (by simp [Finset.sum_neg_distrib, hz]) hi hj (neg_lt_zero.mpr h) (neg_ne_zero.mpr hsj)
  exact ⟨k, l, hk, hl, by simpa using he.symm⟩

private theorem tilt {p x y u : ℂ} (hp : p ≠ 0) (hu : (p * star u).re = 0)
    (hx : (x * star u).re < 0) (hy : (y * star u).re < 0) :
    ∃ ν : ℂ, 0 < (p * star ν).re ∧ (x * star ν).re < 0 ∧ (y * star ν).re < 0 := by
  let f (t : ℝ) := u + t * p
  have hev (z : ℂ) (hz : (z * star u).re < 0) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (z * star (f t)).re < 0 := by
    have hc : Continuous (fun t ↦ (z * star (f t)).re) := by unfold f; fun_prop
    exact (hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa [f] using hz)))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htx, hty⟩ := (hpos.and ((hev x hx).and (hev y hy))).exists
  refine ⟨f t, ?_, htx, hty⟩
  change 0 < t at ht
  change 0 < (p * conj (u + ↑t * p)).re
  rw [map_add, mul_add, add_re, show (p * conj u).re = 0 from hu, zero_add,
    map_mul, conj_ofReal, mul_left_comm, mul_conj, ← ofReal_mul, ofReal_re]
  exact mul_pos ht (normSq_pos.mpr hp)

/-- A small nonzero displacement admits a forward normal scoring a positive
and a negative coordinate direction both strictly below zero. -/
theorem exists_exposing_normal (a : Label) (hw : weight a = 0) (ha : a ≠ 0)
    (hs : ‖proj a‖ < 1 / 2) :
    ∃ ν : ℂ, 0 < (proj a * star ν).re ∧ ∃ i j, 0 < a i ∧ a j < 0 ∧
      (dir i * star ν).re < 0 ∧ (dir j * star ν).re < 0 := by
  let p := proj a
  have hp : p ≠ 0 := fun he ↦ ha (eq_of_weight_proj (by simpa using hw) (by simpa using he))
  let s (k : Fin 5) := (dir k * conj p).im
  have htrans {b : Label} (hb : weight b = 0) (hn : b ≠ 0) (ht : ‖proj b‖ < 1 / 2) :
      ∃ i, 0 < b i ∧ s i ≠ 0 := by
    obtain ⟨i, j, hi, hj, hij⟩ := two_positive hb hn ht
    by_cases h : s i = 0
    · exact ⟨j, hj, one_transverse hp hij h⟩
    exact ⟨i, hi, h⟩
  obtain ⟨i, hi, hsi⟩ := htrans hw ha hs
  obtain ⟨j, hj, hsj⟩ := htrans (b := -a) (by simp [hw]) (neg_ne_zero.mpr ha) (by simpa using hs)
  have hz : ∑ k, (a k : ℝ) * s k = 0 := by
    have he : (proj a * conj p).im = 0 := by rw [show proj a = p from rfl, mul_conj, ofReal_im]
    rw [proj_apply, Finset.sum_mul, im_sum] at he
    simpa only [s, mul_assoc, mul_im, intCast_re, intCast_im, zero_mul, add_zero] using he
  obtain ⟨k, l, hk, hl, hkl⟩ := transverse_pair a s hz hi (show a j < 0 by simpa using hj) hsi hsj
  let u := I * p
  have hu (z : ℂ) : (z * star u).re = (z * conj p).im := by
    simp [u]
    ring
  have hpu : (p * star u).re = 0 := by rw [hu, mul_conj, ofReal_im]
  obtain ⟨ν, hν, hk', hl'⟩ :
      ∃ ν : ℂ, 0 < (p * star ν).re ∧ (dir k * star ν).re < 0 ∧
        (dir l * star ν).re < 0 := by
    rcases hkl with ⟨hk', hl'⟩ | ⟨hk', hl'⟩
    · exact tilt hp hpu (by rw [hu]; exact hk') (by rw [hu]; exact hl')
    exact tilt (u := -u) hp (by simp only [star_neg, mul_neg, neg_re, hpu, neg_zero])
      (by rw [star_neg, mul_neg, neg_re, hu]; exact neg_lt_zero.mpr hk')
      (by rw [star_neg, mul_neg, neg_re, hu]; exact neg_lt_zero.mpr hl')
  exact ⟨ν, hν, k, l, hk, hl, hk', hl'⟩

end TDCSG.Five
