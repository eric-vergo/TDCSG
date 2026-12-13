/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Lattice
import TDCSG.CriticalRadius.Five.Levels

/-!
# Exposing normals for fivefold displacements

For every nonzero label of weight zero with ‖proj a‖ < 1/2 there is a linear
functional positive on proj a and strictly negative on two directions with
opposite coefficient signs. Without a size restriction the positive coordinate
can still be scored strictly below the terminal displacement.
-/

@[expose] public section

open Complex Filter Topology
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five

open Label

private theorem dir_bounds {i j : Fin 5} (hne : i ≠ j) :
    -1 < (dir (i - j)).re ∧ (dir (i - j)).re < 1 / 2 := by
  have hu : φ < 2 := by nlinarith [Real.goldenRatio_sq]
  have hl : 0 < φ := Real.goldenRatio_pos
  rcases re_dir_of_ne_zero (sub_ne_zero.mpr hne) with h | h <;> constructor <;> linarith

private theorem positive_coord {a : Label} (hw : weight a = 0) (ha : a ≠ 0) :
    ∃ i, 0 < a i := by
  by_contra! h
  apply ha
  funext i
  have hi := Finset.single_le_sum (f := fun j ↦ -a j)
    (fun j _ ↦ neg_nonneg.mpr (h j)) (Finset.mem_univ i)
  rw [Finset.sum_neg_distrib, ← weight_apply, hw, neg_zero] at hi
  exact le_antisymm (h i) (neg_nonpos.mp hi)

private theorem sole_positive {a : Label} (hw : weight a = 0) {i : Fin 5} (hi : 0 < a i)
    (h : ∀ j, 0 < a j → j = i) :
    (a i : ℝ) / 2 < (proj a * conj (dir i)).re := by
  obtain ⟨j, hj⟩ := positive_coord (a := -a) (by simp [hw]) (by
    intro he
    have := congrFun (neg_eq_zero.mp he) i
    simp at this
    omega)
  change 0 < -a j at hj
  have hji : j ≠ i := by rintro rfl; omega
  let g (j : Fin 5) := (a j : ℝ) * ((dir (j - i)).re - 1 / 2)
  have hnon (j) (_ : j ∈ Finset.univ) : 0 ≤ g j := by
    by_cases hj : j = i
    · subst j
      simp only [g, sub_self, dir_zero, Complex.one_re]
      exact mul_nonneg (by positivity) (by norm_num)
    exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast
      (show a j ≤ 0 from le_of_not_gt fun h' ↦ hj (h j h')))
      (sub_nonpos.mpr (dir_bounds hj).2.le)
  have he : (∑ j, g j) = (proj a * conj (dir i)).re := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Int.cast_sum, ← weight_apply, hw, Int.cast_zero, zero_mul, sub_zero]
    simp [proj_apply, Finset.sum_mul, mul_assoc, dir_mul_conj_dir, re_sum]
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (f := g)
    (Finset.subset_univ {j, i}) (fun k hk _ ↦ hnon k hk)
  rw [he, Finset.sum_pair hji] at hb
  have hjg : 0 < g j := mul_pos_of_neg_of_neg (by exact_mod_cast (show a j < 0 by omega))
    (sub_neg.mpr (dir_bounds hji).2)
  rw [show g i = (a i : ℝ) / 2 by simp [g]; ring] at hb
  linarith

private theorem two_positive {a : Label} (hw : weight a = 0) (ha : a ≠ 0)
    (hs : ‖proj a‖ < 1 / 2) :
    ∃ i j, 0 < a i ∧ 0 < a j ∧ i ≠ j := by
  obtain ⟨i, hi⟩ := positive_coord hw ha
  by_contra! h
  have hb := sole_positive hw hi (fun j hj ↦ (h i j hi hj).symm)
  have hu := re_le_norm (proj a * conj (dir i))
  rw [norm_mul, norm_conj, norm_dir, mul_one] at hu
  have hai : (1 : ℝ) ≤ a i := by exact_mod_cast (show 1 ≤ a i by omega)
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

private theorem normal_of_transverse {a : Label} (hw : weight a = 0) (ha : a ≠ 0)
    {i j : Fin 5} (hi : 0 < a i) (hj : a j < 0)
    (hsi : (dir i * conj (proj a)).im ≠ 0) (hsj : (dir j * conj (proj a)).im ≠ 0) :
    ∃ ν : ℂ, 0 < (proj a * star ν).re ∧ ∃ i j, 0 < a i ∧ a j < 0 ∧
      (dir i * star ν).re < 0 ∧ (dir j * star ν).re < 0 := by
  let p := proj a
  have hp : p ≠ 0 := fun he ↦ ha (eq_of_weight_proj (by simpa using hw) (by simpa using he))
  let s (k : Fin 5) := (dir k * conj p).im
  have hz : ∑ k, (a k : ℝ) * s k = 0 := by
    have he : (proj a * conj p).im = 0 := by rw [show proj a = p from rfl, mul_conj, ofReal_im]
    rw [proj_apply, Finset.sum_mul, im_sum] at he
    simpa only [s, mul_assoc, mul_im, intCast_re, intCast_im, zero_mul, add_zero] using he
  obtain ⟨k, l, hk, hl, hkl⟩ := transverse_pair a s hz hi hj hsi hsj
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
  exact normal_of_transverse hw ha hi (by simpa using hj : a j < 0) hsi hsj

private theorem parallel_positive {a : Label} (hw : weight a = 0) (ha : a ≠ 0)
    (h : ∀ i, 0 < a i → (dir i * conj (proj a)).im = 0) :
    ∃ i, 0 < a i ∧ ∀ ν : ℂ, 0 < (proj a * star ν).re →
      0 < (dir i * star ν).re ∧ (dir i * star ν).re < (proj a * star ν).re := by
  have hp : proj a ≠ 0 := fun he ↦ ha (eq_of_weight_proj (by simpa using hw) (by simpa using he))
  obtain ⟨i, hi⟩ := positive_coord hw ha
  obtain ⟨j, hj⟩ := positive_coord (a := -a) (by simp [hw]) (neg_ne_zero.mpr ha)
  change 0 < -a j at hj
  have hji : j ≠ i := by rintro rfl; omega
  have hsole (k) (hk : 0 < a k) : k = i := by
    by_contra hne
    exact one_transverse hp hne (h k hk) (h i hi)
  have hm : 2 ≤ a i := by
    by_contra! hm
    let b := a - (basis i - basis j)
    have hb : weight b = 0 := by simp [b, hw]
    have hb' : b = 0 := by
      by_contra hn
      obtain ⟨k, hk⟩ := positive_coord hb hn
      simp only [b, Pi.sub_apply, basis_apply] at hk
      by_cases hki : k = i
      · subst k; simp [Ne.symm hji] at hk; omega
      have hn' : a k ≤ 0 := le_of_not_gt fun h' ↦ hki (hsole k h')
      by_cases hkj : k = j
      · subst k; simp [hji] at hk; omega
      simp [hki, hkj] at hk
      omega
    have hzero := h i hi
    rw [sub_eq_zero.mp hb', map_sub, proj_basis, proj_basis, map_sub, mul_sub, mul_conj,
      sub_im, ofReal_im, dir_mul_conj_dir] at hzero
    obtain ⟨hl, hu⟩ := dir_bounds (Ne.symm hji)
    have hsq := Complex.sq_norm (dir (i - j))
    rw [norm_dir, normSq_apply] at hsq
    nlinarith
  let t := (proj a * conj (dir i)).re
  have ht : 1 < t := by
    have hm' : (2 : ℝ) ≤ a i := by exact_mod_cast hm
    unfold t
    linarith [sole_positive hw hi hsole]
  have he : proj a = (t : ℂ) * dir i := by
    have he' : (t : ℂ) = proj a * conj (dir i) := by
      apply Complex.ext
      · exact ofReal_re _
      rw [ofReal_im, mul_comm, ← starRingEnd_self_apply (proj a), ← map_mul, conj_im]
      rw [h i hi, neg_zero]
    rw [he', mul_assoc, mul_comm (conj (dir i)), mul_conj', norm_dir]
    simp
  refine ⟨i, hi, fun ν hν ↦ ?_⟩
  have hm (z : ℂ) : ((t : ℂ) * z).re = t * z.re := by simp
  simp only [he, mul_assoc, hm] at hν ⊢
  have hpos := pos_of_mul_pos_right hν (by linarith : 0 ≤ t)
  exact ⟨hpos, lt_mul_of_one_lt_left hpos ht⟩

private theorem tilt_one {p x : ℂ} (hp : p ≠ 0) (hx : (x * conj p).im ≠ 0) :
    ∃ ν : ℂ, 0 < (p * star ν).re ∧ (x * star ν).re < 0 := by
  have hu (z : ℂ) : (z * star (I * p)).re = (z * conj p).im := by simp; ring
  have hz : (p * star (I * p)).re = 0 := by rw [hu, mul_conj, ofReal_im]
  obtain ⟨u, hpu, hxu⟩ : ∃ u : ℂ, (p * star u).re = 0 ∧ (x * star u).re < 0 := by
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨_, hz, by rw [hu]; exact h⟩
    exact ⟨-(I * p), by rw [star_neg, mul_neg, neg_re, hz, neg_zero],
      by rw [star_neg, mul_neg, neg_re, hu]; exact neg_lt_zero.mpr h⟩
  obtain ⟨ν, hn, ht, _⟩ := tilt hp hpu hxu hxu
  exact ⟨ν, hn, ht⟩

/-- Every nonzero weight-zero displacement admits a normal scoring the first
positive direction below the terminal displacement and the final negative
coordinate direction below zero. -/
theorem exists_terminal_normal (a : Label) (hw : weight a = 0) (ha : a ≠ 0) :
    ∃ ν : ℂ, 0 < (proj a * star ν).re ∧ ∃ i j, 0 < a i ∧ a j < 0 ∧
      (dir i * star ν).re < (proj a * star ν).re ∧ (dir j * star ν).re < 0 := by
  have hp : proj a ≠ 0 := fun he ↦ ha (eq_of_weight_proj (by simpa using hw) (by simpa using he))
  have hn : weight (-a) = 0 := by simp [hw]
  have hne := neg_ne_zero.mpr ha
  by_cases hi : ∃ i, 0 < a i ∧ (dir i * conj (proj a)).im ≠ 0
  · obtain ⟨i, hi, hsi⟩ := hi
    by_cases hj : ∃ j, a j < 0 ∧ (dir j * conj (proj a)).im ≠ 0
    · obtain ⟨j, hj, hsj⟩ := hj
      obtain ⟨ν, hν, k, l, hk, hl, hu, hv⟩ := normal_of_transverse hw ha hi hj hsi hsj
      exact ⟨ν, hν, k, l, hk, hl, hu.trans hν, hv⟩
    push Not at hj
    obtain ⟨j, hj', hpar⟩ := parallel_positive hn hne (fun k hk ↦ by
      rw [map_neg, map_neg, mul_neg, neg_im, hj k (by simpa using hk), neg_zero])
    obtain ⟨ν, hν, ht⟩ := tilt_one hp hsi
    have hs := (hpar (-ν) (by rw [map_neg, star_neg, neg_mul_neg]; exact hν)).1
    rw [star_neg, mul_neg, neg_re, Left.neg_pos_iff] at hs
    exact ⟨ν, hν, i, j, hi, by simpa using hj', ht.trans hν, hs⟩
  push Not at hi
  obtain ⟨i, hi', hpar⟩ := parallel_positive hw ha hi
  obtain ⟨j, hj⟩ := positive_coord hn hne
  change 0 < -a j at hj
  have hne' : i ≠ j := by rintro rfl; omega
  obtain ⟨ν, hν, ht⟩ := tilt_one hp (one_transverse hp hne' (hi i hi'))
  exact ⟨ν, hν, i, j, hi', by omega, (hpar ν hν).2, ht⟩

end TDCSG.Five
