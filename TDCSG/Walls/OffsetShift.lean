/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ObserverOffset
public import TDCSG.Walls.Decagon

/-!
# The alternating window as a one-sided shift

Every tight subset inequality has strictly positive real derivative precisely
when its index set contains zero. Thus one infinitesimal shift decides all ties.
-/

@[expose] public section

open Filter Topology Complex
open scoped goldenRatio ComplexConjugate Real

namespace TDCSG.Five.Label

private noncomputable def term (z : ℂ) (j : Fin 5) : ℝ :=
  2 / √5 * (z * conj (dir (j + j))).re

private noncomputable def slice (z : ℂ) (s : Finset (Fin 5)) : ℝ :=
  ∑ j ∈ s, term z j

private def doubleIndex : Fin 5 ≃ Fin 5 :=
  ⟨fun i ↦ i + i, fun i ↦ i + i + i, by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

private theorem sum_term (z : ℂ) : ∑ j, term z j = 0 := by
  have h : ∑ i, dir i = 0 := by
    rw [Fin.sum_univ_five, dir_zero, show dir 1 = zeta by simp [dir]]
    exact one_add_zeta_add
  unfold term
  rw [← Finset.mul_sum, ← re_sum, ← Finset.mul_sum, ← map_sum,
    show ∑ j, dir (j + j) = ∑ i, dir i from Equiv.sum_comp doubleIndex dir,
    h, map_zero, mul_zero, zero_re, mul_zero]

private theorem slice_compl (z : ℂ) (s : Finset (Fin 5)) : slice z sᶜ = -slice z s :=
  eq_neg_of_add_eq_zero_left ((Finset.sum_compl_add_sum s (term z)).trans (sum_term z))

private theorem abs_sum (z : ℂ) : internalGauge z = ∑ j, |term z j| := by
  unfold internalGauge term
  simp_rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / √5)]
  rw [← Finset.mul_sum, Equiv.sum_comp doubleIndex
    (fun i ↦ |(z * conj (dir i)).re|) |>.symm]
  rfl

private theorem gauge_iff_slices (z : ℂ) (r : ℝ) :
    internalGauge z ≤ 2 * r ↔ ∀ s, slice z s ≤ r := by
  rw [abs_sum]
  constructor
  · intro h s
    have ht := add_le_add (Finset.abs_sum_le_sum_abs (term z) s)
      (Finset.abs_sum_le_sum_abs (term z) sᶜ)
    rw [Finset.sum_add_sum_compl] at ht
    change |slice z s| + |slice z sᶜ| ≤ _ at ht
    rw [slice_compl, abs_neg] at ht
    linarith [le_abs_self (slice z s)]
  · intro h
    have hs := h (Finset.univ.filter (fun i ↦ 0 ≤ term z i))
    unfold slice at hs
    rw [Finset.sum_filter] at hs
    have he : 2 * (∑ i, if 0 ≤ term z i then term z i else 0) = ∑ i, |term z i| := by
      rw [Finset.mul_sum, ← show (∑ i, |term z i|) + ∑ i, term z i = ∑ i, |term z i|
        by rw [sum_term, add_zero], ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rw [abs_of_nonneg hi, two_mul]
      · rw [abs_of_neg (lt_of_not_ge hi)]; ring
    linarith

private theorem term_bound {z : ℂ} (hz : internalGauge z ≤ 2 * (2 + (φ - 1)))
    (i : Fin 5) : |term z i| ≤ φ := by
  unfold term
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / √5)]
  refine (mul_le_mul_of_nonneg_left (internalGauge_le_budget_iff.mp hz (i + i))
    (by positivity : 0 ≤ 2 / √5)).trans_eq ?_
  field_simp

private theorem pair_term (z : ℂ) : term z 2 + term z 3 = (φ - 1) * term z 0 := by
  have h : dir (2 + 2) + dir (3 + 3) = ((φ - 1 : ℝ) : ℂ) := by
    rw [ofReal_sub, ofReal_one, add_comm, show dir (3 + 3) = zeta by
      change zeta ^ 1 = zeta; rw [pow_one]]
    exact zeta_add_zeta_pow_four
  unfold term
  rw [← mul_add, ← add_re, ← mul_add, ← map_add, h, conj_ofReal, zero_add, dir_zero,
    map_one, mul_one, mul_re, ofReal_re, ofReal_im]
  ring

private theorem tight_negative {z : ℂ} (hz : internalGauge z ≤ 2 * (2 + (φ - 1)))
    {s : Finset (Fin 5)} (hs : 0 ∉ s) (he : |slice z s| = 2 + (φ - 1)) :
    slice 1 s < 0 := by
  have h14 : 1 ∈ s ∨ 4 ∈ s := by
    by_contra! h
    have hb : |slice z s| ≤ φ := by
      have hcases : s = ∅ ∨ s = {2} ∨ s = {3} ∨ s = {2, 3} := by
        by_cases h2 : 2 ∈ s <;> by_cases h3 : 3 ∈ s
        · right; right; right; ext i; fin_cases i <;> simp_all
        · right; left; ext i; fin_cases i <;> simp_all
        · right; right; left; ext i; fin_cases i <;> simp_all
        · left; ext i; fin_cases i <;> simp_all
      unfold slice
      rcases hcases with rfl | rfl | rfl | rfl
      · simpa using Real.goldenRatio_pos.le
      · simpa using term_bound hz 2
      · simpa using term_bound hz 3
      · rw [Finset.sum_pair (by decide : (2 : Fin 5) ≠ 3), pair_term, abs_mul,
          abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [Real.goldenRatio_lt_two])).trans
          (term_bound hz 0)
    linarith
  unfold slice term
  rw [← Finset.mul_sum]
  apply mul_neg_of_pos_of_neg (by positivity)
  rw [← Finset.univ_inter s, ← Finset.sum_ite_mem, Fin.sum_univ_five]
  simp only [one_mul, conj_re, hs, ite_false,
    show dir (1 + 1) = zeta ^ 2 by rfl, show dir (2 + 2) = zeta ^ 4 by rfl,
    show dir (3 + 3) = zeta by change zeta ^ 1 = zeta; rw [pow_one],
    show dir (4 + 4) = zeta ^ 3 by rfl, re_zeta, re_zeta_sq, re_zeta_pow_three, re_zeta_pow_four]
  rcases h14 with h | h <;> rw [ite_eq_left h] <;> split_ifs <;>
    linarith [Real.goldenRatio_lt_two, Real.one_lt_goldenRatio]

private theorem shift_slice (z : ℂ) (s : Finset (Fin 5)) (k : ℕ) (ε : ℝ) :
    slice (z + (-1 : ℂ) ^ k * ε) s = slice z s + ε * ((-1 : ℝ) ^ k * slice 1 s) := by
  unfold slice
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold term
  rw [show (-1 : ℂ) ^ k * ε = (((-1 : ℝ) ^ k * ε : ℝ) : ℂ) by push_cast; rfl,
    add_mul, add_re, one_mul]
  simp only [mul_re, ofReal_re, ofReal_im]
  ring

private theorem residual_eq_slice {a : Label} (ha : weight a = 0) (s : Finset (Fin 5)) :
    residualSum a s = slice (internal a) s := by
  unfold residualSum slice
  exact Finset.sum_congr rfl fun i _ ↦ golden_residual_eq ha i

private theorem affine_eventually (x y r : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε * y ≤ r ↔ x < r ∨ (x = r ∧ y ≤ 0) := by
  have ht : Tendsto (fun ε : ℝ ↦ x + ε * y) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const y).const_add x
  rcases lt_trichotomy x r with h | rfl | h
  · filter_upwards [ht.eventually (gt_mem_nhds h)] with ε he
    exact iff_of_true (le_of_lt he) (Or.inl h)
  · filter_upwards [self_mem_nhdsWithin] with ε he
    have hp : 0 < ε := he
    simp only [add_le_iff_nonpos_right, lt_self_iff_false, false_or, true_and]
    simpa using (show ε * y ≤ ε * 0 ↔ y ≤ 0 from mul_le_mul_iff_right₀ hp)
  · filter_upwards [ht.eventually (lt_mem_nhds h)] with ε he
    exact iff_of_false (not_le.mpr he) (by rcases · with hh | ⟨hh, _⟩ <;> linarith)

private theorem tight_sign {z : ℂ} (hz : internalGauge z ≤ 2 * (2 + (φ - 1)))
    {s : Finset (Fin 5)} (he : slice z s = 2 + (φ - 1)) (k : ℕ) :
    (-1 : ℝ) ^ k * slice 1 s ≤ 0 ↔ (0 ∈ s ↔ Odd k) := by
  have hu : |slice z s| = 2 + (φ - 1) := by
    rw [he, abs_of_pos (by linarith [Real.one_lt_goldenRatio])]
  by_cases hs : 0 ∈ s
  · have hp := tight_negative hz (s := sᶜ) (by simpa) (by rw [slice_compl, abs_neg, hu])
    rw [slice_compl, neg_lt_zero] at hp
    rcases Nat.even_or_odd k with h | h
    · simp [hs, h.neg_one_pow, ← Nat.not_even_iff_odd, h, hp.not_ge]
    · simp [hs, h.neg_one_pow, h, hp.le]
  · have hn := tight_negative hz hs hu
    rcases Nat.even_or_odd k with h | h
    · simp [hs, h.neg_one_pow, ← Nat.not_even_iff_odd, h, hn.le]
    · simp [hs, h.neg_one_pow, h, hn.not_ge]

/-- The infinitesimal real shift alternates sign with the parity of the stage. -/
theorem eventually_offsetWindow_iff_shift (k : ℕ) {a : Label} (ha : weight a = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, OffsetWindow k a ↔
      internalGauge (internal a + (-1 : ℂ) ^ k * ε) ≤ 2 * (2 + (φ - 1)) := by
  let z := internal a
  let r := 2 + (φ - 1)
  have hh : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s : Finset (Fin 5),
      slice (z + (-1 : ℂ) ^ k * ε) s ≤ r ↔
      slice z s < r ∨ (slice z s = r ∧ (-1 : ℝ) ^ k * slice 1 s ≤ 0) := by
    apply eventually_all.mpr
    intro s
    simp_rw [shift_slice]
    exact affine_eventually _ _ _
  filter_upwards [hh] with ε hε
  rw [gauge_iff_slices, forall_congr' hε, OffsetWindow]
  simp_rw [residual_eq_slice ha]
  by_cases hz : internalGauge z ≤ 2 * (2 + (φ - 1))
  · exact forall_congr' fun s ↦ or_congr_right
      (and_congr_right fun he ↦ (tight_sign hz he k).symm)
  · rw [gauge_iff_slices] at hz
    push Not at hz
    obtain ⟨s, hs⟩ := hz
    exact iff_of_false (fun h ↦ hs.not_ge ((h s).elim LT.lt.le (fun he ↦ he.1.le)))
      (fun h ↦ hs.not_ge ((h s).elim LT.lt.le (fun he ↦ he.1.le)))

end TDCSG.Five.Label

end
