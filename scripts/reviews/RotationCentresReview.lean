/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG
import Mathlib.Algebra.Order.Floor.BigOperators

/-!
# Independent checks of rotation centres and phase data

Run with `lake env lean scripts/reviews/RotationCentresReview.lean`.
-/

namespace RotationCentresReview

open Set Metric TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.RotationCentres
open TDCSG.CriticalRadius.Sturmian TDCSG.Continuation TDCSG.Family

local notation "B" => (1.623576155884372 : ℝ)
local notation "ζ₇" => Letter.factor 7 Letter.a

/-- The first bit at a registered phase tests the slope against the corresponding cut. -/
theorem first_bit_iff {a b : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ioo 0 1) :
    bit a (1 - b) 0 = true ↔ b ≤ a := by
  have hphase : ⌊1 - b⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
  simp only [bit, Nat.zero_add, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero,
    hphase, sub_zero, decide_eq_true_eq, Int.floor_eq_iff, Int.cast_one]
  constructor
  · intro h
    linarith [h.1]
  · intro h
    exact ⟨by linarith, by linarith [ha.2, hb.1]⟩

/-- Every ordered pair of distinct admissible slopes has an explicit separating phase. -/
theorem first_bit_separates {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    bit a (1 - b) 0 = false ∧ bit b (1 - b) 0 = true := by
  have hb' : b ∈ Ioo 0 1 := ⟨ha.trans_lt hab, hb⟩
  exact ⟨Bool.eq_false_iff.mpr (mt (first_bit_iff ⟨ha, hab.trans hb⟩ hb').mp hab.not_ge),
    (first_bit_iff ⟨hb'.1.le, hb⟩ hb').mpr le_rfl⟩

/-- For a fixed horizon the cumulative increment is a finite sum of registered first bits. -/
theorem first_bits_sum {a : ℝ} (ha : a ∈ Ico 0 1) (x : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((bit a ((x + j) / n) 0).toNat : ℤ)) =
      ⌊x + (n : ℝ) * a⌋ - ⌊x⌋ := by
  by_cases hn : n = 0
  · simp [hn]
  have first (y : ℝ) : ((bit a y 0).toNat : ℤ) = ⌊y + a⌋ - ⌊y⌋ := by
    have hlo := Int.floor_mono (show y ≤ y + a by linarith [ha.1])
    have hhi := Int.floor_mono (show y + a ≤ y + 1 by linarith [ha.2])
    rw [Int.floor_add_one] at hhi
    simp only [bit, Nat.zero_add, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
    by_cases h : ⌊y + a⌋ - ⌊y⌋ = 1
    · simp [h]
    · simp [show ⌊y + a⌋ - ⌊y⌋ = 0 by omega]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp_rw [first, add_div, add_right_comm (x / (n : ℝ)) _ a, Finset.sum_sub_distrib]
  rw [Int.sum_floor_add_div, Int.sum_floor_add_div]
  congr 2 <;> field_simp

/-- A pair of executing words determines the slope even with independently chosen bases,
phases and radii. -/
theorem same_words_same_slope {n : ℕ} (hn : n ≠ 0) {r s a b x y : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : Irrational a) (hb : Irrational b)
    (ha' : a ∈ Ioo 0 1) (hb' : b ∈ Ioo 0 1) {w : Bool → List Letter} {z t : ℕ → ℂ}
    (h : Tracks n r w (bit a x) z) (h' : Tracks n s w (bit b y) t) : a = b := by
  obtain ⟨_, d, hd, hw, -, -⟩ := (tracks_iff_selectedCost hn ha ha'.1 ha'.2 hr w z).mp h
  obtain ⟨_, e, -, hw', -, -⟩ := (tracks_iff_selectedCost hn hb hb'.1 hb'.2 hs w t).mp h'
  have recover {a : ℝ} {d : ℂ}
      (h : ∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • d) :
      globalWord n (w false) 0 - globalWord n (w true) 0 = d := by
    rw [h false 0, h true 0]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ← sub_smul, sub_sub_cancel, one_smul]
  have he : d = e := (recover hw).symm.trans (recover hw')
  have hmul : (a : ℂ) * d = (b : ℂ) * d := by
    simpa [Complex.real_smul, ← he] using (hw false 0).symm.trans (hw' false 0)
  exact_mod_cast mul_right_cancel₀ hd hmul

/-- The origin can be a limit of centres without being a nonidentity centre at any radius. -/
theorem no_nontrivial_centre_zero {n : ℕ} (hn : Odd n) {r : ℝ} {u : ℂ} (hu : u ≠ 1) :
    (0 : ℂ) ∉ sites n r u := by
  have hn₀ : n ≠ 0 := fun h ↦ hn.not_two_dvd_nat (h ▸ dvd_zero _)
  intro hp
  refine no_collision_zero (r := r) hn ?_
  intro hinj
  have h₁ : (u, 0) ∈ reachableFrames n r 0 := by
    change ReachableFrame n r 0 (u, 0)
    simpa using (mem_frameEndpoints_iff_reachableFrame hn₀).mp
      (show (0 : ℂ) ∈ frameEndpoints n r 0 u from hp)
  have h₂ : ((1, 0) : ℂ × ℂ) ∈ reachableFrames n r 0 := ReachableFrame.one
  exact hu (congrArg Prod.fst (hinj h₁ h₂ (by simp)))

/-- A concrete phase is approximate at the certificate endpoint and fails to be exact. -/
theorem approximate_not_exact : HasApproximateSpinReturn 7 B 0 ζ₇ ∧
    ¬ ∃ G ∈ spinLiftGroup 7 B, G.1 0 = 0 ∧ spinLiftPhase G 0 = ζ₇ := by
  have hroot := isPrimitiveRoot_factor (by decide : 7 ≠ 0)
  have he := seven_spin_iff (z := ζ₇) (le_refl B)
  refine ⟨he.1.mpr ?_, fun h ↦ ?_⟩
  · rw [show 14 = 7 * 2 by decide, pow_mul, hroot.pow_eq_one, one_pow]
  · have hsq := sq_eq_one_iff.mpr (he.2.mp h)
    exact (by decide : ¬7 ∣ 2) ((hroot.pow_eq_one_iff_dvd 2).mp hsq)

/-- Distinct exact lifts can have the same phase at the origin. -/
theorem distinct_exact_negative_lifts :
    ∃ G ∈ spinLiftGroup 7 B, ∃ H ∈ spinLiftGroup 7 B,
      G ≠ H ∧ G.1 0 = 0 ∧ H.1 0 = 0 ∧ spinLiftPhase G 0 = -1 ∧ spinLiftPhase H 0 = -1 := by
  classical
  have mem_lift {c : ℂ} (hc : c = leftCenter ∨ c = rightCenter) :
      (1, signPerm (closedBall c B)) ∈ spinLiftGroup 7 B := by
    have hgen : spinLiftGenerator 7 B c ∈ spinLiftGroup 7 B := by
      apply Subgroup.subset_closure
      rcases hc with rfl | rfl <;> simp
    rw [← spinLiftGenerator_pow (by decide : 7 ≠ 0) (by norm_num : 0 < B)]
    exact (spinLiftGroup 7 B).pow_mem hgen 7
  have hl : (0 : ℂ) ∈ closedBall leftCenter B := by norm_num [mem_closedBall, leftCenter]
  have hr : (0 : ℂ) ∈ closedBall rightCenter B := by norm_num [mem_closedBall, rightCenter]
  refine ⟨_, mem_lift (Or.inl rfl), _, mem_lift (Or.inr rfl), ?_, rfl, rfl, ?_, ?_⟩
  · intro h
    have he := signPerm_injective (congrArg Prod.snd h)
    have hmem : leftCenter ∈ closedBall rightCenter B := he ▸ mem_closedBall_self (by norm_num)
    norm_num [mem_closedBall, leftCenter, rightCenter, dist_eq_norm, ← neg_add'] at hmem
  · simp [spinLiftPhase, hl]
  · simp [spinLiftPhase, hr]

/-- At order three a genuine pair of legal words gives a price, while every orbit is finite. -/
theorem order_three_price_without_infinite_orbit :
    22 ∈ wordPrices 3 (Letter.factor 3 .a) 11 ∧
      orbitRadii 3 (Letter.factor 3 .a) = ∅ := by
  constructor
  · refine ⟨leftCenter, rightCenter, [.a], [.b], ?_, ?_, ?_, ?_⟩
    · norm_num [leftCenter, rightCenter]
    · intro z
      simp [globalWord, Letter.glob, Letter.center, add_comm]
    · intro z
      simp [globalWord, Letter.glob, Letter.center, Letter.factor, add_comm]
    · simp only [wordCost_cons, Letter.center, dist_self, wordCost_nil, max_self]
      norm_num [leftCenter, rightCenter, dist_eq_norm, ← neg_add']
  · apply eq_empty_iff_forall_notMem.mpr
    rintro s ⟨p, -, hp⟩
    exact (finite_GG (n₁ := 3) (n₂ := 3) (by decide) s s).not_infinite
      (infinite_GG_of_infinite_orbit hp)

/-- Every qualifying word price leaves positive slack above the first infinite-orbit radius. -/
theorem critical_lt_wordPrice {n : ℕ} {u : ℂ} {c t : ℝ} (hn : n ≠ 0) (hu : u ^ 12 ≠ 1)
    (hc : 11 ≤ c) (ht : t ∈ wordPrices n u c) : criticalRadius n < t := by
  obtain ⟨s, ⟨p, -, hp⟩, hs⟩ := cheaper_orbit hn hu hc (wordPrices_subset ht)
  exact (criticalRadius_le (infinite_GG_of_infinite_orbit hp)).trans_lt hs

end RotationCentresReview

#print axioms RotationCentresReview.first_bit_iff
#print axioms RotationCentresReview.first_bit_separates
#print axioms RotationCentresReview.first_bits_sum
#print axioms RotationCentresReview.same_words_same_slope
#print axioms RotationCentresReview.no_nontrivial_centre_zero
#print axioms RotationCentresReview.approximate_not_exact
#print axioms RotationCentresReview.distinct_exact_negative_lifts
#print axioms RotationCentresReview.order_three_price_without_infinite_orbit
#print axioms RotationCentresReview.critical_lt_wordPrice
#print axioms TDCSG.CriticalRadius.RotationCentres.no_collision_zero
#print axioms TDCSG.CriticalRadius.RotationCentres.exact_spin_zero_iff
#print axioms TDCSG.CriticalRadius.RotationCentres.scaled_rotations
#print axioms TDCSG.CriticalRadius.RotationCentres.scaled_spin_iff
#print axioms TDCSG.CriticalRadius.RotationCentres.seven_spin_iff
