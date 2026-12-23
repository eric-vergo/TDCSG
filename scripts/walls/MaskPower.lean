/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Checks on weighted masks and translated fivefold charts
-/

open TDCSG TDCSG.Walls TDCSG.Walls.MaskPower TDCSG.Walls.StarModel
open TDCSG.CriticalRadius TDCSG.Supercritical

namespace TDCSG.MaskPowerReview

/-- Opposite signs at the smaller tap give the same sharp constant. -/
theorem unequal_pair {c : ℂ → ℂ} (hc : Summable c) {ε : ℝ}
    (he : (∀ z, ‖2 * c z + c (z - 1)‖ ≤ ε) ∨ (∀ z, ‖2 * c z - c (z - 1)‖ ≤ ε)) (x : ℂ) :
    2 * ‖c x‖ ^ 2 ≤ ε * ∑' z, ‖c z‖ := by
  rcases he with he | he
  · simpa using pair (u := 2) (v := 1) zero_ne_one hc (ε := ε) (fun z ↦ by
      simpa using he z) x
  · simpa using pair (u := 2) (v := -1) zero_ne_one hc (ε := ε) (fun z ↦ by
      simpa [sub_eq_add_neg] using he z) x

/-- One atom attains equality for every smaller tap, with residual exactly two. -/
theorem pair_sharp (v : ℂ) (hv : ‖v‖ ≤ 1) :
    ∃ c : ℂ → ℂ, Summable c ∧ c 0 = 1 ∧ (∑' z, ‖c z‖) = 1 ∧
      (∀ z, ‖2 * c z + v * c (z - 1)‖ ≤ 2) ∧ ‖2 * c 0 + v * c (0 - 1)‖ = 2 := by
  let c (z : ℂ) := if z = 0 then (1 : ℂ) else 0
  refine ⟨c, summable_of_ne_finset_zero (s := {0}) (fun z hz ↦ by simpa [c] using hz),
    by simp [c], ?_, ?_, by norm_num [c]⟩
  · rw [tsum_eq_single 0 (fun z hz ↦ by simp [c, hz])]
    simp [c]
  intro z
  by_cases hz : z = 0
  · norm_num [c, hz]
  simp only [c, ite_eq_right hz, mul_zero, zero_add]
  split
  · rw [mul_one]
    exact hv.trans (by norm_num)
  · simp

/-- A constant line hides from the difference when summability is dropped. -/
theorem hidden_line :
    ¬ Summable (fun _ : ℂ ↦ (1 : ℂ)) ∧
    ∀ z, mask {0, 1} (fun j ↦ 1 - 2 * j) (fun _ ↦ 1) z = 0 := by
  constructor
  · simp [summable_const_iff]
  · intro z
    norm_num [mask, Finset.sum_pair zero_ne_one]

/-- A finite crop with identically zero residual attains the mass threshold. -/
theorem crop_sharp (N : ℕ) :
    ∃ f : ℤ → ℂ, f 0 = 1 ∧ (∀ k ∈ Finset.Ioc (-(N : ℤ)) N, f k - f (k - 1) = 0) ∧
      lineMass f N = (2 * N + 1 : ℝ) * ‖f 0‖ := by
  refine ⟨fun _ ↦ 1, rfl, by simp, ?_⟩
  simp [lineMass]
  ring

/-- Transfer a finite line estimate to a plane with an arbitrary displacement. -/
theorem crop_plane (f : ℂ → ℂ) (x d v : ℂ) {N : ℕ} (hN : 0 < N)
    (he : ∀ k ∈ Finset.Ioc (-(N : ℤ)) N, f (x + k * d) = v * f (x + (k - 1 : ℤ) * d)) :
    (2 * N + 1 : ℝ) * ‖f x‖ ≤ lineMass (fun k ↦ f (x + k * d)) N := by
  simpa only [Int.cast_zero, zero_mul, add_zero] using
    pair_crop_zero (u := 1) (v := -v) (f := fun k ↦ f (x + k * d)) hN one_ne_zero
      (fun k hk ↦ by rw [he k hk, one_mul, neg_mul, add_neg_cancel])

/-- A triple on an arbitrary scale and orientation with no restriction on
the two auxiliary weights. -/
theorem three_taps {d : ℂ} (hd : d ≠ 0) (w c : ℂ → ℂ) (hw : w 0 = 1)
    (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ 1) {ε : ℝ}
    (he : ∀ z, ‖mask {0, d, -d} w c z‖ ≤ ε) (x : ℂ) :
    ‖c x‖ ^ 4 ≤ 32 * ε := by
  have hne : d ≠ -d := fun h ↦ hd (by linear_combination h / 2)
  have h := bound (A := {0, d, -d}) (b := 0) (by simp) hc hm he x
  norm_num [hw, factor, power, hd, hd.symm, hne] at h
  exact h

/-- Already the three-term difference precludes the squared estimate. -/
theorem no_square (K : ℝ) (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
      (∑' z, ‖c z‖) ≤ 1 ∧ (∀ z, ‖c z - 2 * c (z - 1) + c (z - 2)‖ ≤ ε) ∧
      K * ε < ‖c 0‖ ^ 2 := by
  obtain ⟨c, ε, hf, hc, hm, he, h⟩ := lower (n := 2) le_rfl hK
  refine ⟨c, ε, hf, hc, hm, fun z ↦ ?_, h⟩
  have hh : mask (taps 2) (MaskPower.weight 2) c z = c z - 2 * c (z - 1) + c (z - 2) := by
    rw [mask, taps, Finset.sum_image Nat.cast_injective.injOn]
    norm_num [Finset.sum_range_succ, MaskPower.weight, Nat.choose]
    ring
  rw [← hh]
  exact he z

/-- On one fixed two-tap mask no uniform linear estimate is possible. -/
theorem no_linear (K : ℝ) (hK : 0 < K) :
    ∃ (c : ℂ → ℂ) (ε : ℝ), Summable c ∧ (∑' z, ‖c z‖) ≤ 1 ∧
      (∀ z, ‖c z - c (z - 1)‖ ≤ ε) ∧ K * ε < ‖c 0‖ := by
  obtain ⟨c, ε, -, hc, hm, he, h⟩ := lower (n := 1) le_rfl hK
  refine ⟨c, ε, hc, hm, fun z ↦ ?_, by simpa using h⟩
  have hh : mask (taps 1) (MaskPower.weight 1) c z = c z - c (z - 1) := by
    rw [mask, taps, Finset.sum_image Nat.cast_injective.injOn]
    norm_num [Finset.sum_range_succ, MaskPower.weight, sub_eq_add_neg]
  rw [← hh]
  exact he z

/-- Normalizing the largest weight to one preserves the lower obstruction. -/
theorem normalized_lower (n : ℕ) :
    ∃ w : ℂ → ℂ, (∀ a ∈ taps n, 0 < ‖w a‖ ∧ ‖w a‖ ≤ 1) ∧
      (∃ a ∈ taps n, ‖w a‖ = 1) ∧ ∀ p ≤ n, ∀ K : ℝ, 0 < K →
        ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
          (∑' z, ‖c z‖) ≤ 1 ∧ (∀ z, ‖mask (taps n) w c z‖ ≤ ε) ∧ K * ε < ‖c 0‖ ^ p := by
  obtain ⟨-, hz, h₀, hne⟩ := taps_spec n
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (taps n)
    (fun z ↦ ‖MaskPower.weight n z‖) ⟨0, hz⟩
  let b := MaskPower.weight n a
  have hb : 1 ≤ ‖b‖ := by simpa only [h₀, norm_one] using hmax 0 hz
  have hp := zero_lt_one.trans_le hb
  refine ⟨fun z ↦ MaskPower.weight n z / b, ?_, ⟨a, ha, ?_⟩, ?_⟩
  · intro z h
    rw [norm_div]
    exact ⟨div_pos (norm_pos_iff.mpr (hne z h)) hp, (div_le_one hp).mpr (hmax z h)⟩
  · exact (norm_div _ b).trans (div_self hp.ne')
  · intro p hp' K hK
    obtain ⟨c, ε, hfin, hc, hm, he, h⟩ := lower hp' hK
    refine ⟨c, ε, hfin, hc, hm, fun z ↦ ?_, h⟩
    have hh : mask (taps n) (fun j ↦ MaskPower.weight n j / b) c z =
        mask (taps n) (MaskPower.weight n) c z / b := by
      simp only [mask, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hh, norm_div]
    exact (div_le_self (norm_nonneg _) hb).trans (he z)

/-- Dense physical observations with a continuous background, including repeated rows. -/
theorem necklace_slice {r : ℕ → ℝ} {δ c : ℕ → ℂ} (hr : ∀ i, criticalRadius 5 < r i)
    (hc : Summable c) {D : Set ℂ} (hd : Dense D) {g : ℂ → ℂ} (hg : Continuous g)
    {ε : ℝ} (hfit : ∀ p ∈ D, ‖ArcTomography.reading r δ c p - g p‖ ≤ ε)
    {s : ℝ} (hs : necklaceRadius 5 ≤ s) (z : ℂ) :
    ‖ArcTomography.slice r δ c s z‖ ^ 2 ≤ 2 * ε * ∑' i, ‖c i‖ := by
  have h := slice_bound (criticalRadius_five_lt_necklaceRadius.trans_le hs)
    (necklace_cut hs) hr hc le_rfl hd hg hfit z
  norm_num [power, factor] at h
  exact h

/-- At unit mass, occupation error at most 1/200 controls every selected weight by 1/10. -/
theorem chart_tolerance {S : ℕ → Set ℂ} {r : ℕ → ℝ} {x u c : ℕ → ℂ} {j : ℕ → Fin 5}
    (hi : Function.Injective S) (hr : ∀ i, criticalRadius 5 < r i)
    (hx : ∀ i, seedThreshold 5 (x i) ≤ r i)
    (hS : ∀ i, S i = (fun z ↦ z + u i) '' sample (x i) (j i) (r i))
    (hc : Summable c) (hm : (∑' i, ‖c i‖) ≤ 1)
    (hfit : ∀ p : ℂ, ‖∑' i, (S i).indicator (fun _ ↦ c i) p‖ ≤ 1 / 200)
    (i : ℕ) (hs : necklaceRadius 5 ≤ r i) :
    ‖c i‖ ≤ 1 / 10 := by
  nlinarith [necklace_chart hi hr hx hS hc hm hfit i hs]

#print axioms TDCSG.Walls.MaskPower.slice_bound
#print axioms TDCSG.Walls.MaskPower.chart_bound
#print axioms TDCSG.Walls.MaskPower.necklace_cut
#print axioms TDCSG.Walls.MaskPower.necklace_chart
#print axioms TDCSG.Walls.MaskPower.factor_pos
#print axioms TDCSG.Walls.MaskPower.control
#print axioms TDCSG.Walls.MaskPower.bound
#print axioms TDCSG.Walls.MaskPower.cancel
#print axioms TDCSG.Walls.MaskPower.unweighted
#print axioms TDCSG.Walls.MaskPower.taps_spec
#print axioms TDCSG.Walls.MaskPower.lower
#print axioms TDCSG.Walls.MaskPower.pair_telescope
#print axioms TDCSG.Walls.MaskPower.pair_crop
#print axioms TDCSG.Walls.MaskPower.pair_crop_zero
#print axioms TDCSG.Walls.MaskPower.pair
#print axioms TDCSG.Walls.MaskPower.step
#print axioms TDCSG.Walls.MaskPower.wave_norm
#print axioms TDCSG.Walls.MaskPower.wave_add
#print axioms TDCSG.Walls.MaskPower.atom_le
#print axioms TDCSG.Walls.MaskPower.weighted_atom
#print axioms unequal_pair
#print axioms pair_sharp
#print axioms hidden_line
#print axioms crop_sharp
#print axioms crop_plane
#print axioms three_taps
#print axioms no_square
#print axioms no_linear
#print axioms normalized_lower
#print axioms necklace_slice
#print axioms chart_tolerance

end TDCSG.MaskPowerReview
