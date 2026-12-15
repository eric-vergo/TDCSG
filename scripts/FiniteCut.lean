/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.FiniteCut

/-! # Replay the finite-cut bounds and the distinction between a supremum and a maximum -/

open Set TDCSG TDCSG.Walls TDCSG.Walls.FiniteCut TDCSG.CriticalRadius
open TDCSG.Continuation TDCSG.Supercritical
open scoped ENNReal

namespace FiniteCutCheck

private theorem five_nonempty : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩

/-- Exact values at the proposed endpoints on the two sides of the tenfold jump. -/
theorem ten_jump :
    Certified 10 (5 / 3) 10 ∧ ¬ Certified 10 (5 / 3) 9 ∧
      Certified 10 2 1 ∧ ¬ Certified 10 2 0 := by
  have hu : overlapSuperRadius 10 10 < 5 / 3 := by
    rw [overlapSuperRadius_ten, Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have ht : overlapSuperRadius 10 10 < 2 := hu.trans (by norm_num)
  rw [certified_ten_iff hu, certified_ten_iff hu, certified_ten_iff ht, certified_ten_iff ht]
  norm_num

/-- At the contact itself one word is enough, and a seven-site barrier is impossible. -/
theorem necklace :
    Certified 5 (necklaceRadius 5) 8 ∧ ¬ Certified 5 (necklaceRadius 5) 7 ∧
      Certified 5 (necklaceRadius 5 + 1) 1 := by
  refine ⟨certified_five_iff.mpr le_rfl, mt certified_five_iff.mp (by decide),
    certified_of_superRadius_lt five_admissible ?_⟩
  rw [superRadius_five_eq_necklaceRadius]
  exact lt_add_one _

/-- The same pair defeats every fixed site budget at some smaller positive radius. -/
theorem critical_unbounded :
    let r := criticalRadius 5
    ∃ x y : ℂ, (∃ w, (disks 5).run w x = y ∧ (disks 5).price w x = r) ∧
      ∀ N, ∃ s : ℝ, 0 < s ∧ s < r ∧ (Fence 5 s x y ∨ Fence 5 s y x) ∧
        ¬ Within 5 s x y N ∧ ¬ Within 5 s y x N := by
  obtain ⟨x, _, y, _, _, hw, _, h⟩ := critical_split
  have hr := zero_lt_one.trans_le (one_le_criticalRadius five_nonempty)
  have hf := mt (either_iff_uniform (n := 5) (x := x) (y := y) (by decide) hr).mpr
    (mt (h _ hr).mp (lt_irrefl _))
  push Not at hf
  refine ⟨x, y, hw, fun N ↦ ?_⟩
  obtain ⟨s, hs, hs', hx, hy⟩ := hf N
  exact ⟨s, hs, hs', (h s hs).mpr hs', hx, hy⟩

/-- Forty sites suffice at the unperturbed pin. Reversing the root cannot save a site. -/
theorem pin :
    Within 5 PinGerm.R PinGerm.y 0 40 ∧ ¬ Within 5 PinGerm.R PinGerm.y 0 39 ∧
      ¬ Fence 5 PinGerm.R 0 PinGerm.y ∧
      (⨆ r : ℝ, ⨆ _ : Fence 5 r 0 PinGerm.y, ENNReal.ofReal r) <
        (disks 5).endpoint 0 PinGerm.y := by
  have hp := pin_budget (h := 0) (by norm_num)
  simp only [mul_zero, add_zero, PinGerm.norm_v, norm_zero] at hp
  obtain ⟨he, hb, hr, hn, hc⟩ := hp
  rw [he]
  exact ⟨(hc _).mpr le_rfl, mt (hc _).mp (by decide), hn, hb.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith [PinGerm.R_bounds.1])).mpr hr)⟩

/-- At a missed endpoint the two closed components are infinite at the infimum.
Every larger radius has a single infinite orbit through the pair. -/
theorem missed {n : ℕ} (hn : n ≠ 0) {x y : ℂ} {r : ℝ} (hr : 0 < r)
    (he : (disks n).endpoint x y = ENNReal.ofReal r) (hy : y ∉ orbit n n r r x) :
    (orbit n n r r x).Infinite ∧ (orbit n n r r y).Infinite ∧
      ∀ s > r, (orbit n n s s x).Infinite ∧ orbit n n s s x = orbit n n s s y := by
  have h := (endpoint_le_iff hn hr.le).mp he.le
  obtain ⟨hx, hy'⟩ := infinite_both_of_missed hn h hy
  exact ⟨hx, hy', fun s hs ↦ ⟨hx.mono (orbit_mono n n hs.le hs.le x),
    (orbit_eq_of_mem (h s hs)).symm⟩⟩

/-- The two tests for universal fivefold exactness have different quantifiers. -/
theorem rational_iff_approach :
    (∀ w : List Letter, ∀ a b : ℚ, let z : ℂ := a + b * Complex.I
      let t := globalWord 5 w z
      ¬ IsIntegral ℤ ((5 : ℂ) * (z + 1) / 2) →
        (⨆ s : ℝ, ⨆ _ : Fence 5 s z t ∨ Fence 5 s t z, ENNReal.ofReal s) =
          (disks 5).endpoint z t) ↔
    ∀ x : ℂ, ∀ r s : ℝ, r < s → (orbit 5 5 r r x).Infinite →
      0 ∈ closure (strictOrbit 5 s x) := by
  simpa using (exact_iff_rational five_nonempty).symm.trans exact_five_iff

example (x : ℂ) : ¬ Fence 5 0 x x := by
  rintro ⟨K, hK⟩
  exact hK.target hK.source

example (x : ℂ) :
    (⨆ r : ℝ, ⨆ _ : Fence 5 r x x ∨ Fence 5 r x x, ENNReal.ofReal r) = 0 := by
  rw [iSup_either five_nonempty]
  simp

#print axioms iSup_fence
#print axioms iSup_either
#print axioms gap_iff
#print axioms either_iff_uniform
#print axioms infinite_both_of_missed
#print axioms gap_neighborhood
#print axioms exact_iff_rational
#print axioms exact_five_iff
#print axioms word_ten
#print axioms certified_ten_iff
#print axioms order_le_of_certified
#print axioms certified_five_iff
#print axioms critical_split
#print axioms pin_budget
#print axioms ten_jump
#print axioms necklace
#print axioms critical_unbounded
#print axioms pin
#print axioms missed
#print axioms rational_iff_approach

end FiniteCutCheck
