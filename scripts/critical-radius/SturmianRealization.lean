/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.SturmianRealizationCost

/-!
# Tests for mechanical disk words

Run `lake env lean scripts/critical-radius/SturmianRealization.lean`.
-/

open TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.Sturmian
open TDCSG.Suspension TDCSG.Continuation TDCSG.Physics.Fibonacci

namespace SturmianRealizationChecks

example : ∃ r w z, Tracks 5 r w (record 0) z :=
  (tracks_record_iff (by decide) ⟨le_rfl, zero_lt_one⟩).mpr (by decide)

example : ¬ ∃ r w z, Tracks 7 r w (record alpha) z := by
  rw [tracks_record_iff (by decide) ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2⟩]
  decide

-- A genuine denominator. The same pair works for every phase at equality.
example : ∃ (h : ℂ) (w : Bool → List Letter), h ≠ 0 ∧ ∀ x,
    Tracks 10 (cost 10 w h) w (bit (alpha / 2) x) (site h (alpha / 2) x) ∧
    (∀ i b, WordValid 10 (cost 10 w h) (w b) (site h (alpha / 2) x i)
      (site h (alpha / 2) x i)) := by
  have hi : Irrational (alpha / 2) := by
    simpa using alpha_irrational.div_natCast (show (2 : ℕ) ≠ 0 by decide)
  have hm : ((alpha / 2 : ℝ) : ℂ) ∈ cyclotomicField 10 := by
    push_cast
    exact div_mem ((alpha_mem_iff (by decide)).mpr (by decide)) (by norm_num)
  obtain ⟨h, w, hh, H⟩ := (realization_iff (n := 10) (by decide) hi
    (by linarith [alpha_mem_Ioo.1]) (by linarith [alpha_mem_Ioo.2])).mp hm
  exact ⟨h, w, hh, fun x ↦ ⟨(H _ le_rfl x).2.2, (H _ le_rfl x).1⟩⟩

-- The first bit on the switching seam selects the second word.
example : bit alpha (1 - alpha) 0 = true := by
  rw [bit_eq_true alpha_mem_Ioo.1 alpha_mem_Ioo.2]
  simp only [Nat.cast_zero, zero_mul, add_zero, Int.fract_eq_self.mpr
    ⟨sub_nonneg.mpr alpha_mem_Ioo.2.le, sub_lt_self _ alpha_mem_Ioo.1⟩]
  exact le_rfl

-- The first word must still be legal at the seam for any one infinite track.
example {r x : ℝ} (hr : 0 ≤ r) (w : Bool → List Letter) (z : ℕ → ℂ)
    (H : Tracks 5 r w (bit alpha x) z) :
    ∃ y, WordValid 5 r (w false) y y ∧ WordValid 5 r (w true) y y := by
  obtain ⟨c, h, -, -, hc, -⟩ := (tracks_iff_selectedCost (by decide) alpha_irrational
    alpha_mem_Ioo.1 alpha_mem_Ioo.2 hr w z).mp H
  simp only [selectedCost, max_le_iff, wordCost_le_iff hr] at hc
  exact ⟨_, hc.1.2, hc.2.1⟩

-- Arbitrary phase change, same radius and same two words.
example {r x : ℝ} (hr : 0 ≤ r) (w : Bool → List Letter) (z : ℕ → ℂ)
    (H : Tracks 5 r w (bit alpha x) z) : ∃ t, Tracks 5 r w (bit alpha (-1 / 3)) t :=
  H.rephase (by decide) alpha_irrational alpha_mem_Ioo.1 alpha_mem_Ioo.2 hr _

#print axioms spell_shift
#print axioms spell_pair
#print axioms site_injective
#print axioms site_step
#print axioms cost_nonneg
#print axioms cost_le_iff
#print axioms realization_iff
#print axioms tracks_iff
#print axioms tracks_record_iff
#print axioms bit_eq_true
#print axioms selectedCost_le_iff
#print axioms tracks_iff_selectedCost
#print axioms Tracks.rephase

end SturmianRealizationChecks
