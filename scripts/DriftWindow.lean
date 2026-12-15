/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Smoothing.DriftWindowSharp

open TDCSG.Smoothing.SlowResonance TDCSG.Smoothing.DriftWindow

example {L : ℕ} : ambiguous (9 / 25) (-(4 / 125)) L 3 ↔ L < 32 := by
  have hd : (-(4 / 125) : ℝ) < 0 := by norm_num
  simpa [hd] using signed_cutoff_endpoint (t := 3) (L := L) (d := -(4 / 125)) (by norm_num)

example {L : ℕ} : ambiguous (9 / 25) (4 / 125) L 3 ↔ L < 31 := by
  have hd : ¬ (4 / 125 : ℝ) < 0 := by norm_num
  simpa [hd] using signed_cutoff_endpoint (t := 3) (L := L) (d := 4 / 125) (by norm_num)

example : ambiguous (9 / 25) (-6 / 175) 31 3 :=
  (signed_cutoff (t := 3) (L := 31) (d := -6 / 175)
    (by norm_num) (by norm_num [edgeSpan])).2 (by norm_num)

example : ambiguous (9 / 25) (12 / 275) 30 3 :=
  (signed_cutoff (t := 3) (L := 30) (d := 12 / 275)
    (by norm_num) (by norm_num [edgeSpan])).2 (by norm_num)

example {L : ℕ} : ambiguous (9 / 25) (-8 / 225) L 3 ↔ L < 30 := by
  have hd : (-8 / 225 : ℝ) < 0 := by norm_num
  simpa [hd] using cutoff_at_breakdown_three (L := L) (d := -8 / 225) (.inl rfl)

example {L : ℕ} : ambiguous (9 / 25) (8 / 175) L 3 ↔ L < 29 := by
  have hd : ¬ (8 / 175 : ℝ) < 0 := by norm_num
  simpa [hd] using cutoff_at_breakdown_three (L := L) (d := 8 / 175) (.inr rfl)

#print axioms minimum_blocks
#print axioms signed_cutoff
#print axioms signed_cutoff_endpoint
#print axioms sharp_three
#print axioms cutoff_at_breakdown_three
#print axioms old_registration_three
