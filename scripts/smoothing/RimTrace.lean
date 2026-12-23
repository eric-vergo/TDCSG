/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing

/-!
# Tests of the full-layer trace, entropy and the two lifts of a periodic code
-/

open Dynamics TDCSG.Smoothing.Horseshoe TDCSG.Smoothing.Horseshoe.Rim

namespace RimTraceChecks

theorem separate_counts :
    Nat.card {a : ℂ // a ∈ layer (1/100) ∧ (word 1 5 (1/100))^[3] a = a} = 730 ∧
    Nat.card {a : ℂ // a ∈ survivor 1 (turns (1/100)) ∧
      (word 1 5 (1/100))^[3] a = a} = 128 := by
  rw [card_layer_fixed (by norm_num) le_rfl (by decide) (by decide),
    card_strip_fixed (by norm_num) le_rfl (by decide) (by decide)]
  decide

theorem exact_entropy :
    coverEntropy (word 1 7 (1/200)) (layer (1/200)) = ENNReal.log 9 :=
  entropy_layer (by norm_num) (by norm_num) (by decide)

theorem parity_six : countParity 6 true = 365 ∧ countParity 6 false = 364 := by
  have h := parity_counts 6
  norm_num at h
  omega

/-- A repeated two-symbol report that exchanges the upper and lower lifts. -/
def alternating (j : ℤ) : Option Bool := if j % 2 = 0 then none else some true

theorem period_two :
    ∃ a ∈ layer (1/100), 0 < a.im ∧ (word 1 3 (1/100) a).im < 0 ∧
      (word 1 3 (1/100))^[2] a = a ∧ word 1 3 (1/100) a ≠ a := by
  have hp : Function.Periodic alternating ((2 * 1 : ℕ) : ℤ) := by
    intro j
    norm_num [alternating, Int.add_emod_right]
  have hf : sideFactor alternating (2 * 1) = -1 := by
    rw [sideFactor, switches, Fin.sum_univ_two]
    norm_num [alternating]
  obtain ⟨a, ha, _⟩ := unique_signedCode (h := 1/100) (by norm_num) le_rfl
    (show |(1 : ℝ)| = 1 by norm_num) alternating
  obtain ⟨he, hi⟩ := ha.return_iff (by norm_num) le_rfl (by decide : 3 ≠ 0) hp
  have hs := (ha.transport (by decide : 3 ≠ 0) hp).mem_side.2
  refine ⟨a, ha.mem_side.1, by simpa using ha.mem_side.2, ?_, he, ?_⟩
  · simpa [hf] using hs
  · intro hx
    have := hi.mp hx
    norm_num [hf] at this

#print axioms countParity_succ
#print axioms parity_counts
#print axioms shift_fixed_iff
#print axioms card_shift_fixed
#print axioms card_layer_fixed
#print axioms unique_signedCode
#print axioms SignedCode.transport
#print axioms SignedCode.return_iff
#print axioms separated_layer
#print axioms spanning_layer
#print axioms entropy_layer
#print axioms separate_counts
#print axioms exact_entropy
#print axioms parity_six
#print axioms period_two

end RimTraceChecks
