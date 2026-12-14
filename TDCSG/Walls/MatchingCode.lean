/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MatchingCodeFault
public import TDCSG.Walls.MatchingCodeSeparation

/-!
# The five versus six threshold for one faulty register

The five-register obstruction assumes the separation and permutation properties
in `Five.Rich`. The six-register construction allows arbitrary common monomial
motion. With two flagged losses the test is `flagged_kl`. Without a flag, use
`rogueKL` for a single arbitrary local linear error in any position.
-/

@[expose] public section

noncomputable section

namespace TDCSG.MatchingCode

/-- Encode a qutrit by the position carrying the less frequent color. -/
def outlier {α : Type*} (a b : α) (i k : Color) := if k = i then b else a

/-- The ordered pair of image labels can be discarded coherently. -/
theorem outlier_eq_iff {α : Type*} {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d)
    (i j : Color) : outlier a b i = outlier c d j ↔ a = c ∧ b = d ∧ i = j := by
  constructor
  · intro h
    obtain ⟨k, hki, hkj⟩ := (show ∀ i j : Color, ∃ k : Color, k ≠ i ∧ k ≠ j from
      by decide +kernel) i j
    have he : a = c := by simpa [outlier, hki, hkj] using congrFun h k
    have hf := congrFun h i
    have hij : i = j := by
      by_contra hn
      exact hab (by simpa [outlier, hn, ← he, eq_comm] using hf)
    subst j
    exact ⟨he, by simpa [outlier] using hf, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

end TDCSG.MatchingCode
