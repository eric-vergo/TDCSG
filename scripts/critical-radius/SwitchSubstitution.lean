/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.SwitchSubstitutionBoundary
import TDCSG.CriticalRadius.SwitchSubstitutionSeven
import TDCSG.CriticalRadius.SwitchSubstitutionTubes

/-!
# Replay the sevenfold substitution

Run `lake env lean scripts/critical-radius/SwitchSubstitution.lean` after building the imports.
Count the two signed switches in each pair before any cyclotomic reduction.
-/

open TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.SwitchSubstitution

namespace SwitchSubstitutionChecks

private def directions : ℕ → List ℕ
  | 0 => [0]
  | m + 1 => (directions m).flatMap fun i ↦ rotations.reverse.map fun j ↦ (i + j) % 7

private def row (k : ℕ) (l : List ℕ) : List ℤ :=
  (List.range 7).map fun j ↦ (l.count j : ℤ) - l.count ((j + 7 - k) % 7)

#guard rotations.reverse == [0, 5, 2, 5, 2]
#guard row 1 (directions 1) == [1, -1, 2, -2, 0, 2, -2]
#guard row 2 (directions 1) == [-1, 0, 1, 0, -2, 2, 0]
#guard row 3 (directions 1) == [1, -2, 2, -1, 0, 0, 0]
#guard row 1 (directions 4) == [97, -97, 56, -16, 0, 16, -56]
#guard row 1 [0, 5, 2, 5, 3] != row 1 (directions 1)
#guard (List.range 7).all fun j ↦ (directions 3).contains j
#guard !((List.range 7).all fun j ↦ (directions 2).contains j)
#guard (List.range 7).map (fun m ↦ 5 ^ m % 7) == [1, 5, 4, 6, 2, 3, 1]
#guard 4 * 261 ^ 6 < (349 : ℕ) ^ 6

example : Block 7 false true 1 := by
  simpa [side] using Block.step (n := 7) false true 0

example (u v : Bool) : ¬ Block 7 u v contraction := by
  have h : Block 7 false true 1 := by simpa [side] using Block.step (n := 7) false true 0
  simpa using no_odd_seven h (by decide) u v

example : Block 7 true false ((contraction : ℂ) ^ 3) := by
  have h : Block 7 false true 1 := by simpa [side] using Block.step (n := 7) false true 0
  simpa using (powers_seven h (by decide) 3).2.mpr (by decide)

example : Block 7 false false ((contraction : ℂ) * (1 - FoldedWalk.zeta 7)) := by
  have h : Block 7 false false (1 - FoldedWalk.zeta 7) := by
    simpa [side, sub_eq_add_neg] using
      (Block.step (n := 7) false true 0).append (Block.step true false 1)
  simpa using even_seven h 1 false

-- At a prime square the scalar two fails the sign test modulo five.
example : ¬ Block 25 false true 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := block_iff (p := 5) (k := 1) (s := false) (t := true) 2
  rw [map_ofNat] at h
  norm_num [side, Polynomial.eval_ofNat] at h
  exact fun he ↦ (show (2 : ZMod 5) ≠ 1 by decide) (h.mp he)

#print axioms Block.of_walk
#print axioms block_iff
#print axioms Block.replace_iff
#print axioms Block.sign_of_replace
#print axioms powers_seven
#print axioms no_odd_seven
#print axioms even_seven
#print axioms Copies.expand
#print axioms Copies.infinite_orbit
#print axioms infinite_seven
#print axioms witness_seven
#print axioms near_boundary
#print axioms remote_seven
#print axioms triple_width
#print axioms escape_strips

end SwitchSubstitutionChecks
