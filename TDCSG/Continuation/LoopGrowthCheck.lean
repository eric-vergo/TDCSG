/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Continuation.LoopGrowth

open TDCSG TDCSG.Continuation.LoopGrowth

namespace TDCSG.Continuation.LoopGrowth

private def binaryThirteen : Base.binary.Block := (1, [⟨0, by decide⟩, ⟨1, by decide⟩])
private def ternaryThirteen : Base.ternary.Block := (0, [⟨1, by decide⟩, ⟨0, by decide⟩])

example : Base.binary.exponent binaryThirteen = 13 := by decide
example : Base.ternary.exponent ternaryThirteen = 13 := by decide

example : ∃! w : Base.binary.Block, Base.binary.exponent w = 13 :=
  Base.binary.existsUnique_exponent (by decide)

example : ∃! w : Base.ternary.Block, Base.ternary.exponent w = 13 :=
  Base.ternary.existsUnique_exponent (by decide)

example :
    letters (Base.binary.read (Base.binary.runBlock Base.initial binaryThirteen)) =
      List.replicate 65 .bInv := by
  rw [Base.letters_runBlock]
  decide

example :
    (letters (Base.ternary.read (Base.ternary.runBlock Base.initial ternaryThirteen))).count .aInv =
        65 ∧
    (letters (Base.ternary.read (Base.ternary.runBlock Base.initial ternaryThirteen))).count .bInv =
        65 := by
  constructor <;> rw [Base.count_runBlock] <;> decide

example :
    Base.ternary.stretch Base.initial
      (Base.ternary.runBlocks Base.initial [ternaryThirteen, (0, [])]) = 26 := by
  rw [Base.stretch_runBlocks _ Base.positive_initial]
  change ((26 : ℕ) : ℝ) = 26
  norm_num

example :
    (∃ s < (4 / 3 : ℝ), WordValid 5 s (DiskLoop.left.word ++ DiskLoop.right.word) 0 0) ∧
      applyWord 5 (4 / 3) (DiskLoop.left.word ++ DiskLoop.right.word) 0 = 0 := by
  let w : History := FreeMonoid.of .left * FreeMonoid.of .right
  have hw : letters w = DiskLoop.left.word ++ DiskLoop.right.word := by simp [w]
  rw [← hw]
  exact ⟨⟨1, by norm_num, valid_letters w⟩, apply_letters w (by norm_num)⟩

example : ¬∃ s < (1 : ℝ), WordValid 5 s DiskLoop.left.word 0 0 := by
  rw [DiskLoop.strict_iff]
  exact lt_irrefl _

example :
    let f := evaluate (1 : ℂ) (-1)
    f (Base.binary.read Base.initial) ≠ 1 ∧
    f (Base.binary.read (Base.binary.runBlock Base.initial (0, []))) = 1 := by
  dsimp only
  constructor
  · norm_num [Base.initial, Base.read]
  · rw [Base.evaluate_runBlock]
    norm_num [Base.initial, Base.read]

#print axioms DiskLoop.wordValid_iff
#print axioms DiskLoop.global_word
#print axioms strict_letters_iff
#print axioms global_letters
#print axioms apply_letters
#print axioms letters_injective
#print axioms count_letters
#print axioms Base.existsUnique_exponent
#print axioms Base.letters_runBlock
#print axioms Base.count_runBlock
#print axioms Base.positive_runBlock
#print axioms Base.digit_stretch
#print axioms Base.block_log_length
#print axioms Base.stretch_runBlocks
#print axioms Base.evaluate_digit
#print axioms Base.evaluate_runBlock_mod
#print axioms exists_circlePhase

end TDCSG.Continuation.LoopGrowth
