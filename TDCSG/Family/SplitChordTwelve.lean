/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitChord
import TDCSG.CriticalRadius.Twelve
import TDCSG.Family.SplitChordCertificate

/-! # An explicit split chord at order twelve -/

@[expose] public section

open TDCSG.CycQ
open scoped Real

namespace TDCSG.Family

-- The chart numbers are the one-based row numbers of the order-twelve family.
private def chart (i : ℕ) : List Letter := (Twelve.family.getD (i - 1) default).word

private def seedParam : Lin 3 := Twelve.L 48 (-28) 0 0 0 0

private def firstShift : Quad 3 := ⟨-76, 44⟩

private def secondShift : Quad 3 := ⟨-48, 28⟩

private def firstCover : List (List Letter × Lin 3) :=
  [(chart 2, Twelve.L (-9) 5 0 0 0 0),
   (chart 5, Twelve.L 76 (-44) 0 0 0 0),
   (chart 8, Twelve.L 38 (-22) 0 0 0 0),
   (chart 11, Twelve.L 0 0 0 0 0 0)]

private def secondCover : List (List Letter × Lin 3) :=
  [(chart 4, Twelve.L (-28) 16 0 0 0 0)]

private theorem firstCover_checked :
    translationCoverOK Twelve.radiusSq Twelve.radicand₁ Twelve.radicand₂
      Twelve.pModel Twelve.dirModel firstShift (Lin.act true secondShift seedParam)
      seedParam firstCover = true := by
  decide +kernel

private theorem secondCover_checked :
    translationCoverOK Twelve.radiusSq Twelve.radicand₁ Twelve.radicand₂
      Twelve.pModel Twelve.dirModel secondShift (Lin.act true firstShift seedParam)
      seedParam secondCover = true := by
  decide +kernel

/-- The order-twelve chord has covers of size at most four at the explicit threshold. -/
theorem hasSplitChord_twelve : ∃ ε > 0, HasSplitChord 12 √(40 - 22 * √3) 4 ε := by
  have hrad₁ : 0 ≤ Twelve.radicand₁.toReal := by
    rw [Twelve.toReal_radicand₁]
    linarith [Twelve.sqrt_three_bounds.2]
  have hrad₂ : 0 ≤ Twelve.radicand₂.toReal := by
    rw [Twelve.toReal_radicand₂]
    linarith [Twelve.sqrt_three_bounds.2]
  have hdir : embed Twelve.zeta Twelve.dirModel ≠ 0 := by
    rw [Twelve.embed_dirModel]
    intro h
    have hi := congrArg Complex.im h
    norm_num [Twelve.chordDir] at hi
  have hroot : Irrational (√(3 : ℝ)) := by simpa using Nat.prime_three.irrational_sqrt
  have hirr : Irrational ((3 + √3) / 2) := by
    simpa using (hroot.ratCast_add (3 : ℚ)).div_ratCast (q := 2) (by norm_num)
  apply hasSplitChord_of_translationCoverOK Twelve.isRoot_zeta hrad₁ hrad₂
    (by rw [Twelve.toReal_radiusSq]) hdir _ (by positivity) hirr _ firstCover_checked
    secondCover_checked
  · delta firstShift
    norm_num [Quad.toReal]
    linarith [Twelve.sqrt_three_bounds.1]
  · delta firstShift secondShift
    norm_num [Quad.toReal]
    nlinarith [Twelve.sqrt_three_sq]

/-- The order-twelve group at the explicit threshold is infinite. -/
theorem infinite_GG_of_splitChord_twelve : Infinite (GG 12 12 √(40 - 22 * √3) √(40 - 22 * √3)) := by
  obtain ⟨ε, _, h⟩ := hasSplitChord_twelve
  exact h.infinite_GG

end TDCSG.Family

end
