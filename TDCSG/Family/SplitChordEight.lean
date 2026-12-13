/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SplitChord
import TDCSG.CriticalRadius.Eight
import TDCSG.Family.ShiftWord
import TDCSG.Family.SplitChordCertificate

/-! # An explicit split chord at order eight -/

@[expose] public section

open TDCSG.CycQ
open scoped Real

namespace TDCSG.Family

-- The chart numbers are the one-based row numbers of the order-eight family.
private def chart (i : ℕ) : List Letter := (Eight.family.getD (i - 1) default).word

private def inverseChart (i : ℕ) : List Letter := (chart i).reverse.map inverseLetter

private def seedParam : Lin 2 := Eight.L (-12) 8 0 0 0 0

private def firstShift : Quad 2 := ⟨-16, 12⟩

private def secondShift : Quad 2 := ⟨24, -16⟩

private def firstCover : List (List Letter × Lin 2) :=
  [(inverseChart 25 ++ inverseChart 3, Eight.L 8 (-6) 0 0 0 0),
   (inverseChart 23 ++ inverseChart 1, Eight.L 0 0 0 0 0 0),
   (chart 8 ++ inverseChart 2, Eight.L 12 (-8) 0 0 0 0)]

private def secondCover : List (List Letter × Lin 2) :=
  [(chart 5 ++ inverseChart 8, Eight.L (-20) 14 0 0 0 0),
   (chart 6 ++ chart 8, Eight.L (-28) 20 0 0 0 0)]

private theorem firstCover_checked :
    translationCoverOK Eight.radiusSq Eight.radicand Eight.radicand Eight.pModel Eight.dirModel
      firstShift (Lin.act true secondShift seedParam) seedParam firstCover = true := by
  decide +kernel

private theorem secondCover_checked :
    translationCoverOK Eight.radiusSq Eight.radicand Eight.radicand Eight.pModel Eight.dirModel
      secondShift (Lin.act true firstShift seedParam) seedParam secondCover = true := by
  decide +kernel

/-- The order-eight chord has covers of size at most three at the explicit threshold. -/
theorem hasSplitChord_eight : ∃ ε > 0, HasSplitChord 8 √(10 - 5 * √2) 3 ε := by
  have hrad : 0 ≤ Eight.radicand.toReal := by
    rw [Eight.toReal_radicand]
    linarith [Eight.sqrt_two_bounds.2]
  apply hasSplitChord_of_translationCoverOK Eight.isRoot_zeta hrad hrad
    (by rw [Eight.toReal_radiusSq]) (by rw [Eight.embed_dirModel]; exact Complex.I_ne_zero)
    (a := √2) _ (by positivity) irrational_sqrt_two _ firstCover_checked secondCover_checked
  · delta firstShift
    norm_num [Quad.toReal]
    linarith [Eight.sqrt_two_bounds.1]
  · delta firstShift secondShift
    norm_num [Quad.toReal]
    nlinarith [Eight.sqrt_two_sq]

/-- The order-eight group at the explicit threshold is infinite. -/
theorem infinite_GG_of_splitChord_eight : Infinite (GG 8 8 √(10 - 5 * √2) √(10 - 5 * √2)) := by
  obtain ⟨ε, _, h⟩ := hasSplitChord_eight
  exact h.infinite_GG

end TDCSG.Family

end
