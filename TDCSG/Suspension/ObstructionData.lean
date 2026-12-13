/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.Obstruction
import TDCSG.Suspension.ItineraryContacts

/-!
# Selected data over the zero fiber

The two lifts at one and four fifths are both strict. Their unrecentered affine
maps disagree everywhere, although both have derivative one.
-/

@[expose] public section

open Set
open scoped goldenRatio

namespace TDCSG.Suspension

theorem Descends.eq {Y : Type*} {f : ℝ → Y} (h : Descends f) {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) (he : project x = project y) :
    f x = f y := by
  obtain ⟨g, hg⟩ := h
  rw [hg _ hx, hg _ hy, he]

private theorem ratio_gt : 3 / 2 < φ := by
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

private theorem first_phase :
    tenChord.phase (1 / 5) ∈ Ioo (-tenChord.half) (1 - φ) := by
  change (2 * (1 / 5) - 1) * (2 * φ - 1) ∈ Ioo (-(2 * φ - 1)) (1 - φ)
  constructor <;> linarith [ratio_gt]

private theorem third_phase :
    tenChord.phase (4 / 5) ∈ Ioo tenChord.cut tenChord.half := by
  change (2 * (4 / 5) - 1) * (2 * φ - 1) ∈ Ioo 1 (2 * φ - 1)
  constructor <;> linarith [ratio_gt]

theorem tenWord_zero : tenWord 0 = tenChord.first := by
  rw [tenWord, Chord.word, show tenChord.phase 0 = -tenChord.half by simp [Chord.phase],
    ite_eq_left tenChord.left_lt]

theorem tenWord_fifth : tenWord (1 / 5) = tenChord.first := by
  rw [tenWord, Chord.word, ite_eq_left first_phase.2]

theorem tenWord_four_fifths : tenWord (4 / 5) = tenChord.third := by
  rw [tenWord, Chord.word, ite_eq_right (tenChord.switch_lt.trans third_phase.1).not_gt,
    ite_eq_right third_phase.1.not_gt]

theorem tenCost_fifth : tenCost (1 / 5) < criticalRadius 10 := by
  rw [tenCost, tenWord_fifth]
  exact tenChord.left.cost_lt tenChord.radius_pos tenChord.dir_ne first_phase

theorem tenCost_four_fifths : tenCost (4 / 5) < criticalRadius 10 := by
  rw [tenCost, tenWord_four_fifths]
  exact tenChord.right.cost_lt tenChord.radius_pos tenChord.dir_ne third_phase

theorem tenCost_zero : tenCost 0 = criticalRadius 10 := by
  rw [tenCost, tenWord_zero, tenSeed, show tenChord.phase 0 = -tenChord.half by simp [Chord.phase]]
  exact ten_left_cost

theorem project_fifths : project (1 / 5) = project (4 / 5) := by
  exact (show project (1 / 5) = 0 by simpa using project_fifth 1).trans
    (show project (4 / 5) = 0 by simpa using project_fifth 4).symm

theorem not_descends_length : ¬ Descends (fun x => (tenWord x).length) := by
  intro h
  have he := h.eq (by norm_num) (by norm_num) project_fifths
  rw [tenWord_fifth, tenWord_four_fifths] at he
  exact absurd he (by decide)

theorem not_descends_word : ¬ Descends tenWord := by
  rintro ⟨g, hg⟩
  exact not_descends_length ⟨fun x => (g x).length, fun x hx => congrArg List.length (hg x hx)⟩

theorem not_descends_strict : ¬ Descends (fun x => tenCost x < criticalRadius 10) := by
  intro h
  have he := h.eq (x := 1 / 5) (y := 0) (by norm_num) (by simp) (by
    rw [project_zero]
    simpa using project_fifth 1)
  exact (lt_irrefl _) (tenCost_zero ▸ (he.mp tenCost_fifth) : criticalRadius 10 < criticalRadius 10)

theorem not_descends_cost : ¬ Descends tenCost := by
  rintro ⟨g, hg⟩
  exact not_descends_strict ⟨fun x => g x < criticalRadius 10, fun x hx => by simp only [hg x hx]⟩

theorem globalWord_fifths_ne (z : ℂ) :
    globalWord 10 (tenWord (1 / 5)) z ≠ globalWord 10 (tenWord (4 / 5)) z := by
  rw [tenWord_fifth, tenWord_four_fifths, tenChord.left.translate, tenChord.right.translate]
  intro he
  have h := smul_left_injective ℝ tenChord.dir_ne (add_left_cancel he)
  linarith [tenChord.half_pos]

theorem not_descends_globalWord (z : ℂ) : ¬ Descends (fun x => globalWord 10 (tenWord x) z) :=
  fun h => globalWord_fifths_ne z (h.eq (by norm_num) (by norm_num) project_fifths)

end TDCSG.Suspension
