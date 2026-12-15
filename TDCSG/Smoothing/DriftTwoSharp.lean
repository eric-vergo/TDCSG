/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.DriftTwo

/-!
# The first merging deletion budget at forty ticks
-/

@[expose] public section

namespace TDCSG.Smoothing.DriftBands

open List

variable {δ ε : ℝ} {L p r : ℕ}

/-- Expand each orientation into a consecutive pair of opposite bits. -/
def mixedPairs (orientations : List Bool) : List Bool :=
  orientations.flatMap fun b ↦ [b, !b]

/-- One bit from each opposite pair realizes any word of the corresponding length. -/
theorem sublist_mixedPairs {w orientations : List Bool} (h : w.length = orientations.length) :
    w <+ mixedPairs orientations := by
  induction orientations generalizing w with
  | nil =>
    rw [List.length_eq_zero_iff.mp h]
    exact List.nil_sublist _
  | cons a as ih =>
    cases w with
    | nil => simp at h
    | cons b bs =>
      have hbs := ih (w := bs) (by simpa using h)
      simp only [mixedPairs, List.flatMap_cons, List.cons_append, List.nil_append]
      change b :: bs <+ a :: (!a) :: mixedPairs as
      cases a <;> cases b
      · exact (hbs.cons true).cons_cons false
      · exact (hbs.cons_cons true).cons false
      · exact (hbs.cons_cons false).cons true
      · exact (hbs.cons false).cons_cons true

/-- A single possible word with one opposite pair per surviving bit suffices to
realize every record of the surviving length. -/
theorem observedAfter_of_mixedPairs {w orientations : List Bool}
    (h : Attainable δ L p (mixedPairs orientations))
    (he : orientations.length = L - r) (hw : w.length = L - r) :
    ObservedAfter r δ L p w := by
  obtain ⟨x, hx⟩ := h
  exact ⟨hw, x, (sublist_mixedPairs (hw.trans he.symm)).trans hx⟩

private def orientations : List Bool := (List.replicate 10 [false, true]).flatten

private theorem first_saturated : Attainable (-1 / 10) 40 4 (mixedPairs orientations) := by
  rw [attainable_iff_grid (a := 395) (b := 16) (by decide) (by decide) (by norm_num)]
  decide +kernel

private theorem second_saturated : Attainable (-88 / 975) 40 4 (mixedPairs orientations) := by
  rw [attainable_iff_grid (a := 964) (b := 39) (by decide) (by decide) (by norm_num)]
  decide +kernel

private theorem short_collision : SameAfter 20 (-1 / 10) (-88 / 975) 40 4 := by
  intro w
  exact ⟨fun h ↦ observedAfter_of_mixedPairs second_saturated (by decide) h.1,
    fun h ↦ observedAfter_of_mixedPairs first_saturated (by decide) h.1⟩

/-- Exact finite containment of intact phase words preserves every survivor set. -/
theorem sameAfter_of_gridWords {a b c d : ℕ} (hp : 0 < p) (hb : 0 < b) (hd : 0 < d)
    (hδ : 1 + δ / 8 = a / (25 * (b : ℝ))) (hε : 1 + ε / 8 = c / (25 * (d : ℝ)))
    (h₁ : ∀ w ∈ gridWords L p a b, w ∈ gridWords L p c d)
    (h₂ : ∀ w ∈ gridWords L p c d, w ∈ gridWords L p a b) :
    SameAfter r δ ε L p := by
  intro w
  simp only [ObservedAfter, attainable_iff_grid hp hb hδ, attainable_iff_grid hp hd hε]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨v, hv, hs⟩ ↦ ⟨v, h₁ v hv, hs⟩, fun ⟨v, hv, hs⟩ ↦ ⟨v, h₂ v hv, hs⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- The long-clock columns have exactly the same set of intact phase words.
private theorem long_collision : SameAfter r (-1 / 10) (-88 / 975) 40 8 := by
  apply sameAfter_of_gridWords (a := 395) (b := 16) (c := 964) (d := 39)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  all_goals decide +kernel

/-- The first loss budget allowing two intact drift classes to merge at
forty scheduled ticks is twenty. The same two drifts merge at every larger
budget up to the nominal length. -/
theorem merger_forty_iff (hr : r ≤ 40) : Merger r 40 ↔ 20 ≤ r := by
  constructor
  · intro h
    by_contra! hc
    exact not_merger_forty (by omega) h
  intro h
  refine ⟨hr, -1 / 10, -88 / 975, by norm_num, by norm_num,
    short_collision.more h, long_collision, ?_⟩
  rw [full_iff le_rfl (by norm_num) (by norm_num)]
  norm_num [Matches]

/-- At forty ticks the first two classes merge at twenty deletions. -/
theorem twenty_deletion_witness :
    (SameAfter 20 (-1 / 10) (-88 / 975) 40 4 ∧ SameAfter 20 (-1 / 10) (-88 / 975) 40 8) ∧
      ¬ (SameWords (-1 / 10) (-88 / 975) 40 4 ∧
        SameWords (-1 / 10) (-88 / 975) 40 8) := by
  refine ⟨⟨short_collision, long_collision⟩, ?_⟩
  rw [full_iff le_rfl (by norm_num) (by norm_num)]
  norm_num [Matches]

end TDCSG.Smoothing.DriftBands
