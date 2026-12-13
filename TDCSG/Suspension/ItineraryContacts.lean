/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.ItineraryValidity
import TDCSG.CriticalRadius.Five
import TDCSG.CriticalRadius.Statements

/-!
# Exact disk contacts, read in execution order

A true entry records equality of the prefix distance to the radius for the disk
of the upcoming letter. Test both endpoints of each closed branch, including
both realizations of a shared endpoint.
-/

@[expose] public section

open scoped goldenRatio Real

namespace TDCSG.Suspension

open Continuation Five.Cyc CriticalRadius

/-- Disk contacts at the successive prefix images, one flag per letter. -/
noncomputable def contacts (n : ℕ) (r : ℝ) : List Letter → ℂ → List Bool
  | [], _ => []
  | l :: w, x => decide (dist x l.center = r) :: contacts n r w (l.glob n x)

theorem cost_eq_iff_contact {n : ℕ} {r : ℝ} {w : List Letter} {x : ℂ}
    (hr : 0 < r) (hw : WordValid n r w x x) :
    wordCost n w x = r ↔ true ∈ contacts n r w x := by
  induction w generalizing x with
  | nil => simp [contacts, hr.ne]
  | cons l w ih =>
    have h := (wordCost_le_iff hr.le).mpr hw.2.2
    have hd := Metric.mem_closedBall.mp hw.1
    simp only [wordCost_cons, contacts, List.mem_cons, eq_comm (a := true),
      decide_eq_true_eq, ← ih hw.2.2]
    rcases le_total (dist x l.center) (wordCost n w (l.glob n x)) with hle | hle
    · rw [max_eq_right hle]
      exact ⟨Or.inr, fun e ↦ e.elim (fun he ↦ le_antisymm h (he ▸ hle)) id⟩
    · rw [max_eq_left hle]
      exact ⟨Or.inl, fun e ↦ e.elim id (fun he ↦ le_antisymm hd (he ▸ hle))⟩

private def flags (M : Model) : List Letter → Five.Cyc → List Bool
  | [], _ => []
  | l :: w, x =>
    let v := x - center l
    let y := mul v (conj v)
    decide (y.c0 = M.α ∧ y.c2 = -M.β) :: flags M w (M.step l x)

private theorem flags_correct {M : Model} {n : ℕ} (hM : M.IsSound n) {r : ℝ}
    (hr : 0 < r) (hsq : r ^ 2 = M.α + M.β * φ) {w : List Letter} {x : Five.Cyc}
    (h : M.valid w x x = true) : contacts n r w (embed x) = flags M w x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    simp only [Model.valid, Bool.and_eq_true] at h
    have hc := h.1.1
    simp only [memCheckAt, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [contacts, flags, ← hM.embed_step, ih h.2]
    congr 1
    let v := x - center l
    let y := mul v (conj v)
    have hy : dist (embed x) l.center ^ 2 = y.c0 - y.c2 * φ := by
      rw [dist_eq_norm, ← embed_center, ← embed_sub]
      exact norm_embed_sq hc.1.1 hc.1.2
    apply decide_eq_decide.mpr
    constructor
    · intro he
      rw [he, hsq] at hy
      obtain ⟨ha, hb⟩ := Five.eq_zero_of_add_mul_phi_eq_zero
        (a := M.α - y.c0) (b := M.β + y.c2) (by push_cast; linarith)
      change y.c0 = M.α ∧ y.c2 = -M.β
      omega
    · rintro ⟨ha, hb⟩
      change y.c0 = M.α at ha
      change y.c2 = -M.β at hb
      rw [ha, hb, Int.cast_neg] at hy
      nlinarith [dist_nonneg (x := embed x) (y := l.center)]

private theorem five_flags {w : List Letter} {p q : ℤ}
    (hv : pentagon.valid w (Five.chordPt p q) (Five.chordPt p q) = true) :
    contacts 5 (criticalRadius 5) w (fiveChord.point (p + q * φ)) =
      flags pentagon w (Five.chordPt p q) := by
  have h := flags_correct pentagon_isSound fiveChord.radius_pos (by
    rw [criticalRadius_five, Real.sq_sqrt (by positivity)]
    simp [pentagon]) hv
  rw [Five.embed_chordPt, ← Complex.real_smul] at h
  exact h

private theorem ten_flags {w : List Letter} {p q : ℤ}
    (hv : Ten.model.valid w (linePt Ten.dirU p q) (linePt Ten.dirU p q) = true) :
    contacts 10 (criticalRadius 10) w (tenChord.point (p + q * φ)) =
      flags Ten.model w (linePt Ten.dirU p q) := by
  have h := flags_correct Ten.model_isSound tenChord.radius_pos (by
    rw [criticalRadius_ten, Real.sq_sqrt (by linarith [Real.goldenRatio_lt_two])]
    simp [Ten.model, sub_eq_add_neg]) hv
  rw [embed_linePt, ← Complex.real_smul] at h
  exact h

/-- Contact lists in pairs, left then right endpoint for each fivefold branch. -/
theorem five_contacts :
    contacts 5 (criticalRadius 5) Five.word₁ (fiveChord.point (-1)) =
      [false, false, false, false, false] ∧
    contacts 5 (criticalRadius 5) Five.word₁ (fiveChord.point (1 - φ)) =
      [false, false, true, true, false] ∧
    contacts 5 (criticalRadius 5) Five.word₂ (fiveChord.point (1 - φ)) =
      [false, true, true, false, false] ∧
    contacts 5 (criticalRadius 5) Five.word₂ (fiveChord.point (3 - 2 * φ)) =
      [false, false, false, false, false] ∧
    contacts 5 (criticalRadius 5) Five.word₃ (fiveChord.point (3 - 2 * φ)) =
      [false, false, false, false, true, true] ∧
    contacts 5 (criticalRadius 5) Five.word₃ (fiveChord.point 1) =
      [true, true, false, false, false, false] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := five_flags (w := Five.word₁) (p := -1) (q := 0) (by decide)
    push_cast at h
    ring_nf at h ⊢
    rw [h]
    decide
  · have h := five_flags (w := Five.word₁) (p := 1) (q := -1) (by decide)
    push_cast at h
    ring_nf at h ⊢
    rw [h]
    decide
  · have h := five_flags (w := Five.word₂) (p := 1) (q := -1) (by decide)
    push_cast at h
    ring_nf at h ⊢
    rw [h]
    decide
  · have h := five_flags (w := Five.word₂) (p := 3) (q := -2) (by decide)
    push_cast at h
    ring_nf at h ⊢
    rw [h]
    decide
  · have h := five_flags (w := Five.word₃) (p := 3) (q := -2) (by decide)
    push_cast at h
    ring_nf at h ⊢
    rw [h]
    decide
  · have h := five_flags (w := Five.word₃) (p := 1) (q := 0) (by decide)
    push_cast at h
    ring_nf at h ⊢
    rw [h]
    decide

/-- Contact lists in pairs, left then right endpoint for each tenfold branch. -/
theorem ten_contacts :
    contacts 10 (criticalRadius 10) Ten.word₁ (tenChord.point (1 - 2 * φ)) =
      [true, true, true, false] ∧
    contacts 10 (criticalRadius 10) Ten.word₁ (tenChord.point (1 - φ)) =
      [false, false, true, true] ∧
    contacts 10 (criticalRadius 10) Ten.word₂ (tenChord.point (1 - φ)) =
      [true, true, false, false] ∧
    contacts 10 (criticalRadius 10) Ten.word₂ (tenChord.point 1) =
      [false, true, true, true] ∧
    contacts 10 (criticalRadius 10) Ten.word₃ (tenChord.point 1) =
      [false, false, false, true, true, true] ∧
    contacts 10 (criticalRadius 10) Ten.word₃ (tenChord.point (2 * φ - 1)) =
      [true, true, true, false, false, false] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := ten_flags (w := Ten.word₁) (p := 1) (q := -2) (by decide)
    push_cast at h
    ring_nf at h ⊢
    rw [h]
    decide
  · have h := ten_flags (w := Ten.word₁) (p := 1) (q := -1) (by decide)
    push_cast at h
    ring_nf at h ⊢
    rw [h]
    decide
  · have h := ten_flags (w := Ten.word₂) (p := 1) (q := -1) (by decide)
    push_cast at h
    ring_nf at h ⊢
    rw [h]
    decide
  · have h := ten_flags (w := Ten.word₂) (p := 1) (q := 0) (by decide)
    push_cast at h
    ring_nf at h ⊢
    rw [h]
    decide
  · have h := ten_flags (w := Ten.word₃) (p := 1) (q := 0) (by decide)
    push_cast at h
    ring_nf at h ⊢
    rw [h]
    decide
  · have h := ten_flags (w := Ten.word₃) (p := -1) (q := 2) (by decide)
    push_cast at h
    ring_nf at h ⊢
    rw [h]
    decide

theorem ten_left_cost :
    wordCost 10 Ten.word₁ (tenChord.point (-tenChord.half)) = criticalRadius 10 := by
  apply (cost_eq_iff_contact tenChord.radius_pos
    (tenChord.left.valid_at ⟨le_rfl, tenChord.left_lt.le⟩)).mpr
  change true ∈ contacts 10 (criticalRadius 10) Ten.word₁ (tenChord.point (-tenChord.half))
  rw [show -tenChord.half = 1 - 2 * φ by change -(2 * φ - 1) = _; ring, ten_contacts.1]
  simp

end TDCSG.Suspension
end
