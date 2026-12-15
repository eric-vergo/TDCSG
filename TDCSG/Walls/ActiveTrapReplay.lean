/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TargetTreeReplay
public import TDCSG.Continuation.Cost

/-! # Active and piecewise replays in the fivefold chart -/

@[expose] public section

namespace TDCSG.Walls.ActiveTrap

open Five Five.Cyc PinGerm Continuation Metric

/-- An active replay bounds every pre-letter cost and gives the actual physical endpoint. -/
theorem activeTrace_sound {w : List Letter} {q p : Cyc} {r : ℝ} (hr : R ≤ r)
    (h : targetTrace w q = some p) :
    wordCost 5 w (physical q) ≤ r ∧ applyWord 5 r w (physical q) = physical p := by
  induction w generalizing q with
  | nil =>
    have he : q = p := Option.some.inj h
    exact ⟨(by rw [wordCost_nil]; linarith [R_bounds.1]), congrArg physical he⟩
  | cons l w ih =>
    by_cases ha : targetActive l q
    · have hm := closedBall_subset_closedBall hr (targetActive_sound ha)
      have ht := ih (q := targetMove l q) (by simpa only [targetTrace, ha, ite_true] using h)
      rw [wordCost_cons, applyWord, Letter.perm_apply_of_mem hm, ← physical_targetMove]
      exact ⟨max_le (mem_closedBall.mp hm) ht.1, ht.2⟩
    · simp [targetTrace, ha] at h

/-- Check the lower bound `a ≤ b * ‖embed x‖ ^ 2` with integer arithmetic. -/
def scaledNormCheck (a b : ℤ) (x : Cyc) : Bool :=
  let u := x.mul x.conj
  decide (u.c1 = 0 ∧ u.c3 = u.c2) && nonnegCheck (b * u.c0 - a) (-b * u.c2)

theorem scaledNormCheck_sound {a b : ℤ} {x : Cyc} (h : scaledNormCheck a b x) :
    (a : ℝ) ≤ b * ‖embed x‖ ^ 2 := by
  simp only [scaledNormCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have he := nonneg_of_nonnegCheck h.2
  push_cast at he
  rw [norm_embed_sq h.1.1 h.1.2]
  linarith

/-- A sufficient test for separation of two physical points by at least one hundredth. -/
def targetSeparated (p q : Cyc) : Bool :=
  scaledNormCheck 1 10000 ((p - p.mulZeta) - (q - q.mulZeta))

theorem targetSeparated_sound {p q : Cyc} (h : targetSeparated p q) :
    physical p ≠ physical q := by
  have hd := scaledNormCheck_sound h
  rw [embed_sub, embed_sub, embed_sub] at hd
  intro he
  unfold physical at he
  rw [he, sub_self, norm_zero] at hd
  norm_num at hd

/-- A sufficient test for distance at least `5 / 2` from the centre of a signed turn. -/
def targetFar (l : Letter) (q : Cyc) : Bool := scaledNormCheck 25 4 (q - q.mulZeta - center l)

theorem targetFar_sound {l : Letter} {q : Cyc} (h : targetFar l q) :
    5 / 2 ≤ dist (physical q) l.center := by
  have hd := scaledNormCheck_sound h
  rw [embed_sub, embed_sub, embed_center, ← dist_eq_norm] at hd
  push_cast at hd
  rw [physical]
  exact (sq_le_sq₀ (by norm_num) dist_nonneg).mp (by linarith)

private theorem idle {l : Letter} {q : Cyc} {r : ℝ} (hr : r < 5 / 2) (h : targetFar l q) :
    l.perm 5 r (physical q) = physical q := by
  have he : diskPerm 5 l.center r (physical q) = physical q :=
    diskRotation_of_notMem (mt mem_closedBall.mp (hr.trans_le (targetFar_sound h)).not_ge)
  cases l
  · exact he
  · exact Equiv.Perm.inv_eq_iff_eq.mpr he.symm
  · exact he
  · exact Equiv.Perm.inv_eq_iff_eq.mpr he.symm

/-- Replay a signed word uniformly on `[R, 5/2)`. An idle step requires its own
exterior certificate. A failed check makes no assertion about the actual endpoint. -/
def targetReplay : List Letter → Cyc → Option Cyc
  | [], q => some q
  | l :: w, q =>
    if targetActive l q then targetReplay w (targetMove l q)
    else if targetFar l q then targetReplay w q else none

/-- A successful piecewise replay computes the physical endpoint at every indicated radius. -/
theorem targetReplay_sound {w : List Letter} {q p : Cyc} {r : ℝ} (hr : R ≤ r) (hr' : r < 5 / 2)
    (h : targetReplay w q = some p) :
    applyWord 5 r w (physical q) = physical p := by
  induction w generalizing q with
  | nil => exact congrArg physical (Option.some.inj h)
  | cons l w ih =>
    rw [targetReplay] at h
    rw [applyWord]
    split at h
    · rename_i ha
      have hm := closedBall_subset_closedBall hr (targetActive_sound ha)
      rw [Letter.perm_apply_of_mem hm, ← physical_targetMove]
      exact ih h
    · split at h
      · rename_i hf
        rw [idle hr' hf]
        exact ih h
      · contradiction

end TDCSG.Walls.ActiveTrap
