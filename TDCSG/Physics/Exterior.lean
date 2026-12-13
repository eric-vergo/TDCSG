/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Cost

/-!
# Exterior disk rotations

The physical action fixes each closed disk and rotates its strict exterior.
A word follows the all-active branch iff the initial point avoids every closed disk
centred at an inverse prefix image. This branch contains the exterior of a large ball.
Its frontier consists only of contacts with earlier tests or with the final test.
-/

@[expose] public section

open Set Metric TDCSG.Family TDCSG.Continuation

namespace TDCSG.Exterior

noncomputable section

/-- One exterior turn, including the convention that the boundary is fixed. -/
def step (n : ℕ) (r : ℝ) (l : Letter) (x : ℂ) : ℂ :=
  if r < dist x l.center then l.glob n x else x

/-- Physical exterior action, reading the list from left to right. -/
def run (n : ℕ) (r : ℝ) : List Letter → ℂ → ℂ
  | [], x => x
  | l :: w, x => run n r w (step n r l x)

/-- Every test on the actual trajectory selects the exterior. -/
def Active (n : ℕ) (r : ℝ) : List Letter → ℂ → Prop
  | [], _ => True
  | l :: w, x => r < dist x l.center ∧ Active n r w (step n r l x)

/-- Centre of the next disk in the unrestricted prefix frame. -/
def pull (n : ℕ) (w : List Letter) (l : Letter) : ℂ :=
  globalWord n (w.reverse.map inverseLetter) l.center

/-- All test centres, including those beyond a possible first failure. -/
def walls (n : ℕ) (w : List Letter) : Set ℂ :=
  {c | ∃ u l v, w = u ++ l :: v ∧ pull n u l = c}

variable {n : ℕ} {r : ℝ} {w : List Letter} {x : ℂ}

theorem isometry_global (n : ℕ) (w : List Letter) : Isometry (globalWord n w) := by
  rw [← run_disks]
  exact (disks n).isometry_run w

theorem dist_pull (n : ℕ) (w : List Letter) (l : Letter) (x : ℂ) :
    dist x (pull n w l) = dist (globalWord n w x) l.center := by
  rw [← (isometry_global n (w.reverse.map inverseLetter)).dist_eq (globalWord n w x),
    globalWord_reverse_inverse]
  rfl

@[simp] theorem walls_nil (n : ℕ) : walls n [] = ∅ := by
  ext c
  simp [walls]

theorem walls_snoc (n : ℕ) (w : List Letter) (l : Letter) :
    walls n (w ++ [l]) = insert (pull n w l) (walls n w) := by
  ext c
  constructor
  · rintro ⟨u, i, v, he, rfl⟩
    cases v using List.reverseRecOn with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp he
      exact mem_insert _ _
    | append_singleton v j =>
      rw [← List.cons_append, ← List.append_assoc] at he
      exact .inr ⟨u, i, v, (List.append_singleton_inj.mp he).1, rfl⟩
  · rintro (rfl | ⟨u, i, v, rfl, rfl⟩)
    · exact ⟨w, l, [], rfl, rfl⟩
    · exact ⟨u, i, v ++ [l], by simp, rfl⟩

theorem finite_walls (n : ℕ) (w : List Letter) : (walls n w).Finite := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w l ih => rw [walls_snoc]; exact ih.insert _

theorem run_append (n : ℕ) (r : ℝ) (u v : List Letter) (x : ℂ) :
    run n r (u ++ v) x = run n r v (run n r u x) := by
  induction u generalizing x <;> simp_all [run]

theorem Active.run_eq (h : Active n r w x) : run n r w x = globalWord n w x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    rw [Active] at h
    rw [run, ih h.2, step, ite_eq_left h.1]
    rfl

theorem active_append (n : ℕ) (r : ℝ) (u v : List Letter) (x : ℂ) :
    Active n r (u ++ v) x ↔ Active n r u x ∧ Active n r v (run n r u x) := by
  induction u generalizing x <;> simp_all [Active, run, and_assoc]

theorem active_snoc (n : ℕ) (r : ℝ) (w : List Letter) (l : Letter) (x : ℂ) :
    Active n r (w ++ [l]) x ↔ Active n r w x ∧ r < dist x (pull n w l) := by
  rw [active_append, Active, Active, and_true, dist_pull]
  exact and_congr_right fun h ↦ by rw [h.run_eq]

/-- The entire sequence of physical tests reduces to an obstacle problem. -/
theorem active_iff : Active n r w x ↔ ∀ c ∈ walls n w, r < dist x c := by
  induction w using List.reverseRecOn with
  | nil => simp [Active]
  | append_singleton w l ih => rw [active_snoc, walls_snoc, ih, forall_mem_insert, and_comm]

theorem isOpen_active (n : ℕ) (r : ℝ) (w : List Letter) : IsOpen {x | Active n r w x} := by
  simp only [active_iff, ofPred_forall]
  exact (finite_walls n w).isOpen_biInter fun _ _ ↦
    isOpen_lt continuous_const (continuous_id.dist continuous_const)

/-- Every finite exterior word follows its unrestricted formula sufficiently far out. -/
theorem active_at_infinity (n : ℕ) (r : ℝ) (w : List Letter) :
    ∃ R : ℝ, ∀ x : ℂ, R < ‖x‖ → Active n r w x := by
  obtain ⟨M, hM⟩ := ((finite_walls n w).image (‖·‖)).bddAbove
  refine ⟨M + r, fun x hx ↦ active_iff.mpr fun c hc ↦ ?_⟩
  rw [dist_eq_norm]
  exact lt_of_lt_of_le (by linarith [show ‖c‖ ≤ M from hM (mem_image_of_mem _ hc)])
    (norm_sub_norm_le x c)

theorem frontier_contact (h : x ∈ frontier {z | Active n r w z}) :
    (∀ c ∈ walls n w, r ≤ dist x c) ∧ ∃ c ∈ walls n w, dist x c = r := by
  have hw (c : ℂ) (hc : c ∈ walls n w) : r ≤ dist x c :=
    closure_minimal (s := {z | Active n r w z}) (t := {z | r ≤ dist z c})
      (fun _ hz ↦ (active_iff.mp hz c hc).le)
      (isClosed_le continuous_const (continuous_id.dist continuous_const)) h.1
  refine ⟨hw, ?_⟩
  by_contra! hn
  apply h.2
  rw [(isOpen_active n r w).interior_eq]
  exact active_iff.mpr fun c hc ↦ (hw c hc).lt_of_ne (hn c hc).symm

end

end TDCSG.Exterior

end
