/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ExteriorCuts

/-!
# The exterior action at infinity

Two physical exterior words agree outside some bounded set iff their unrestricted
affine motions agree everywhere. The latter therefore distinguish infinitely many
physical actions for every finite radius and every rotation order at least two.
-/

@[expose] public section

open Set Metric TDCSG.Family

namespace TDCSG.Exterior

variable {n : ℕ} {r : ℝ} {u v : List Letter}

theorem step_inverse (n : ℕ) (r : ℝ) (l : Letter) (x : ℂ) :
    step n r (inverseLetter l) (step n r l x) = x := by
  have he : (inverseLetter l).center = l.center := by cases l <;> rfl
  by_cases h : r < dist x l.center
  · have hs : step n r l x = l.glob n x := by simp [step, h]
    rw [hs, step, he, l.dist_glob, ite_eq_left h]
    exact globalWord_reverse_inverse n [l] x
  · simp [step, he, h]

/-- Inverting every turn and reversing the order undoes the physical word. -/
theorem run_inverse (n : ℕ) (r : ℝ) (w : List Letter) (x : ℂ) :
    run n r (w.reverse.map inverseLetter) (run n r w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    rw [List.reverse_cons, List.map_append, run, run_append, ih]
    exact step_inverse n r l x

private theorem global_add (n : ℕ) (w : List Letter) (x t : ℂ) :
    globalWord n w (x + t) + globalWord n w (x - t) = 2 * globalWord n w x := by
  induction w generalizing x t with
  | nil => simp only [globalWord]; ring
  | cons l w ih =>
    have ha : l.glob n (x + t) = l.glob n x + l.factor n * t := by unfold Letter.glob; ring
    have hb : l.glob n (x - t) = l.glob n x - l.factor n * t := by unfold Letter.glob; ring
    simp only [globalWord, ha, hb, ih]

/-- Equality at infinity is exactly equality of the unrestricted motions. -/
theorem agree_at_infinity_iff :
    (∃ R : ℝ, ∀ x : ℂ, R < ‖x‖ → run n r u x = run n r v x) ↔
      globalWord n u = globalWord n v := by
  obtain ⟨A, ha⟩ := active_at_infinity n r u
  obtain ⟨B, hb⟩ := active_at_infinity n r v
  constructor
  · rintro ⟨R, h⟩
    let M := max R (max A B)
    have he (z : ℂ) (hz : M < ‖z‖) : globalWord n u z = globalWord n v z := by
      obtain ⟨hr, h', h''⟩ := (show R < ‖z‖ ∧ A < ‖z‖ ∧ B < ‖z‖ by
        simpa [M, max_lt_iff] using hz)
      rw [← (ha z h').run_eq, ← (hb z h'').run_eq, h z hr]
    funext x
    let t : ℂ := ↑(max M 0 + ‖x‖ + 1)
    have ht : M + ‖x‖ < ‖t‖ := by
      unfold t
      rw [Complex.norm_of_nonneg (by positivity)]
      linarith [le_max_left M 0]
    have hp : M < ‖x + t‖ := by
      have hh := norm_sub_norm_le t (-x)
      rw [norm_neg, sub_neg_eq_add, add_comm t] at hh
      linarith
    have hm : M < ‖x - t‖ := by
      have hh := norm_sub_norm_le t x
      rw [norm_sub_rev] at hh
      linarith
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rw [← global_add n u x t, ← global_add n v x t, he _ hp, he _ hm]
  · intro h
    refine ⟨max A B, fun x hx ↦ ?_⟩
    rw [(ha x (max_lt_iff.mp hx).1).run_eq, (hb x (max_lt_iff.mp hx).2).run_eq, h]

/-- Repetitions of one translation at infinity already distinguish infinitely many
physical actions. No assumption on the size of the disks is needed. -/
theorem infinite_actions (hn : 1 < n) (r : ℝ) : (range (run n r)).Infinite := by
  let d := 2 * (1 - Letter.factor n .a)
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr (factor_ne_one hn .a).symm)
  let w (k : ℕ) := (List.replicate k [Letter.aInv, Letter.b]).flatten
  have ht (x : ℂ) : globalWord n [.aInv, .b] x = x + d := by
    have hf : Letter.factor n .b * Letter.factor n .aInv = 1 := by
      simp [Letter.factor, ← Complex.exp_add]
    change Letter.glob n .b (Letter.glob n .aInv x) = _
    rw [Letter.glob, Letter.glob, Letter.center, Letter.center, leftCenter, rightCenter]
    change 1 + Letter.factor n .b * (-1 + Letter.factor n .aInv * (x - -1) - 1) =
      x + 2 * (1 - Letter.factor n .b)
    linear_combination (x + 1) * hf
  have hw (k : ℕ) (x : ℂ) : globalWord n (w k) x = x + k * d := by
    induction k generalizing x with
    | zero => simp [w, globalWord]
    | succ k ih =>
      rw [show w (k+1) = [.aInv, .b] ++ w k by simp [w, List.replicate_succ],
        globalWord_append, ht, ih, Nat.cast_succ]
      ring
  refine Infinite.mono (s := range fun k ↦ run n r (w k))
    (fun _ ⟨k, hk⟩ ↦ ⟨w k, hk⟩) (infinite_range_of_injective ?_)
  intro i j hij
  have he : globalWord n (w i) = globalWord n (w j) :=
    agree_at_infinity_iff.mp ⟨0, fun x _ ↦ congrFun hij x⟩
  have h := congrFun he 0
  rw [hw, hw] at h
  exact_mod_cast mul_right_cancel₀ hd (add_left_cancel h)

end TDCSG.Exterior

end
