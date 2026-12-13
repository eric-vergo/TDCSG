/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Family.ShiftWord

/-!
# Costs of reversible words

The cost of a word is the maximum cost of a letter at the current prefix image.
Reversal starts at the endpoint, and concatenation evaluates the second word there.
-/

@[expose] public section

open Metric TDCSG.Family

namespace TDCSG.Continuation

/-- Isometries with continuous activation costs. Reversal preserves the cost of a step. -/
structure System (I X : Type*) [MetricSpace X] where
  act : I → X → X
  cost : I → X → ℝ
  back : I → I
  cost_nonneg : ∀ i x, 0 ≤ cost i x
  isometry : ∀ i, Isometry (act i)
  continuous_cost : ∀ i, Continuous (cost i)
  undo : ∀ i x, act (back i) (act i x) = x
  reverse_cost : ∀ i x, cost (back i) (act i x) = cost i x

namespace System

variable {I X : Type*} [MetricSpace X] (S : System I X)

/-- Global action, with the head of the list applied first. -/
def run : List I → X → X
  | [], x => x
  | i :: w, x => run w (S.act i x)

/-- The empty word is free. Every other word pays its largest step cost. -/
noncomputable def price : List I → X → ℝ
  | [], _ => 0
  | i :: w, x => max (S.cost i x) (price w (S.act i x))

theorem price_nonneg (w : List I) (x : X) : 0 ≤ S.price w x := by
  cases w with
  | nil => exact le_rfl
  | cons i w => exact le_max_of_le_left (S.cost_nonneg i x)

theorem isometry_run (w : List I) : Isometry (S.run w) := by
  induction w with
  | nil => exact isometry_id
  | cons i w ih => exact ih.comp (S.isometry i)

theorem continuous_price (w : List I) : Continuous (S.price w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
    exact (S.continuous_cost i).max (ih.comp (S.isometry i).continuous)

theorem lipschitzWith_price (h : ∀ i, LipschitzWith 1 (S.cost i)) (w : List I) :
    LipschitzWith 1 (S.price w) := by
  induction w with
  | nil => exact (LipschitzWith.const _).weaken zero_le_one
  | cons i w ih =>
    have ht := (h i).max (ih.comp (S.isometry i).lipschitzWith)
    rw [one_mul, max_self] at ht
    exact ht

theorem run_append (w v : List I) (x : X) :
    S.run (w ++ v) x = S.run v (S.run w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => exact ih (S.act i x)

theorem price_append (w v : List I) (x : X) :
    S.price (w ++ v) x = max (S.price w x) (S.price v (S.run w x)) := by
  induction w generalizing x with
  | nil => exact (max_eq_right (S.price_nonneg v x)).symm
  | cons i w ih => rw [List.cons_append, price, ih, price, run, max_assoc]

theorem run_reverse (w : List I) (x : X) :
    S.run (w.reverse.map S.back) (S.run w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, List.map_append, run_append, run, ih]
    exact S.undo i x

theorem price_reverse (w : List I) (x : X) :
    S.price (w.reverse.map S.back) (S.run w x) = S.price w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, List.map_append, price_append, run, ih, run_reverse]
    simp only [List.map_cons, List.map_nil, price, S.reverse_cost,
      max_eq_left (S.cost_nonneg i x), max_comm]

end System

/-- Two disk turns and their inverses, with distance to the active centre as cost. -/
noncomputable def disks (n : ℕ) : System Letter ℂ where
  act l := l.glob n
  back := inverseLetter
  cost l x := dist x l.center
  cost_nonneg _ _ := dist_nonneg
  continuous_cost _ := continuous_id.dist continuous_const
  isometry l := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, show l.glob n x - l.glob n y = l.factor n * (x - y) by
      unfold Letter.glob
      ring, norm_mul, l.norm_factor, one_mul, ← dist_eq_norm]
  undo l x := globalWord_reverse_inverse n [l] x
  reverse_cost l x := by
    rw [show (inverseLetter l).center = l.center by cases l <;> rfl, l.dist_glob]

theorem run_disks (n : ℕ) (w : List Letter) : (disks n).run w = globalWord n w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext x
    rw [System.run, ih]
    rfl

/-- The least nonnegative radius at which all letters of the word are active. -/
noncomputable def wordCost (n : ℕ) (w : List Letter) (x : ℂ) : ℝ := (disks n).price w x

variable {n : ℕ} {r : ℝ} {w : List Letter} {x : ℂ}

@[simp] theorem wordCost_nil (n : ℕ) (x : ℂ) : wordCost n [] x = 0 := rfl

theorem wordCost_cons (n : ℕ) (l : Letter) (w : List Letter) (x : ℂ) :
    wordCost n (l :: w) x = max (dist x l.center) (wordCost n w (l.glob n x)) := rfl

theorem wordCost_nonneg (n : ℕ) (w : List Letter) (x : ℂ) : 0 ≤ wordCost n w x :=
  (disks n).price_nonneg w x

theorem lipschitzWith_wordCost (n : ℕ) (w : List Letter) : LipschitzWith 1 (wordCost n w) :=
  (disks n).lipschitzWith_price (fun l ↦ LipschitzWith.dist_left l.center) w

theorem wordCost_le_iff (hr : 0 ≤ r) : wordCost n w x ≤ r ↔ WordValid n r w x x := by
  induction w generalizing x with
  | nil => simp [WordValid, hr]
  | cons l w ih => simp [wordCost_cons, WordValid, max_le_iff, ih, mem_closedBall]

theorem convex_wordValid (n : ℕ) (r : ℝ) (w : List Letter) :
    Convex ℝ {x | WordValid n r w x x} := by
  induction w with
  | nil => simpa [WordValid] using (convex_univ : Convex ℝ (Set.univ : Set ℂ))
  | cons l w ih =>
    intro x hx y hy a b ha hb hab
    have hm := convex_closedBall l.center r hx.1 hy.1 ha hb hab
    refine ⟨hm, hm, ?_⟩
    have he : l.glob n (a • x + b • y) = a • l.glob n x + b • l.glob n y := by
      rw [show a = 1 - b by linarith]
      simp only [Complex.real_smul, Letter.glob, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [he]
    exact ih hx.2.2 hy.2.2 ha hb hab

end TDCSG.Continuation

end
