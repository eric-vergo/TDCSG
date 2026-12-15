/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.DeletedPulseTest

/-!
# Four suffix costs for one unlocated loss on each clock

The recurrence keeps one cost per pair of pending-loss flags. A loss still
pending at the end is placed at the final nominal tick.
-/

@[expose] public section

namespace TDCSG.Walls.DeletedPulse.Threshold

open PulseDuration

/-- Lower bounds on the cost of a suffix, indexed by the losses already used. -/
structure Costs where
  both : ℕ
  left : ℕ
  right : ℕ
  neither : ℕ
  deriving Inhabited, Repr

/-- Apply the same function to the four costs. -/
def Costs.map (f : ℕ → ℕ) (r : Costs) : Costs :=
  ⟨f r.both, f r.left, f r.right, f r.neither⟩

/-- Take the smaller cost for each of the four cases. -/
def Costs.meet (r s : Costs) : Costs :=
  ⟨min r.both s.both, min r.left s.left, min r.right s.right, min r.neither s.neither⟩

instance : LE Costs where
  le r s := r.both ≤ s.both ∧ r.left ≤ s.left ∧ r.right ≤ s.right ∧ r.neither ≤ s.neither

instance (r s : Costs) : Decidable (r ≤ s) :=
  inferInstanceAs (Decidable (r.both ≤ s.both ∧ r.left ≤ s.left ∧ r.right ≤ s.right ∧
    r.neither ≤ s.neither))

theorem Costs.le_trans {r s t : Costs} (hrs : r ≤ s) (hst : s ≤ t) : r ≤ t :=
  ⟨hrs.1.trans hst.1, hrs.2.1.trans hst.2.1, hrs.2.2.1.trans hst.2.2.1,
    hrs.2.2.2.trans hst.2.2.2⟩

theorem Costs.meet_le_left (r s : Costs) : r.meet s ≤ r :=
  ⟨min_le_left _ _, min_le_left _ _, min_le_left _ _, min_le_left _ _⟩

theorem Costs.map_add_le {r s : Costs} (h : r ≤ s) (k : ℕ) :
    r.map (· + k) ≤ s.map (· + k) :=
  ⟨Nat.add_le_add_right h.1 _, Nat.add_le_add_right h.2.1 _,
    Nat.add_le_add_right h.2.2.1 _, Nat.add_le_add_right h.2.2.2 _⟩

/-- Prepend one pair of surviving bits, allowing a pending loss on either clock. -/
def step (x₀ x₁ y₀ y₁ : Bool) (r : Costs) : Costs :=
  let both := r.both + (x₁ != y₁).toNat
  let left := min both (r.left + (x₁ != y₀).toNat)
  let right := min both (r.right + (x₀ != y₁).toNat)
  ⟨both, left, right, min (min left right) (r.neither + (x₀ != y₀).toNat)⟩

private theorem step_mono (x₀ x₁ y₀ y₁ : Bool) {r s : Costs} (h : r ≤ s) :
    step x₀ x₁ y₀ y₁ r ≤ step x₀ x₁ y₀ y₁ s := by
  obtain ⟨hb, hl, hr, hn⟩ := h
  have hb' := Nat.add_le_add_right hb (x₁ != y₁).toNat
  have hl' := min_le_min hb' (Nat.add_le_add_right hl (x₁ != y₀).toNat)
  have hr' := min_le_min hb' (Nat.add_le_add_right hr (x₀ != y₁).toNat)
  exact ⟨hb', hl', hr', min_le_min (min_le_min hl' hr') (Nat.add_le_add_right hn _)⟩

private theorem step_map_add (x₀ x₁ y₀ y₁ : Bool) (c : Costs) (k : ℕ) :
    step x₀ x₁ y₀ y₁ (c.map (· + k)) = (step x₀ x₁ y₀ y₁ c).map (· + k) := by
  simp only [step, Costs.map, add_right_comm _ k, min_add_add_right]

/-- Prepend a finite record to a suffix with the given four costs. -/
def prepend (x y : ℕ → Bool) : ℕ → Costs → Costs
  | 0, c => c
  | i + 1, c => prepend x y i (step (x i) (x (i + 1)) (y i) (y (i + 1)) c)

/-- The empty suffix costs zero even if either loss is still pending. -/
def costs (x y : ℕ → Bool) (i : ℕ) : Costs := prepend x y i ⟨0, 0, 0, 0⟩

/-- Skip a fixed number of original ticks. -/
def shift (s : ℕ) (x : ℕ → Bool) : ℕ → Bool := fun j ↦ x (s + j)

theorem prepend_add (x y : ℕ → Bool) (i j : ℕ) (c : Costs) :
    prepend x y (i + j) c = prepend x y i (prepend (shift i x) (shift i y) j c) := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ, prepend, prepend, ih]
    rfl

theorem prepend_mono (x y : ℕ → Bool) (i : ℕ) {r s : Costs} (h : r ≤ s) :
    prepend x y i r ≤ prepend x y i s := by
  induction i generalizing r s with
  | zero => exact h
  | succ i ih => exact ih (step_mono _ _ _ _ h)

theorem prepend_map_add (x y : ℕ → Bool) (i : ℕ) (c : Costs) (k : ℕ) :
    prepend x y i (c.map (· + k)) = (prepend x y i c).map (· + k) := by
  induction i generalizing c with
  | zero => rfl
  | succ i ih => simp only [prepend, step_map_add, ih]

private def costFor (c : Costs) (d e : Option ℕ) : ℕ :=
  match d, e with
  | none, none => c.both
  | none, some _ => c.left
  | some _, none => c.right
  | some _, some _ => c.neither

private def trial (x : ℕ → Bool) (d : Option ℕ) (j : ℕ) : Bool :=
  match d with
  | none => x (j + 1)
  | some d => dropTick d x j

private def nextLoss : Option ℕ → Option ℕ
  | some (d + 1) => some d
  | _ => none

private theorem trial_shift (x : ℕ → Bool) (d : Option ℕ) (j : ℕ) :
    trial (shift 1 x) (nextLoss d) j = trial x d (1 + j) := by
  rcases d with _ | (_ | d)
  · simp [trial, shift, nextLoss, Nat.add_assoc]
  · simp [trial, shift, nextLoss, dropTick, tick, Nat.add_assoc]
  · simp only [trial, nextLoss, dropTick, Function.comp_apply, tick, shift]
    split_ifs <;> (first | rfl | congr 1; omega)

private theorem step_le (x y : ℕ → Bool) (c : Costs) (d e : Option ℕ) :
    costFor (step (x 0) (x 1) (y 0) (y 1) c) d e ≤
      (trial x d 0 != trial y e 0).toNat + costFor c (nextLoss d) (nextLoss e) := by
  rcases d with _ | (_ | d) <;> rcases e with _ | (_ | e) <;>
    simp only [costFor, step, trial, nextLoss, dropTick, Function.comp_apply, tick, Nat.zero_add,
      Nat.zero_lt_succ, Nat.lt_irrefl, ite_true, ite_false, inf_le_iff] <;> omega

private theorem errors_cons (x y : ℕ → Bool) (i : ℕ) :
    errors (1 + i) x y = (x 0 != y 0).toNat + errors i (shift 1 x) (shift 1 y) := by
  change count _ _ = _ + count _ _
  rw [count_sum, count_sum, Finset.sum_range_add, Finset.sum_range_one]
  congr 1
  cases x 0 <;> cases y 0 <;> simp

private theorem costs_le_aux (x y : ℕ → Bool) (i : ℕ) (d e : Option ℕ) :
    costFor (costs x y i) d e ≤ errors i (trial x d) (trial y e) := by
  induction i generalizing x y d e with
  | zero => cases d <;> cases e <;> exact Nat.zero_le _
  | succ i ih =>
    rw [show i + 1 = 1 + i by omega, errors_cons, costs, prepend_add]
    have hl := step_le x y (costs (shift 1 x) (shift 1 y) i) d e
    have hi := ih (shift 1 x) (shift 1 y) (nextLoss d) (nextLoss e)
    change costFor (prepend (shift 1 x) (shift 1 y) i ⟨0, 0, 0, 0⟩)
      (nextLoss d) (nextLoss e) ≤ errors i
        (fun j ↦ trial (shift 1 x) (nextLoss d) j) (fun j ↦ trial (shift 1 y) (nextLoss e) j) at hi
    simp only [trial_shift] at hi
    exact hl.trans (Nat.add_le_add_left hi _)

/-- The pending-loss cost bounds the distance for every choice of the two losses. -/
theorem costs_le_errors (x y : ℕ → Bool) (i d e : ℕ) :
    (costs x y i).neither ≤ errors i (dropTick d x) (dropTick e y) :=
  costs_le_aux x y i (some d) (some e)

end TDCSG.Walls.DeletedPulse.Threshold
