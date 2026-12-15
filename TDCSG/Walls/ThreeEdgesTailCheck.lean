/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.DeletedThreshold

/-!
# Finite four-cost certificates for orders nine and ten
-/

@[expose] public section

namespace TDCSG.Walls.DeletedPulse

open EdgeCrossover (AdmissibleWidth candidates mem_candidates pulse)
open Threshold (Costs costs prepend shift step)

namespace ThreeEdges

/-- Componentwise minimum of suffix costs normalized by two errors per eight ticks. -/
def tailPotential (x y : ℕ → Bool) (base : ℕ) : ℕ → Costs
  | 0 => costs x y base
  | k + 1 => (tailPotential x y base k).meet
      ((costs x y (base + 8 * (k + 1))).map (· - 2 * (k + 1)))

theorem tailPotential_le (x y : ℕ → Bool) (base k : ℕ) :
    tailPotential x y base k ≤ costs x y base := by
  induction k with
  | zero => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ k ih => exact Costs.le_trans (Costs.meet_le_left _ _) ih

/-- First budget at which the linear duration holds for this new order. -/
def startingBudget (m : ℕ) : ℕ := if m = 9 then 5 else 7

/-- Initial separation and the gain under an eight-tick extension. -/
def tailCertificate (m : ℕ) (x y : ℕ → Bool) : Prop :=
  let base := 8 * startingBudget m + 11
  let P := tailPotential x y base 6
  2 * startingBudget m + 1 ≤ P.neither ∧
    P.map (· + 2) ≤ prepend x y 8 (tailPotential (shift 8 x) (shift 8 y) base 6)

private instance (m : ℕ) (x y : ℕ → Bool) : Decidable (tailCertificate m x y) := by
  unfold tailCertificate
  infer_instance

-- The four registers use subtraction-based minimum during kernel reduction.
private def prependFast (x y : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Costs
  | 0, p, q, s, r => ⟨p, q, s, r⟩
  | i + 1, p, q, s, r =>
    let p' := p + (x (i + 1) != y (i + 1)).toNat
    let q' := smaller p' (q + (x (i + 1) != y i).toNat)
    let s' := smaller p' (s + (x i != y (i + 1)).toNat)
    prependFast x y i p' q' s' (smaller (smaller q' s') (r + (x i != y i).toNat))

private theorem prependFast_eq (x y : ℕ → Bool) (i p q s r : ℕ) :
    prependFast x y i p q s r = prepend x y i ⟨p, q, s, r⟩ := by
  have hmin (a b : ℕ) : smaller a b = min a b := by unfold smaller; omega
  induction i generalizing p q s r with
  | zero => rfl
  | succ i ih => simp only [prependFast, prepend, step, hmin, ih]

private def potentialFast (x y : ℕ → Bool) (base : ℕ) : ℕ → Costs
  | 0 => prependFast x y base 0 0 0 0
  | k + 1 => (potentialFast x y base k).meet
      ((prependFast x y (base + 8 * (k + 1)) 0 0 0 0).map (· - 2 * (k + 1)))

private theorem potentialFast_eq (x y : ℕ → Bool) (base k : ℕ) :
    potentialFast x y base k = tailPotential x y base k := by
  induction k with
  | zero => simp [potentialFast, tailPotential, prependFast_eq, costs]
  | succ k ih => simp only [potentialFast, tailPotential, prependFast_eq, ih, costs]

private def tailCheckPair (m : ℕ) (x y : ℕ → Bool) : Bool :=
  let base := 8 * startingBudget m + 11
  let P := potentialFast x y base 6
  let Q := potentialFast (shift 8 x) (shift 8 y) base 6
  decide (2 * startingBudget m + 1 ≤ P.neither ∧
    P.map (· + 2) ≤ prependFast x y 8 Q.both Q.left Q.right Q.neither)

private theorem tailCheckPair_iff (m : ℕ) (x y : ℕ → Bool) :
    tailCheckPair m x y = true ↔ tailCertificate m x y := by
  simp only [tailCheckPair, decide_eq_true_eq, tailCertificate, prependFast_eq, potentialFast_eq]

private def tailCheck (n m : ℕ) : Bool :=
  (candidates n).all fun (n', u, a) ↦ n' != n ||
    (candidates m).all fun (m', v, b) ↦ m' != m ||
      tailCheckPair m (pulse n u a) (pulse m v b)

set_option maxHeartbeats 60000000 in
-- Kernel reduction checks seven suffix horizons for each canonical width and phase pair.
set_option maxRecDepth 4096 in
private theorem tailCheck_eq {n m : ℕ} (hn : 3 ≤ n) (hnm : n < m) (hm : 9 ≤ m)
    (hm' : m ≤ 10) : tailCheck n m = true := by
  interval_cases m <;> interval_cases n <;> decide +kernel

private theorem phase_mod (n u a : ℕ) : pulse n u (a % n) = pulse n u a := by
  funext i
  simp [pulse, Nat.add_mod_mod]

/-- The finite test covers every admissible phase and width of the two orders. -/
theorem pulse_tailCertificate {n m u v : ℕ} (hn : 3 ≤ n) (hnm : n < m)
    (hm : 9 ≤ m) (hm' : m ≤ 10) (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v)
    (a b : ℕ) : tailCertificate m (pulse n u a) (pulse m v b) := by
  have h := tailCheck_eq hn hnm hm hm'
  simp only [tailCheck, List.all_eq_true] at h
  have h₁ := h _ (mem_candidates.mpr ⟨hn, le_rfl, hu, Nat.mod_lt a (by omega)⟩)
  simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at h₁
  have h₂ := h₁ _ (mem_candidates.mpr ⟨by omega, le_rfl, hv, Nat.mod_lt b (by omega)⟩)
  simpa only [bne_self_eq_false, Bool.false_or, tailCheckPair_iff, phase_mod] using h₂

end ThreeEdges

end TDCSG.Walls.DeletedPulse
