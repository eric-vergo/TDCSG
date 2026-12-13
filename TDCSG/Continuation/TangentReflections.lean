/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Tangent

/-!
# A missed infimum with finite-order generators

Replace the infinite-order turn by a pair of reflections at the same center.
Their product realizes the original turn at exactly the same cost.
-/

@[expose] public section

open scoped ComplexConjugate ENNReal

namespace TDCSG.Continuation.Tangent.Reflections

noncomputable section

/-- The two left letters are now independent involutions. -/
def act : Step → ℂ → ℂ
  | .a => conj
  | .aInv => fun z ↦ q * conj z
  | .c => disks.act .c
  | .cInv => disks.act .cInv

theorem involutive (i : Step) (h : i.center = 0) : Function.Involutive (act i) := by
  intro z
  cases i <;> simp [Step.center, act, ← mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h ⊢

def system : System Step ℂ where
  act := act
  cost := disks.cost
  back i := if i.center = 0 then i else i.back
  cost_nonneg := disks.cost_nonneg
  continuous_cost := disks.continuous_cost
  isometry i := by
    cases i with
    | a | aInv =>
      apply Isometry.of_dist_eq
      intro x y
      simp [act, dist_eq_norm, ← mul_sub, ← map_sub]
    | c => exact disks.isometry .c
    | cInv => exact disks.isometry .cInv
  undo i z := by
    split
    · exact involutive i (by assumption) z
    · cases i with
      | a | aInv => contradiction
      | c => exact disks.undo .c z
      | cInv => exact disks.undo .cInv z
  reverse_cost i z := by
    cases i <;> simp [act, disks, Step.center, Step.unit, Step.back, turn]

def expand : Step → List Step
  | .a => [.a, .aInv]
  | .aInv => [.aInv, .a]
  | .c => [.c]
  | .cInv => [.cInv]

theorem simulate (w : List Step) (z : ℂ) :
    system.run (w.flatMap expand) z = disks.run w z ∧
    system.price (w.flatMap expand) z = disks.price w z := by
  induction w generalizing z with
  | nil => exact ⟨rfl, rfl⟩
  | cons i w ih =>
    have he : system.run (expand i) z = disks.act i z := by
      cases i <;> simp [expand, System.run, system, act, disks, turn, Step.center, Step.unit]
    have hp : system.price (expand i) z = disks.cost i z := by
      cases i <;> simp [expand, System.price, system, act, disks, Step.center]
    rw [List.flatMap_cons, System.run_append, System.price_append, he, hp,
      (ih _).1, (ih _).2, System.run, System.price]
    exact ⟨rfl, rfl⟩

private theorem orbit (w : List Step) (k : ℤ)
    (hw : system.price w (q ^ k * seed) ≤ 9 / 10) :
    ‖system.run w (q ^ k * seed)‖ = 1 / 10 := by
  induction w generalizing k with
  | nil => simp [System.run, norm_zpow, norm_seed]
  | cons i w ih =>
    rw [System.price, max_le_iff] at hw
    rw [System.run]
    obtain ⟨hc, ht⟩ := hw
    have he : conj (q ^ k * seed) = q ^ (-k) * seed := by
      have h : conj seed = seed := by apply Complex.ext <;> simp [seed]
      rw [map_mul, map_zpow₀, inv_q, h, inv_zpow, zpow_neg]
    cases i with
    | a =>
      change system.price w (conj _) ≤ _ at ht
      rw [he] at ht
      change ‖system.run w (conj _)‖ = _
      rw [he]
      exact ih _ ht
    | aInv =>
      have ha : system.act .aInv (q ^ k * seed) = q ^ (1 + -k) * seed := by
        simp [system, act, he, zpow_add₀ q_ne_zero, mul_assoc]
      rw [ha] at ht ⊢
      exact ih _ ht
    | c | cInv => exact False.elim ((no_switch k).not_ge hc)

theorem missed_endpoint (w : List Step) (h : system.run w seed = shift seed) :
    9 / 10 < system.price w seed := by
  by_contra! hc
  have he := orbit w 0 (by simpa using hc)
  simp only [zpow_zero, one_mul, h] at he
  exact shift_outside.ne he.symm

theorem exists_below {s : ℝ} (hs : 9 / 10 < s) :
    ∃ w, system.run w = shift ∧ system.price w seed < s := by
  obtain ⟨w, he, hw⟩ := Tangent.exists_below hs
  exact ⟨w.flatMap expand, (funext fun z ↦ (simulate w z).1).trans he,
    by rwa [(simulate w seed).2]⟩

theorem bounded_witness {s : ℝ} (hs : 9 / 10 < s) :
    ∃ w, system.run w = shift ∧ system.price w seed < s ∧
      ∀ v : List Step, v <+: w → ‖system.run v seed‖ < 2 :=
  bounded_of_exists system (fun _ _ ↦ rfl)
    (by intro i; cases i <;> simp [system, Step.center, Step.back]) exists_below hs

theorem radius_and_endpoint :
    system.radius shift seed = ENNReal.ofReal (9 / 10) ∧
    system.endpoint seed (shift seed) = ENNReal.ofReal (9 / 10) :=
  infima system exists_below missed_endpoint

theorem finite_order (i : Step) : ∃ n : ℕ, 0 < n ∧ (system.act i)^[n] = id := by
  have h (v : ℂ) (hv : v ^ 8 = 1) : (turn v 1)^[8] = id := by
    have he (k : ℕ) (z : ℂ) : (turn v 1)^[k] z = turn (v ^ k) 1 z := by
      induction k with
      | zero => simp [turn]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ']
        simp [turn, mul_assoc]
    funext z
    simp [he, hv, turn]
  have hb : b ^ 8 = 1 := by rw [← order_b, pow_orderOf_eq_one]
  cases i with
  | a => exact ⟨2, by decide, funext (involutive .a rfl)⟩
  | aInv => exact ⟨2, by decide, funext (involutive .aInv rfl)⟩
  | c => exact ⟨8, by decide, h b hb⟩
  | cInv => exact ⟨8, by decide, h (conj b) (by rw [← map_pow, hb, map_one])⟩

end
end TDCSG.Continuation.Tangent.Reflections

end
