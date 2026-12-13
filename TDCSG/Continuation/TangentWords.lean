/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.TangentTurns

/-!
# Word witnesses for conjugated disk turns
-/

@[expose] public section

open scoped ComplexConjugate

namespace TDCSG.Continuation.Tangent

noncomputable section

/-- Two turns, each available in both directions. -/
inductive Step
  | a | aInv | c | cInv

instance : Finite Step := Set.finite_univ_iff.mp (by
  refine (Set.finite_singleton Step.cInv |>.insert Step.c |>.insert Step.aInv
    |>.insert Step.a).subset ?_
  rintro (_ | _ | _ | _) _ <;> simp)

def Step.center : Step → ℂ
  | .a | .aInv => 0
  | .c | .cInv => 1

def Step.unit : Step → ℂ
  | .a => q
  | .aInv => conj q
  | .c => b
  | .cInv => conj b

def Step.back : Step → Step
  | .a => .aInv
  | .aInv => .a
  | .c => .cInv
  | .cInv => .c

@[simp] theorem Step.norm_unit (i : Step) : ‖i.unit‖ = 1 := by cases i <;> simp [unit]

def turn (v u z : ℂ) : ℂ := u + v * (z - u)

theorem undo_turn {v : ℂ} (hv : ‖v‖ = 1) (u z : ℂ) : turn (conj v) u (turn v u z) = z := by
  simp [turn, ← mul_assoc, mul_comm (conj v) v, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hv]

/-- Actual circular activation regions of equal radius about zero and one. -/
def disks : System Step ℂ where
  act i := turn i.unit i.center
  back := Step.back
  cost i x := ‖x - i.center‖
  cost_nonneg _ _ := norm_nonneg _
  continuous_cost _ := by fun_prop
  isometry i := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, show turn i.unit i.center x - turn i.unit i.center y =
      i.unit * (x - y) by unfold turn; ring, norm_mul, i.norm_unit, one_mul, dist_eq_norm]
  undo i x := by
    rw [show i.back.center = i.center by cases i <;> rfl,
      show i.back.unit = conj i.unit by cases i <;> simp [Step.back, Step.unit]]
    exact undo_turn i.norm_unit _ _
  reverse_cost i x := by
    rw [show i.back.center = i.center by cases i <;> rfl]
    simp [turn]

theorem q_ne_zero : q ≠ 0 := norm_pos_iff.mp (by simp)

theorem inv_q : conj q = q⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_q]
  simp

private theorem repeat_left (i : Step) (hi : i.center = 0) (n : ℕ) (x : ℂ) :
    disks.run (List.replicate n i) x = i.unit ^ n * x ∧
    disks.price (List.replicate n i) x ≤ ‖x‖ := by
  induction n generalizing x with
  | zero => simp [System.run, System.price]
  | succ n ih =>
    rw [List.replicate_succ, System.run, System.price, (ih _).1, max_le_iff]
    refine ⟨?_, ?_, (ih _).2.trans ?_⟩ <;>
      simp [disks, turn, hi, pow_succ, mul_assoc]

theorem spin (k : ℤ) :
    ∃ w, ∀ x, disks.run w x = q ^ k * x ∧ disks.price w x ≤ ‖x‖ := by
  cases k with
  | ofNat n => exact ⟨_, fun x ↦ by simpa [Step.unit] using repeat_left .a rfl n x⟩
  | negSucc n =>
    refine ⟨List.replicate (n + 1) .aInv, fun x ↦ ?_⟩
    simpa [Step.unit, inv_q, zpow_negSucc] using repeat_left .aInv rfl (n + 1) x

/-- Strict realization of a prescribed global motion starting from a single seed. -/
def Realizes (s : ℝ) (x : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ w, disks.run w = f ∧ disks.price w x < s

theorem Realizes.comp {s : ℝ} {x : ℂ} {f g : ℂ → ℂ}
    (hf : Realizes s x f) (hg : Realizes s (f x) g) : Realizes s x (g ∘ f) := by
  obtain ⟨v, rfl, hv⟩ := hf
  obtain ⟨w, rfl, hw⟩ := hg
  exact ⟨v ++ w, funext (disks.run_append v w),
    by rw [System.price_append]; exact max_lt hv hw⟩

/-- Conjugating by a left spin costs at most the input and output norms
and the distance to the conjugated center. -/
theorem realize_turn {s : ℝ} {x u : ℂ} (i : Step) (hi : i.center = 1)
    (hu : ∃ k : ℤ, u = q ^ k)
    (hx : ‖x‖ < s) (hd : ‖x - u‖ < s) (hy : ‖turn i.unit u x‖ < s) :
    Realizes s x (turn i.unit u) := by
  obtain ⟨k, rfl⟩ := hu
  obtain ⟨v, hv⟩ := spin (-k)
  obtain ⟨w, hw⟩ := spin k
  have he (z : ℂ) : q ^ k * disks.act i (disks.run v z) = turn i.unit (q ^ k) z := by
    rw [(hv z).1, zpow_neg]
    change q ^ k * turn i.unit i.center _ = _
    rw [hi]
    unfold turn
    have hne := zpow_ne_zero k q_ne_zero
    field_simp
  refine ⟨v ++ i :: w, ?_, ?_⟩
  · funext z
    rw [System.run_append, System.run, (hw _).1, he]
  rw [System.price_append, System.price]
  refine max_lt ((hv x).2.trans_lt hx) (max_lt ?_ ((hw _).2.trans_lt ?_))
  · change ‖disks.run v x - i.center‖ < s
    rw [hi, (hv x).1, ← one_mul (‖_‖), ← show ‖q ^ k‖ = 1 by simp [norm_zpow],
      ← norm_mul, mul_sub, ← mul_assoc, ← zpow_add₀ q_ne_zero, add_neg_cancel, zpow_zero,
      one_mul, mul_one]
    exact hd
  · rwa [← he, norm_mul, norm_zpow, norm_q, one_zpow, one_mul] at hy

end
end TDCSG.Continuation.Tangent

end
