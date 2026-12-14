/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SpinLift

/-!
# Mixed-order disk words and transported spin signs

The word uses integer powers of the two path-selected lifted rotations. A full turn acts
as a closed disk sign, and evaluating a conjugated full turn tests the transported disk.
-/

@[expose] public section

open Equiv TDCSG.Family Metric Set

namespace TDCSG.Physics.SpinMask

/-- A block specifies the right disk by `true` and a signed number of turns. -/
abbrev Block := Bool × ℤ

/-- Disk words are written in multiplication order, so the rightmost block acts first. -/
abbrev Word := List Block

/-- A simultaneous plane and spin permutation. -/
abbrev Lift := Perm ℂ × Perm SpinBundle

noncomputable section

/-- Choose the centre of a block. -/
def center (b : Bool) : ℂ := if b then rightCenter else leftCenter

/-- The actual lifted disk generator of the specified order. -/
def gate (N M : ℕ) (R : ℝ) (b : Bool) : Lift :=
  spinLiftGenerator (if b then M else N) R (center b)

/-- Evaluate a list of signed blocks on both the plane and the lifted bundle. -/
def eval (N M : ℕ) (R : ℝ) : Word → Lift
  | [] => 1
  | (b, k) :: w => gate N M R b ^ k * eval N M R w

/-- Reverse the word and each of its signed powers. -/
def undo (w : Word) : Word := w.reverse.map fun (b, k) ↦ (b, -k)

variable {N M : ℕ} {R : ℝ}

@[simp] theorem eval_nil : eval N M R [] = 1 := rfl

@[simp] theorem eval_single (b : Bool) (k : ℤ) :
    eval N M R [(b, k)] = gate N M R b ^ k := by simp [eval]

@[simp] theorem eval_append (u v : Word) :
    eval N M R (u ++ v) = eval N M R u * eval N M R v := by
  induction u with
  | nil => simp
  | cons p u ih =>
    obtain ⟨b, k⟩ := p
    simp [eval, ih, mul_assoc]

@[simp] theorem eval_undo (u : Word) : eval N M R (undo u) = (eval N M R u)⁻¹ := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    obtain ⟨b, k⟩ := p
    rw [show undo ((b, k) :: u) = undo u ++ [(b, -k)] by simp [undo],
      eval_append, eval_single, ih, eval, mul_inv_rev, zpow_neg]

@[simp] theorem gate_false (N M : ℕ) (R : ℝ) :
    gate N M R false = spinLiftGenerator N R leftCenter := rfl

@[simp] theorem gate_true (N M : ℕ) (R : ℝ) :
    gate N M R true = spinLiftGenerator M R rightCenter := rfl

theorem gate_fst (hR : 0 ≤ R) (b : Bool) :
    (gate N M R b).1 = diskPerm (if b then M else N) (center b) R :=
  spinPerm_encode _ _ hR

/-- Project a signed power onto the actual plane power. -/
theorem gate_zpow_fst (hR : 0 ≤ R) (b : Bool) (k : ℤ) :
    (gate N M R b ^ k).1 = diskPerm (if b then M else N) (center b) R ^ k := by
  change MonoidHom.fst _ _ (gate N M R b ^ k) = _
  rw [map_zpow]
  exact congrArg (· ^ k) (gate_fst hR b)

/-- Project a signed power onto the corresponding bundle power. -/
theorem gate_zpow_snd (b : Bool) (k : ℤ) :
    (gate N M R b ^ k).2 = (gate N M R b).2 ^ k := by
  change MonoidHom.snd (Perm ℂ) (Perm SpinBundle) (gate N M R b ^ k) = _
  rw [map_zpow]
  rfl

private def respects (g : Lift) : Prop :=
  (∀ x : SpinBundle, (g.2 x).1 = g.1 x.1) ∧
    Commute g.2 (signPerm univ)

private theorem respects_mul {g h : Lift} (hg : respects g) (hh : respects h) :
    respects (g * h) :=
  ⟨fun x ↦ by simp only [Prod.snd_mul, Prod.fst_mul, Perm.mul_apply, hg.1, hh.1],
    hg.2.mul_left hh.2⟩

private theorem respects_inv {g : Lift} (hg : respects g) : respects g⁻¹ := by
  refine ⟨fun x ↦ ?_, hg.2.inv_left⟩
  apply g.1.injective
  change g.1 ((g.2.symm x).1) = g.1 (g.1.symm x.1)
  rw [← hg.1, g.2.apply_symm_apply, g.1.apply_symm_apply]

private theorem respects_gate (b : Bool) : respects (gate N M R b) := by
  simp only [gate, spinLiftGenerator]
  refine ⟨fun x ↦ rfl, ?_⟩
  apply Perm.ext
  rintro ⟨z, v⟩
  simp [Perm.mul_apply, Matrix.mulVec_neg]

private theorem respects_eval (u : Word) : respects (eval N M R u) := by
  have h₁ : respects (1 : Lift) := ⟨fun _ ↦ rfl, Commute.one_left _⟩
  have hp (g : Lift) (hg : respects g) (k : ℕ) : respects (g ^ k) := by
    induction k with
    | zero => simpa using h₁
    | succ k ih => exact pow_succ g k ▸ respects_mul ih hg
  induction u with
  | nil => exact h₁
  | cons p u ih =>
    obtain ⟨b, k⟩ := p
    apply respects_mul _ ih
    cases k with
    | ofNat k => exact hp _ (respects_gate b) k
    | negSucc k => exact respects_inv (hp _ (respects_gate b) (k + 1))

/-- The base component of the lifted word is its actual disk action. -/
theorem eval_fst (u : Word) (x : SpinBundle) :
    ((eval N M R u).2 x).1 = (eval N M R u).1 x.1 :=
  (respects_eval u).1 x

/-- Perform a full turn after the access word, and undo that word. -/
def test (b : Bool) (order : ℕ) (u : Word) : Word :=
  undo u ++ [(b, (order : ℤ))] ++ u

/-- The sign of a conjugated full turn is exactly the transported closed-disk test. -/
theorem eval_test (hR : 0 < R) (b : Bool) (hb : (if b then M else N) ≠ 0) (u : Word) :
    eval N M R (test b (if b then M else N) u) =
      (1, signPerm {z | (eval N M R u).1 z ∈ closedBall (center b) R}) := by
  classical
  let g := eval N M R u
  have hg := respects_eval (N := N) (M := M) (R := R) u
  have full : gate N M R b ^ (if b then M else N) = (1, signPerm (closedBall (center b) R)) :=
    spinLiftGenerator_pow hb hR _
  simp only [test, eval_append, eval_undo, eval_single, zpow_natCast, full]
  change g⁻¹ * (1, signPerm (closedBall (center b) R)) * g = _
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Prod.ext
  · simp
  · apply Perm.ext
    rintro ⟨z, v⟩
    simp only [Prod.snd_mul, Perm.mul_apply, signPerm_apply, Set.mem_ofPred_eq]
    rw [show (g.2 (z, v)).1 = (eval N M R u).1 z from hg.1 _]
    split_ifs with hz
    · have hn := congrArg (fun f : Perm SpinBundle ↦ f (z, v)) hg.2.eq
      simpa only [Perm.mul_apply, signPerm_apply, mem_univ, ite_true, hg.1] using hn.symm
    · exact Prod.ext (hg.1 (z, v)).symm rfl

/-- Signed inverse and positive completion modulo the order differ by a full-turn disk sign. -/
theorem positive_completion (hR : 0 < R) (b : Bool) (hb : (if b then M else N) ≠ 0) (k : ℤ) :
    gate N M R b ^ ((if b then (M : ℤ) else (N : ℤ)) - k) =
      (1, signPerm (closedBall (center b) R)) * gate N M R b ^ (-k) := by
  rw [sub_eq_add_neg, zpow_add, ← show ((if b then M else N : ℕ) : ℤ) =
    (if b then (M : ℤ) else (N : ℤ)) by cases b <;> rfl, zpow_natCast,
    show gate N M R b ^ (if b then M else N) = _ from spinLiftGenerator_pow hb hR _]

end
end TDCSG.Physics.SpinMask
end
