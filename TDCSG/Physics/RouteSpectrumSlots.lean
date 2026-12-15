/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RouteSpectrumMasks

/-! # Rewriting slots on a rotating hinge -/

@[expose] public section

open Equiv

namespace TDCSG.Physics.RouteSpectrum

open HingeSpin SpinMask

variable {ι J : Type*} [Fintype ι] {N M : ℕ} {R : ℝ}

/-- Signed displacement in one disk's own frame, ignoring the opposite disk. -/
def shift (b : Bool) : Word → ℤ
  | [] => 0
  | (a, k) :: w => (if a = b then k else 0) + shift b w

variable (P : Register ι N M R)

/-- The permutation of input labels. -/
def action : Word → Perm ι
  | [] => 1
  | (b, k) :: w => P.turn b ^ k * action w

theorem eval_action (w : Word) (i : ι) :
    (eval N M R w).1 (P.site i) = P.site (action P w i) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    simp only [eval, Prod.fst_mul, Perm.mul_apply, ih, action]
    simpa only [eval_single] using P.step_zpow b k (action P w i)

/-- Input label at each slot in the frame rotating with the left disk. -/
def contents (w : Word) : Perm ι := (action P w)⁻¹ * P.turn false ^ shift false w

theorem contents_left (w : Word) (k : ℤ) : contents P ((false, k) :: w) = contents P w := by
  simp only [contents, action, shift, ite_true, zpow_add, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left]

theorem active_shift (b : Bool) (i : ι) (k : ℤ) :
    P.active b ((P.turn b ^ k) i) ↔ P.active b i := by
  have h (n : ℕ) (x : ι) : P.active b ((P.turn b ^ n) x) ↔ P.active b x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, P.active_turn, ih]
  cases k with
  | ofNat n => exact h n i
  | negSucc n =>
    rw [zpow_negSucc, Perm.inv_def, ← h (n + 1) ((P.turn b ^ (n + 1)).symm i),
      Equiv.apply_symm_apply]

/-- A right block can only rewrite the slot currently at the joint. -/
theorem contents_right (w : Word) (k : ℤ) (i : ι) (hi : P.active false i)
    (hne : (P.turn false ^ shift false w) i ≠ P.joint) :
    contents P ((true, k) :: w) i = contents P w i := by
  have hn : ¬P.active true ((P.turn false ^ shift false w) i) := fun h ↦
    hne ((P.overlap _).mp ⟨(active_shift P _ _ _).mpr hi, h⟩)
  have hf := Perm.zpow_apply_eq_self_of_apply_eq_self (P.turn_fixed true _ hn) (-k)
  simp only [contents, action, shift, Bool.true_eq_false, ite_false, zero_add,
    mul_inv_rev, Perm.mul_apply, ← zpow_neg, hf]

variable [DecidableEq ι]

/-- The labels arriving at the joint at the end of right blocks. -/
def arrivals : Word → Finset ι
  | [] => ∅
  | (b, k) :: w =>
    if b then insert ((action P ((b, k) :: w)).symm P.joint) (arrivals w) else arrivals w

theorem card_arrivals (w : Word) :
    (arrivals P w).card ≤ (w.filter Prod.fst).length := by
  induction w with
  | nil => exact le_rfl
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    cases b
    · simpa [arrivals] using ih
    simp only [arrivals, ite_true, List.filter_cons, List.length_cons]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

/-- If an input has never arrived from the right, any left slot containing it
must be its initial slot. -/
theorem unmarked_slot (w : Word) (i : ι) (hi : P.active false i)
    (h : contents P w i ∉ arrivals P w) : contents P w i = i := by
  induction w with
  | nil => simp [contents, action, shift]
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    cases b
    · rw [contents_left]
      exact ih (by simpa only [arrivals, Bool.false_eq_true, ite_false, contents_left] using h)
    by_cases hj : (P.turn false ^ shift false w) i = P.joint
    · exact (h (by simp [arrivals, contents, shift, hj, Perm.inv_def])).elim
    rw [contents_right P w k i hi hj]
    apply ih
    simp only [arrivals, ite_true, contents_right P w k i hi hj, Finset.mem_insert,
      not_or] at h
    exact h.2

/-- A nonjoint right input with no arrival has undergone only right rotations. -/
theorem unmarked_action (w : Word) (i : ι) (hi : ¬P.active false i)
    (h : i ∉ arrivals P w) : action P w i = (P.turn true ^ shift true w) i := by
  have hn (v : Word) (hv : i ∉ arrivals P v) : ¬P.active false (action P v i) := by
    intro ha
    let x := (P.turn false ^ shift false v).symm (action P v i)
    have hx : P.active false x := (active_shift P false _ (shift false v)).mp
      (by simpa only [x, Equiv.apply_symm_apply] using ha)
    have he : contents P v x = i := by simp [contents, x, Perm.inv_def]
    have hxi : i = x := he.symm.trans (unmarked_slot P v x hx (by rwa [he]))
    exact hi (hxi.symm ▸ hx)
  induction w with
  | nil => simp [action, shift]
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    cases b
    · have hv : i ∉ arrivals P w := h
      rw [action, Perm.mul_apply,
        Perm.zpow_apply_eq_self_of_apply_eq_self (P.turn_fixed false _ (hn w hv)) k, ih hv]
      simp [shift]
    simp only [arrivals, ite_true, Finset.mem_insert, not_or] at h
    simp only [action, Perm.mul_apply, ih h.2, shift, ite_true, zpow_add]

omit [Fintype ι] in
private def score (a b : ι) (p : Perm ι) : ℕ :=
  if p a = a ∧ p b = b then 0 else 1 + (if p a = b then 1 else 0) + (if p b = a then 1 else 0)

omit [Fintype ι] in
private theorem score_step (p q : Perm ι) (a b : ι) (hne : a ≠ b)
    (h : p a = q a ∨ p b = q b) : score a b q ≤ score a b p + 1 := by
  have hq := q.injective.ne hne
  unfold score
  split_ifs <;> grind

variable [Fintype J]

private theorem sum_score (key : J × Bool ↪ ι)
    (hkey : ∀ j b, P.active false (key (j, b))) (w : Word) :
    ∑ j, score (key (j, false)) (key (j, true)) (contents P w) ≤
      (w.filter Prod.fst).length := by
  classical
  induction w with
  | nil => simp [score, contents, action, shift]
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    cases b
    · simpa only [List.filter_cons, Bool.false_eq_true, ite_false, contents_left] using ih
    simp only [List.filter_cons, ite_true, List.length_cons]
    let p := contents P w
    let q := contents P ((true, k) :: w)
    let a := fun j b ↦ key (j, b)
    let f := P.turn false ^ shift false w
    have same (j : J) (b : Bool) (h : f (a j b) ≠ P.joint) : q (a j b) = p (a j b) :=
      contents_right P w k _ (hkey j b) h
    by_cases h : ∃ j b, f (a j b) = P.joint
    · obtain ⟨j, b, hb⟩ := h
      have hstep : score (a j false) (a j true) q ≤ score (a j false) (a j true) p + 1 := by
        refine score_step _ _ _ _ (key.injective.ne (by simp)) ?_
        cases b
        · exact .inr (same j true fun e ↦ (by decide : true ≠ false)
            (Prod.mk.inj (key.injective (f.injective (e.trans hb.symm)))).2).symm
        exact .inl (same j false fun e ↦ Bool.false_ne_true
          (Prod.mk.inj (key.injective (f.injective (e.trans hb.symm)))).2).symm
      have he : ∀ j' ≠ j, ∀ b', q (a j' b') = p (a j' b') := fun j' hj b' ↦
        same j' b' fun e ↦ hj (Prod.mk.inj (key.injective (f.injective (e.trans hb.symm)))).1
      refine le_trans ?_ (Nat.succ_le_succ ih)
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add _ (fun j ↦ score (a j false) (a j true) p) (Finset.mem_univ j)]
      have hsum : ∑ i ∈ Finset.univ.erase j, score (a i false) (a i true) q =
          ∑ i ∈ Finset.univ.erase j, score (a i false) (a i true) p := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [score, he i (Finset.mem_erase.mp hi).1]
      exact Nat.add_le_add hsum.le hstep
    push Not at h
    refine le_trans ?_ (ih.trans (Nat.le_succ _))
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change score (a i false) (a i true) q ≤ score (a i false) (a i true) p
    simp only [score, same i false (h i false), same i true (h i true), le_refl]

omit [DecidableEq ι] in
/-- If the target in the rotating left frame exchanges disjoint pairs, each pair
costs at least three right blocks. No assumption on alternation or exponent size. -/
theorem three_per_swap (key : J × Bool ↪ ι)
    (hkey : ∀ j b, P.active false (key (j, b))) (w : Word)
    (h : ∀ j b, (eval N M R w).1 (P.site (key (j, b))) =
      P.site ((P.turn false ^ shift false w) (key (j, !b)))) :
    3 * Fintype.card J ≤ (w.filter Prod.fst).length := by
  classical
  have he (j : J) (b : Bool) : contents P w (key (j, b)) = key (j, !b) := by
    rw [contents, Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_eq]
    apply P.injective
    rw [← eval_action, h, Bool.not_not]
  have hs (j : J) : score (key (j, false)) (key (j, true)) (contents P w) = 3 := by
    simp [score, he, key.injective.eq_iff]
  have ht := sum_score P key hkey w
  simpa only [hs, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] using ht

end TDCSG.Physics.RouteSpectrum
end
