/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TetrahedronDisk

/-!
# Signed cyclic powers on a strict contact register

Every fibre can carry its own wrap sign. The plane projections still average
to the three table kernels. A full lap has the prescribed sign on all spinors.
-/

@[expose] public noncomputable section

open Equiv Fintype Metric Set TDCSG.Family TDCSG.Physics.SpinMask
namespace TDCSG.Physics.SpinWrap

variable {m n k : ℕ} [NeZero m] {r : ℝ}

private theorem single (P : Contact m n r) (hr : 0 < r) (hn : n ≠ 0)
    (i : NonzeroLabel m) : ∃ w : Word, ∀ j v, (eval m n r w).2 (P.frame (.inr j) v) =
      P.frame (.inr j) (if j = i then -v else v) := by
  let u := commuteWord n i.val.val
  refine ⟨undo u ++ [(true, (n : ℤ))] ++ u, fun j v ↦ ?_⟩
  rw [eval_append, eval_append, eval_single, zpow_natCast, gate_true, spinLiftGenerator_pow hn hr,
    eval_undo, Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, Perm.mul_apply, Perm.mul_apply,
    Perm.inv_eq_iff_eq, P.cycle_action hr.le, P.cycle_action hr.le]
  by_cases h : j = i
  · subst j
    have hi : cycle i (.inr i) = .inl false := by simp [cycle, swap_apply_def]
    have hm : P.site 0 ∈ closedBall rightCenter r := mem_closedBall.mpr ((P.mark _).mpr rfl).le
    simp [hi, Contact.frame, hm]
  · have hi : cycle i (.inr j) = .inr j := by simp [cycle, swap_apply_def, h]
    have hj : (P.frame (.inr j) v).1 ∉ closedBall rightCenter r := by
      rw [P.frame_fst hr.le]
      exact mem_closedBall.not.mpr
        (fun he ↦ j.property ((P.mark _).mp (lt_of_le_of_ne he (P.clear _))))
    rw [hi, ite_eq_right h, signPerm_apply]
    simp [hj]

private theorem masks (P : Contact m n r) (hr : 0 < r) (hn : n ≠ 0)
    (I : Finset (NonzeroLabel m)) : ∃ w : Word, ∀ j v, (eval m n r w).2 (P.frame (.inr j) v) =
      P.frame (.inr j) (if j ∈ I then -v else v) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert i I hi ih =>
    obtain ⟨u, hu⟩ := single P hr hn i
    obtain ⟨w, hw⟩ := ih
    refine ⟨u ++ w, fun j v ↦ ?_⟩
    by_cases h : j = i <;> simp [hw, hu, h, hi]

/-- Arbitrary signed permutation of the working labels with one common disk word. -/
theorem signed (P : Contact m n r) (hr : 0 < r) (hn : n ≠ 0)
    (σ : Perm (NonzeroLabel m)) (p : NonzeroLabel m → Bool) :
    ∃ w : Word, ∀ i v, (eval m n r w).2 (P.frame (.inr i) v) =
      P.frame (.inr (σ i)) (if p i then -v else v) := by
  obtain ⟨u, hu⟩ := P.compile hr.le σ
  obtain ⟨w, hw⟩ := masks P hr hn (Finset.univ.filter fun i ↦ p i)
  refine ⟨u ++ w, fun i v ↦ ?_⟩
  rw [eval_append, Prod.snd_mul, Perm.mul_apply, hw, hu]
  simp [spareExtension]

variable [NeZero k] {A : Type*}

private theorem crosses (i : ZMod k) {j : ℕ} (hj : j < k) :
    i + j + 1 = 0 ↔ i.val + j + 1 = k := by
  have he : i + j + 1 = ((i.val + j + 1 : ℕ) : ZMod k) := by simp
  rw [he, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h ↦ Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by have := i.val_lt; omega),
    fun h ↦ h.symm ▸ dvd_refl _⟩

/-- One word implements all powers through a full lap, including the signed seam. -/
theorem cycle_powers (P : Contact m n r) (hr : 0 < r) (hn : n ≠ 0)
    (e : A × ZMod k ≃ NonzeroLabel m) (p : A → Bool) :
    ∃ w : Word, ∀ (j : ℕ), j ≤ k → ∀ (a : A) (i : ZMod k) v,
      ((eval m n r w).2 ^ j) (P.frame (.inr (e (a, i))) v) =
        P.frame (.inr (e (a, i + j))) (if p a ∧ k ≤ i.val + j then -v else v) := by
  let σ := e.permCongr (prodCongr (Equiv.refl A) (Equiv.addRight 1))
  obtain ⟨w, hw⟩ := signed P hr hn σ fun t ↦
    p (e.symm t).1 && decide ((e.symm t).2 + 1 = 0)
  have step (a : A) (i : ZMod k) (v : SpinFiber) :
      (eval m n r w).2 (P.frame (.inr (e (a, i))) v) =
        P.frame (.inr (e (a, i + 1))) (if p a ∧ i + 1 = 0 then -v else v) := by
    simp [hw, σ]
  refine ⟨w, fun j hj a i v ↦ ?_⟩
  induction j with
  | zero => simp [i.val_lt.not_ge]
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), step]
    simp only [crosses i hj, Nat.cast_succ, ← add_assoc]
    by_cases h : p a
    · simp only [h, true_and]
      split_ifs <;> first | rfl | omega
    · simp [h]

open Tetrahedron

variable (A H : Type*) [AddGroup A] [Fintype A] [Fintype H] [Nonempty H] [DecidableEq A]

local instance : NeZero (card (A × H)) := ⟨Fintype.card_ne_zero⟩

/-- On the same contact and registration as the unsigned cyclic average, each label
has a chosen return sign. Plane readout has the identical projection for every sign choice. -/
theorem disk (P : Contact m n r) (hr : 0 < r) (hn : n ≠ 0)
    (e : State A H ≃ NonzeroLabel m) (i : Colour) (p : A → Bool) :
    ∃ w : Word,
      (∀ x v, ((eval m n r w).2 ^ card (A × H)) (P.frame (.inr (e x)) v) =
        P.frame (.inr (e x)) (if p (label i x) then -v else v)) ∧
      ∀ x y v, projection A H i x y =
        (∑ j : ZMod (card (A × H)), if
          (((eval m n r w).2 ^ j.val) (P.frame (.inr (e x)) v)).1 =
            P.site (e y).val then (1 : ℚ) else 0) / card (A × H) := by
  classical
  let b : A × H ≃ ZMod (card (A × H)) := equivOfCardEq (ZMod.card _).symm
  let c := (chart A H i).trans (prodCongr (Equiv.refl A) b)
  let f := c.symm.trans e
  obtain ⟨w, hw⟩ := cycle_powers P hr hn f p
  have hc (x : State A H) : (c x).1 = label i x := rfl
  have he (x : State A H) : e x = f (c x) := by simp [f]
  refine ⟨w, ?_, ?_⟩
  · intro x v
    rw [he, hw _ le_rfl, ZMod.natCast_self, add_zero, hc, if_congr (and_iff_left
      (Nat.le_add_left _ _)) rfl rfl]
    rfl
  · intro x y v
    have eq (j : ZMod (card (A × H))) :
        (((eval m n r w).2 ^ j.val) (P.frame (.inr (e x)) v)).1 = P.site (e y).val ↔
          label i x = label i y ∧ j = (c y).2 - (c x).2 := by
      rw [he, hw _ j.val_lt.le, P.frame_fst hr.le, ZMod.natCast_zmod_val, he y]
      change P.site _ = P.site _ ↔ _
      rw [P.injective.eq_iff, Subtype.val_inj, f.injective.eq_iff]
      change (_, _) = ((c y).1, (c y).2) ↔ _
      rw [Prod.mk.injEq, hc, hc, add_comm, ← eq_sub_iff_add_eq]
    by_cases h : label i x = label i y <;> simp [projection, eq, h]

end TDCSG.Physics.SpinWrap
