/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Tetrahedron
public import TDCSG.Physics.SpinMaskCompiler

/-!
# Resampling from a single signed disk word per colour

Use the two spares of a strict contact register. Each projection is the classical
average over a full cycle of powers of one word on every working state. The spinor
in the transported frame is fixed, including at the wrap of the cycle.
-/

@[expose] public noncomputable section

open Fintype Equiv
namespace TDCSG.Physics.Tetrahedron

open SpinMask

variable (A H : Type*) [AddGroup A] [Fintype A] [Fintype H] [DecidableEq A]
  [DecidableEq H] [Nonempty H]

local instance : NeZero (card (A × H)) := ⟨Fintype.card_ne_zero⟩

/-- Each fibre has a single cyclic ordering. Uniform powers give its projection. -/
theorem cyclic_average (i : Colour) :
    ∃ σ : Perm (State A H), ∀ x y, projection A H i x y =
      (∑ j : ZMod (card (A × H)), if (σ ^ j.val) x = y then (1 : ℚ) else 0) / card (A × H) := by
  let b : A × H ≃ ZMod (card (A × H)) := equivOfCardEq (ZMod.card _).symm
  let c := (chart A H i).trans (prodCongr (Equiv.refl A) b)
  let σ := c.symm.permCongr (prodCongr (Equiv.refl A) (Equiv.addRight 1))
  have step (j : ℕ) (x : State A H) :
      c ((σ ^ j) x) = (label i x, (c x).2 + j) := by
    induction j with
    | zero =>
      simp only [pow_zero, Perm.one_apply, Nat.cast_zero, add_zero]
      rfl
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply]
      simp only [σ, permCongr_apply, Equiv.symm_symm, apply_symm_apply, ih, prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply, Nat.cast_succ, ← add_assoc]
      rfl
  refine ⟨σ, fun x y ↦ ?_⟩
  have he (j : ZMod (card (A × H))) :
      (σ ^ j.val) x = y ↔ label i x = label i y ∧ j = (c y).2 - (c x).2 := by
    rw [← c.injective.eq_iff, step, ZMod.natCast_zmod_val]
    change (_, _) = (label i y, (c y).2) ↔ _
    rw [Prod.mk.injEq, add_comm, ← eq_sub_iff_add_eq]
  by_cases h : label i x = label i y <;> simp [projection, he, h]

/-- Index the working register without using either spare. -/
def register :
    State A H ≃ NonzeroLabel (card (State A H) + 1) :=
  equivOfCardEq (by
    unfold NonzeroLabel
    rw [Fintype.card_subtype_compl (fun i ↦ i = 0), ZMod.card]
    simp)

/-- On the same contact, for any registration, one signed word per colour
achieves every prescribed power in the actual transported spin frames. -/
theorem disk {N M : ℕ} [NeZero N] {R : ℝ} (hR : 0 ≤ R) (P : Contact N M R)
    (e : State A H ≃ NonzeroLabel N) (i : Colour) :
    ∃ (w : Word) (σ : Perm (State A H)),
      (∀ j : ℕ, ∀ x v, ((eval N M R w).2 ^ j) (P.frame (.inr (e x)) v) =
        P.frame (.inr (e ((σ ^ j) x))) v) ∧
      ∀ x y, projection A H i x y =
        (∑ j : ZMod (card (A × H)), if (σ ^ j.val) x = y then (1 : ℚ) else 0) /
          card (A × H) := by
  obtain ⟨σ, hσ⟩ := cyclic_average A H i
  obtain ⟨w, hw⟩ := P.compile hR (e.permCongr σ)
  refine ⟨w, σ, ?_, hσ⟩
  intro j x v
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih, hw, pow_succ', Perm.mul_apply]
    simp [spareExtension]

end TDCSG.Physics.Tetrahedron
