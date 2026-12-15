/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HingePositionGroup
public import TDCSG.Physics.HingeSpin

/-! # Positional permutations and relative spin signs on hinge registers -/

@[expose] public section

open Equiv TDCSG.Family

namespace TDCSG.Physics.HingeSpin

open SpinMask

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ} {R : ℝ}

/-- Relative to any chosen word, the obtainable input masks are all masks at an odd order
and exactly the even masks at two even orders. The equality is on every registered fibre. -/
theorem relative_masks (P : Register ι N M R) (w : Word) (S : Finset ι) :
    (∃ u : Word, ∀ (i : ι) (v : SpinFiber),
      (eval N M R u).2 (P.site i, v) =
        (eval N M R w).2 (P.site i, if i ∈ S then -v else v)) ↔
      Odd N ∨ Odd M ∨ Even S.card := by
  constructor
  · rintro ⟨u, hu⟩
    rcases Nat.even_or_odd N with hn | hn
    · rcases Nat.even_or_odd M with hm | hm
      · refine Or.inr (Or.inr (even_of_fibre_signs P hn hm (w := undo w ++ u) ?_))
        intro i v
        rw [eval_append, eval_undo, Prod.snd_mul, Perm.mul_apply, hu, Prod.snd_inv,
          Perm.inv_def, Equiv.symm_apply_apply]
      · exact Or.inr (Or.inl hm)
    · exact Or.inl hn
  · intro h
    obtain ⟨t, ht⟩ := (classification P S).mpr h
    refine ⟨w ++ t, fun i v ↦ ?_⟩
    rw [eval_append, Prod.snd_mul, Perm.mul_apply, ht.2]
    by_cases hi : i ∈ S <;> simp [hi]

end TDCSG.Physics.HingeSpin
end
