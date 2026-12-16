/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.CutSynthesisGeometry

/-! # Exact cardinality and controls for the plane crossing menu -/

@[expose] public section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

variable {m : ℕ} {z : Fin m × Site → ℂ}

/-- The realized partition words are all distinct and number twice the copy count. -/
theorem ExactMenu.card (H : ExactMenu z) : Nat.card {v : Word m // Realizable z v} = 2 * m := by
  let f (i : Fin (2 * m)) : {v : Word m // Realizable z v} :=
    ⟨Tiling.PatternSynthesis.row i, (H _).2 ⟨i, rfl⟩⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h ↦ Tiling.PatternSynthesis.row_injective _ (congrArg Subtype.val h),
      fun ⟨v, hv⟩ ↦ by
        obtain ⟨i, rfl⟩ := (H _).1 hv
        exact ⟨i, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

/-- The full set of sites above the line determines both the partition word and the reversal
flags whenever it belongs to the menu. -/
theorem oriented_injective :
    Function.Injective (fun vb : Word m × Word m ↦ oriented vb.1 vb.2) := by
  rintro ⟨v, b⟩ ⟨w, c⟩ h
  have he (j : Fin m) (a : Bool) : Bool.xor (a && v j) (b j) = Bool.xor (a && w j) (c j) := by
    have hj : (j, (a, Bool.xor (a && v j) (b j))) ∈ oriented v b := by simp
    change oriented v b = oriented w c at h
    rw [h] at hj
    exact (mem_oriented _ _ _ _ _).mp hj
  have hb : b = c := funext fun j ↦ by simpa using he j false
  subst c
  have hv : v = w := funext fun j ↦ by
    have hj := he j true
    cases hv : v j <;> cases hw : w j <;> cases hb : b j <;>
      simp [hv, hw, hb, Bool.xor] at hj ⊢
  exact Prod.ext hv rfl

/-- A high threshold produces an affine cut outside the two-choice crossing menu. -/
theorem exists_outside_menu (hm : 0 < m) (z : Fin m × Site → ℂ) :
    ∃ θ h, ∀ v b, above z θ h ≠ oriented v b := by
  obtain ⟨h, hh⟩ := (Set.finite_range fun p ↦ proj 0 (z p)).bddAbove
  refine ⟨0, h, fun v b he ↦ ?_⟩
  let j : Fin m := ⟨0, hm⟩
  let p : Fin m × Site := (j, (false, b j))
  have hp : p ∈ oriented v b := by simp [p]
  rw [← he] at hp
  exact (hh (Set.mem_range_self p)).not_gt hp

/-- The positive copy count is needed for the exact table. -/
theorem not_exactMenu_zero (z : Fin 0 × Site → ℂ) : ¬ ExactMenu z := by
  intro h
  let v : Word 0 := fun j ↦ j.elim0
  have hv : Realizable z v := by
    refine ⟨0, 0, v, ?_⟩
    ext p
    exact p.1.elim0
  obtain ⟨i, -⟩ := (h v).mp hv
  exact i.elim0

end TDCSG.Tensor.CrossingPower.CutSynthesis
