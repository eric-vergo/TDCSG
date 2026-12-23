/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Tensor.CutSynthesis
import TDCSG.Tiling.PatternCapacity

open TDCSG TDCSG.Supercritical TDCSG.Tensor TDCSG.Tensor.CrossingPower
open TDCSG.Tensor.CrossingPower.CutSynthesis

theorem realized_three (seed : ℂ) (hs : seed ∈ closedUnion (necklaceRadius 5)) :
    ∃ z : Fin 3 × Site → ℂ, Function.Injective z ∧
      (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧
      Nat.card {v : Word 3 // Realizable z v} = 6 ∧
      (∀ i : Fin 6, ∃ θ h b, StrictCut z θ h (Tiling.PatternSynthesis.row i) b) := by
  obtain ⟨z, horbit, U, -, hz, hmenu, hstrict⟩ := exists_orbit_menu (m := 3) (by decide) seed hs
  refine ⟨z, (hmenu _ hz).1, horbit, (hmenu _ hz).2.card, fun i ↦ ?_⟩
  obtain ⟨θ, h, b, hcut⟩ := hstrict i
  exact ⟨θ, h, b, hcut _ hz⟩

theorem alternating_missing {z : Fin 3 × Site → ℂ} (H : ExactMenu z) :
    ¬ Realizable z (fun j ↦ decide (j.val ≠ 1)) ∧
      ¬ Realizable z (fun j ↦ decide (j.val = 1)) := by
  rw [H, H]
  decide

theorem one_copy (seed : ℂ) (hs : seed ∈ closedUnion (necklaceRadius 5)) :
    ∃ z : Fin 1 × Site → ℂ, (∀ v, Realizable z v) ∧
      ∃ θ h, ∀ v b, above z θ h ≠ oriented v b := by
  obtain ⟨z, -, U, -, hz, hmenu, -⟩ := exists_orbit_menu (m := 1) (by decide) seed hs
  refine ⟨z, fun v ↦ ((hmenu _ hz).2 v).2 ?_, exists_outside_menu (by decide) z⟩
  refine ⟨if v 0 then 1 else 0, funext fun j ↦ ?_⟩
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  cases v 0 <;> decide

open TDCSG.Physics

theorem late_fivefold_rows {m : ℕ} {z : Fin m × Site → ℂ} (H : ExactMenu z) (hm : 0 < m) :
    ∃ k > 0, ∀ N : ℕ, ∃ s : Fin (2 * m) → ℕ, (∀ i, N ≤ s i) ∧
      ∀ v : Word m, Realizable z v ↔
        ∃ i, ∀ j, Fibonacci.record 0 (s i + j.val * k) = v j := by
  obtain ⟨k, hk, -, hlate⟩ := Tiling.PatternSynthesis.fivefold hm
  refine ⟨k, hk, fun N ↦ ?_⟩
  obtain ⟨s, hs, ht⟩ := hlate N
  refine ⟨s, hs, fun v ↦ (H v).trans ?_⟩
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, ht i⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, funext fun j ↦ (hi j).symm.trans (ht i j)⟩

open TDCSG.Physics.Code TDCSG.Tiling.Distance

theorem plane_support_capacity {m k : ℕ} {z : Fin m × Site → ℂ}
    (H : ExactMenu z) (hm : 2 ≤ m) (hk : 0 < k) :
    (∃ V : Fin k → Word m → ℂ, IsCode V ∧
      (∀ i w, V i w ≠ 0 → Realizable z w) ∧ ∀ t, Recoverable V {t}) ↔ k ≤ m / 2 := by
  have support (V : Fin k → Word m → ℂ) :
      (∀ i w, V i w ≠ 0 → Realizable z w) ↔ Tiling.PatternCapacity.Supported V := by
    constructor
    · intro h i w hw
      obtain ⟨t, ht⟩ := (H w).1 (h i w hw)
      exact ⟨t, ht.symm⟩
    · intro h i w hw
      obtain ⟨t, ht⟩ := h i w hw
      exact (H w).2 ⟨t, ht.symm⟩
  simpa only [support] using Tiling.PatternCapacity.exists_iff hm hk

#print axioms exists_orbit_menu
#print axioms ExactMenu.card
#print axioms oriented_injective
#print axioms exists_outside_menu
#print axioms not_exactMenu_zero
#print axioms realized_three
#print axioms alternating_missing
#print axioms one_copy
#print axioms late_fivefold_rows
#print axioms plane_support_capacity
