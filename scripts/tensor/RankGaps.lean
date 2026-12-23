/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tensor

open TDCSG TDCSG.Five TDCSG.Supercritical
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps
open TDCSG.Tensor.Laminar.CrossingExample (reading)

namespace RankGapsChecks

variable {s : ℂ} (hs : s ∈ closedUnion (necklaceRadius 5))

include hs in
theorem comparison :
    ∃ z w : Fin 5 × Site → ℂ, Menu s z ∧ Menu s w ∧ Resolves z 4 ∧ ¬Resolves z 3 ∧
      Resolves w 5 ∧ ¬Resolves w 4 := by
  obtain ⟨z, w, hz, hw, ht, hu⟩ := matched hs
  exact ⟨z, w, hz, hw, (ht _).mpr le_rfl, (ht _).not.mpr (by decide),
    (hu _).mpr le_rfl, (hu _).not.mpr (by decide)⟩

include hs in
theorem thirteen :
    ∃ z : Fin 13 × Site → ℂ, Menu s z ∧ Resolves z 11 :=
  logarithmic (m := 13) (k := 3) (by decide) (by decide) hs

include hs in
theorem padded :
    ∃ z : Fin 32 × Site → ℂ, Menu s z ∧ Resolves z 29 :=
  logarithmic (m := 32) (k := 4) (by decide) (by decide) hs

/-- Consecutive pairs revisit the starting row. Every term is still recoverable. -/
theorem repeats {z : Fin 6 × Site → ℂ}
    (hz : StableTable z (fun i ↦ walk (consecutive 6) (fun _ ↦ true) i.val)) :
    Resolves z 6 ∧
      walk (consecutive 6) (fun _ ↦ true) 0 = walk (consecutive 6) (fun _ ↦ true) 2 :=
  ⟨universal _ _ (by decide) hz, by decide⟩

/-- Relative distances alone miss a nonzero loop flow. -/
theorem loop :
    let f : Fin 4 → ℕ := ![0, 4, 6, 8]
    let y : Fin 5 → ℤ := ![0, 0, 0, 0, 1]
    (∀ i : Fin 3, flow five (f i.castSucc) (f i.succ) y = 0) ∧ ∑ j, y j ≠ 0 := by
  decide

/-- The two unit terms supported on c and the loop collide on three genuine lines,
then separate on the fourth. Orientations may be chosen independently. -/
theorem fourth {z : Fin 5 × Site → ℂ} (p : Fin 4 → Admissible z)
    (hp : ∀ i, ∃ b, physical z (p i) =
      oriented (walk five (fun _ ↦ false) (![0, 4, 6, 8] i)) b) :
    ∃ u v : Word 5, u ≠ v ∧ ∀ i, reading (term u) (physical z (p i)) =
      reading (term v) (physical z (p i)) ↔ i ≠ 3 := by
  let u : Word 5 := ![false, false, true, false, false]
  let v : Word 5 := ![false, false, false, false, true]
  refine ⟨u, v, by decide, fun i ↦ ?_⟩
  obtain ⟨b, hb⟩ := hp i
  rw [hb, (ranks _ _).2, (ranks _ _).2]
  fin_cases i <;> decide

end RankGapsChecks
