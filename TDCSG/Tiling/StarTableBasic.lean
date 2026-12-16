/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Data.Fin.Basic

/-! # A chain of prefixes with a free last bit -/

@[expose] public section

namespace TDCSG.Tiling.StarTable

variable {d : ℕ}

/-- The first `d` sites have a prefix of `t` ones. The last site records `b`. -/
def state (t : Fin (d + 1)) (b : Bool) (j : Fin (d + 1)) : Bool :=
  if j.val < d then decide (j.val < t.val) else b

@[simp]
theorem state_last (t : Fin (d + 1)) (b : Bool) : state t b (Fin.last d) = b := by
  simp [state]

@[simp]
theorem state_castSucc (t : Fin (d + 1)) (b : Bool) (j : Fin d) :
    state t b j.castSucc = decide (j.val < t.val) := by
  simp [state, j.isLt]

theorem state_injective (d : ℕ) :
    Function.Injective (fun p : Fin (d + 1) × Bool ↦ state p.1 p.2) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ (h : state s a = state t b)
  have hle {x y : Fin (d + 1)} {u v : Bool} (e : state x u = state y v) : x ≤ y := by
    apply Nat.le_of_not_lt
    intro hlt
    have hy : y.val < d := by omega
    have hxy : y.val < x.val := hlt
    simpa [state, hy, hxy] using congrFun e y
  exact Prod.ext (Fin.ext (Nat.le_antisymm (hle h) (hle h.symm)))
    (by simpa using congrFun h (Fin.last d))

end TDCSG.Tiling.StarTable
