/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.QutritPerfectBound
public import TDCSG.Physics.JointTail
import Mathlib.Tactic

/-!
# The sharp cost of one perfect cut for a qutrit in three qubits

The lower bound uses the same encoder for both cuts. A family of isometries
achieves every optimum indexed by the Schmidt coefficients of the missing line.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace TDCSG.Physics.SurplusMemory.JointTail

open MemoryTail

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq I] [Nonempty I]
  {V : Matrix (A × B × C) I ℂ} {σ : Matrix A A ℂ} {τ : Matrix B B ℂ}

/-- A perfectly decoupled second qubit imposes the sharp lower bound on the
unhalved erased-reference trace norm of the first, for any two target densities. -/
theorem qutrit_perfect (hV : Vᴴ * V = 1) (hA : Fintype.card A = 2)
    (hB : Fintype.card B = 2) (hC : Fintype.card C = 2) (hI : Fintype.card I = 3)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1)
    (he : err (other V) hτ = 0) :
    (1 + Real.sqrt 5) / 3 ≤ err V hσ := by
  classical
  obtain ⟨_, _, _, _, _, _, hu, hv, _, _, _, h⟩ := Perfect.envelope hV hA hB hC hI hτ ht he
  exact (Perfect.least_value hu hv).1.trans (h hσ hs).1

/-- The same sharp bound with the two erased registers exchanged. -/
theorem qutrit_perfect_other (hV : Vᴴ * V = 1) (hA : Fintype.card A = 2)
    (hB : Fintype.card B = 2) (hC : Fintype.card C = 2) (hI : Fintype.card I = 3)
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) (hs : σ.trace = 1) (ht : τ.trace = 1)
    (he : err V hσ = 0) :
    (1 + Real.sqrt 5) / 3 ≤ err (other V) hτ :=
  qutrit_perfect (other_isometry hV) hB hA hC hI hτ hσ ht hs he

namespace Perfect

variable {s t : ℝ}

/-- An encoder with a fixed second qubit and canonical three-plane on the rest. -/
def packed (s t : ℝ) : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 3) ℂ :=
  of fun x i ↦ if x.2.1 = 0 then plane s t (x.1, x.2.2) i else 0

theorem packed_isometry (hn : s ^ 2 + t ^ 2 = 1) :
    (packed s t)ᴴ * packed s t = 1 := by
  apply Eq.trans _ (plane_isometry hn)
  ext i j
  simp [Matrix.mul_apply, packed, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem packed_perfect (hn : s ^ 2 + t ^ 2 = 1) :
    err (other (packed s t)) (basisState_posSemidef (0 : Fin 2)) = 0 := by
  have h : erasedRef (other (packed s t)) = decoupled (basisState (0 : Fin 2)) := by
    ext ⟨x, i⟩ ⟨y, j⟩
    have hx := congrArg (fun M ↦ M j i) (plane_isometry hn)
    simp only [Matrix.mul_apply, conjTranspose_apply] at hx
    fin_cases x <;> fin_cases y <;>
      simp [erasedRef, reshape, packed, other, Matrix.mul_apply,
        decoupled, basisState]
    simpa [Matrix.one_apply, eq_comm, mul_comm] using hx
  unfold err
  rw [traceNorm_of_charpoly_diagonal _ (fun _ ↦ 0) (by simp [h])]
  simp

/-- Every Schmidt pair is physically realized, with the unique optimum over
arbitrary complex mixed first-qubit targets. -/
theorem packed_optimum (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : s ^ 2 + t ^ 2 = 1)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    value s t ≤ err (packed s t) hρ ∧
      (err (packed s t) hρ = value s t ↔ ρ = target s t) := by
  let f : Frame (plane s t) s t :=
    ⟨1, 1, 1, by simp, by simp, by simp, by simp, by simp, by simp⟩
  have he : erasedRef (packed s t) = erasedRef (plane s t) := by
    apply erasedRef_factor (b := fun j : Fin 2 ↦ if j = 0 then 1 else 0)
      (by simp)
    intro a j c i
    simp [packed, ite_mul]
  rw [err_of_erasedRef he hρ]
  simpa only [Frame.optimizer, f, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
    f.optimum (plane_isometry hn) (by simp) hs ht hn hρ htr

/-- The product normal `|11⟩` gives the three computational columns
`001, 100, 000` and a pure optimal first target. -/
theorem product_attains :
    err (packed 0 1) (basisState_posSemidef (0 : Fin 2)) = (1 + Real.sqrt 5) / 3 := by
  have he : basisState (0 : Fin 2) = target 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [basisState, target, QutritBlocks.weight, diagonal_apply]
  simpa [value] using
    (packed_optimum (s := 0) (t := 1) le_rfl zero_le_one (by norm_num)
      (basisState_posSemidef (0 : Fin 2)) (by simp)).2.mpr he

end Perfect

/-- The exact minimum for one encoder and two arbitrary erased density targets
when the second cut is perfect. -/
theorem qutrit_perfect_isLeast :
    IsLeast {x : ℝ | ∃ (V : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 3) ℂ)
        (σ τ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ.PosSemidef) (hτ : τ.PosSemidef),
      Vᴴ * V = 1 ∧ σ.trace = 1 ∧ τ.trace = 1 ∧ err (other V) hτ = 0 ∧ x = err V hσ}
      ((1 + Real.sqrt 5) / 3) := by
  refine ⟨⟨Perfect.packed 0 1, _, _, basisState_posSemidef 0, basisState_posSemidef 0,
    Perfect.packed_isometry (by norm_num), by simp, by simp,
    Perfect.packed_perfect (by norm_num), Perfect.product_attains.symm⟩, ?_⟩
  rintro x ⟨V, σ, τ, hσ, hτ, hV, hs, ht, he, rfl⟩
  exact qutrit_perfect hV (by simp) (by simp) (by simp) (by simp) hσ hτ hs ht he

end TDCSG.Physics.SurplusMemory.JointTail
