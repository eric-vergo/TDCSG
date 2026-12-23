/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Sharpness, controls and erasures on two rows of the square lattice -/

open Set TDCSG.CriticalRadius TDCSG.Tiling TDCSG.Tiling.Distance
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

namespace OffLineChecks

/-- Even counting the entire menu, the short-walk estimate is attained. -/
theorem words_sharp {m : ℕ} (hm : 1 ≤ m) :
    Nat.card {w : Word m // Realizable (OffLine.placement m) w} =
      offLine (OffLine.placement m) (0, 1) + 1 := by
  apply le_antisymm (OffLine.words _ one_ne_zero)
  let i (r : Fin (2 * m - 1)) : Fin (2 * m) := ⟨r.val, by omega⟩
  let f (r) : {w : Word m // Realizable (OffLine.placement m) w} :=
    ⟨PatternSynthesis.row (i r), OffLine.strip_row _ (by simp only [i]; omega)⟩
  have hf : Function.Injective f := by
    intro r s h
    have he : i r = i s := PatternSynthesis.row_injective m (congrArg Subtype.val h)
    exact Fin.ext (congrArg (Fin.val (n := 2 * m)) he)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fin] at h
  have := OffLine.strip_count hm
  exact le_trans (by omega) h

/-- With one logical dimension no site need be off the line. -/
theorem trivial_message : Encodes (OffLine.placement 1) 1 ∧
    offLine (OffLine.placement 1) (0, 1) = 0 := by
  have hh := OffLine.strip_count (m := 1) (by decide)
  let w : Word 1 := PatternSynthesis.row ⟨0, by decide⟩
  let W := fun _ : Fin 1 ↦ TDCSG.Physics.Code.ket w
  have he : IsCode W := by
    intro i j
    simp only [W, TDCSG.Physics.Code.overlap_ket, ite_true, Subsingleton.elim i j]
  refine ⟨⟨W, he, ?_, fun t ↦ he.recoverable_iff.mpr (detects_iff.mpr ?_)⟩, by omega⟩
  · intro i y hy
    have h : y = w := by
      by_contra hn
      exact hy (ite_eq_right hn)
    exact h.symm ▸ OffLine.strip_row (m := 1) ⟨0, by decide⟩ (by decide)
  · intro a b
    exact ⟨unitGram W {t} a b 0 0, fun i j ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp⟩

/-- Five exceptional points cannot rescue even a register of unbounded width. -/
theorem five_points {S : Set ℂ} (l : ℂ × ℂ) (h : (S \ realAffineLine l).encard ≤ 5) :
    ¬Carries S 2 := by
  intro hc
  have : ((4 * 2 - 2 : ℕ) : ℕ∞) ≤ ((5 : ℕ) : ℕ∞) :=
    (hc.offLine (by decide) l).trans (by simpa using h)
  exact (by decide : ¬4 * 2 - 2 ≤ (5 : ℕ)) (ENat.natCast_le_natCast.mp this)

/-- A fixed source of lattice vertices, with no labels attached to the tiling. -/
def rows : Set ℂ := {z | ∃ n : ℤ, z.re = n ∧ (z.im = 0 ∨ z.im = 1)}

theorem lattice_width {k : ℕ} (hk : 2 ≤ k) :
    Fits rows (2 * k) k ∧ ¬Fits rows (2 * k - 1) k := by
  refine ⟨⟨OffLine.placement _, OffLine.strip_injective.comp
    (linkLabel _ _).injective, OffLine.lattice, OffLine.strip_encodes (by omega)⟩, ?_⟩
  exact fun h ↦ (by have := h.width hk; omega)

/-- A qubit and a qutrit both beat the proposed four-per-dimension bound. -/
theorem small_registers :
    (Encodes (OffLine.placement 4) 2 ∧ offLine (OffLine.placement 4) (0, 1) = 6) ∧
    (Encodes (OffLine.placement 6) 3 ∧ offLine (OffLine.placement 6) (0, 1) = 10) := by
  have h := OffLine.strip_count (m := 4) (by decide)
  have h' := OffLine.strip_count (m := 6) (by decide)
  exact ⟨⟨OffLine.strip_encodes (by decide), by omega⟩,
    ⟨OffLine.strip_encodes (by decide), by omega⟩⟩

/-- The same prepared columns and all loss locations, independent of shape. -/
theorem strip_losses {k : ℕ} (hk : 2 ≤ k) (s : Finset (Fin (2 * k))) :
    Recoverable (PatternCapacity.column (2 * k)) s ↔ s.card ≤ 1 :=
  PatternRigidity.recoverable_iff (by omega) (by omega) (PatternCapacity.isCode _)
    (PatternCapacity.supported _) (PatternCapacity.recoverable (by omega)) s

/-- Adjacent and separated pairs in bit order both fail on the same code. -/
theorem pair_losses :
    ¬Recoverable (PatternCapacity.column 4) {0, 1} ∧
    ¬Recoverable (PatternCapacity.column 4) {0, 2} := by
  rw [strip_losses (k := 2) (by decide), strip_losses (k := 2) (by decide)]
  decide

/-- A prescribed tilted line works just as well as a lattice row. -/
theorem tilted {m : ℕ} {z : Fin m × Site → ℂ} (h : Encodes z 3) :
    10 ≤ offLine z (1, 1 + Complex.I) := by
  have := h.four_mul_le_offLine (by decide) (1, 1 + Complex.I)
  omega

/-- Labels need not be injective for the obstruction on addressed positions. -/
theorem axis_only {m : ℕ} {z : Fin m × Site → ℂ}
    (h : ∀ i, z i ∈ realAffineLine (0, 1)) : ¬Encodes z 2 := by
  intro he
  have := he.four_mul_le_offLine (by decide) (0, 1)
  simp [offLine, h] at this

end OffLineChecks

#print axioms Encodes.four_mul_le_offLine
#print axioms Carries.offLine
#print axioms Unlimited.offLine
#print axioms offLine_minimum
#print axioms OffLineChecks.words_sharp
#print axioms OffLineChecks.trivial_message
#print axioms OffLineChecks.five_points
#print axioms OffLineChecks.lattice_width
#print axioms OffLineChecks.small_registers
#print axioms OffLineChecks.strip_losses
#print axioms OffLineChecks.pair_losses
#print axioms OffLineChecks.tilted
#print axioms OffLineChecks.axis_only
