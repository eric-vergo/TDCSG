/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PulseRecord
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Delay tables on one binary record

All columns come from a single period. The determinant of the resulting
multiplication matrix is a real character, possibly imprimitive.
-/

@[expose] public section

open Matrix Finset

namespace TDCSG.Physics.Pulse

noncomputable section

variable {N : ℕ} {s : ZMod N → Prop}

/-- Column `j` starts at tick `n * j` and reads one period of rising edges. -/
def delay (s : ZMod N → Prop) (n : ZMod N) : Matrix (ZMod N) (ZMod N) ℤ :=
  open Classical in Matrix.of fun i j ↦ if rise s (i + n * j) then 1 else 0

variable [NeZero N]

/-- Match each column against the columns for stride one. -/
def table (s : ZMod N → Prop) (n : ZMod N) := (delay s 1)ᵀ * delay s n

/-- The common row of the two pulses exists exactly for multiplication by the stride. -/
theorem Single.entry (h : Single s) (n i j : ZMod N) :
    table s n i j = if i = n * j then 1 else 0 := by
  obtain ⟨a, ha, hu⟩ := h
  have he (u v : ZMod N) : rise s (u + v) ↔ u = a - v := by
    rw [eq_sub_iff_add_eq]
    exact ⟨hu _, fun h ↦ h.symm ▸ ha⟩
  simp [table, Matrix.mul_apply, delay, he, Function.swap, eq_comm]

/-- All valid clocks of a given size give identical tables. -/
theorem Single.congr {t : ZMod N → Prop} (h : Single s) (g : Single t) :
    table s = table t := by
  funext n
  ext i j
  rw [h.entry, g.entry]

/-- The reference has orthonormal columns. -/
theorem Single.one (h : Single s) : table s 1 = 1 := by
  ext i j
  rw [h.entry, Matrix.one_apply, one_mul]

/-- Composition includes stride zero and arbitrary nonunits. -/
theorem Single.mul (h : Single s) (n m : ZMod N) :
    table s n * table s m = table s (n * m) := by
  ext i j
  simp [Matrix.mul_apply, h.entry, mul_ite, mul_assoc]

/-- Relative determinant, with no division in the integers. -/
theorem Single.relative (h : Single s) (n : ZMod N) :
    (table s n).det * (delay s 1).det = (delay s n).det := by
  have hd := congrArg Matrix.det h.one
  rw [table, det_mul, det_transpose, det_one] at hd
  rw [table, det_mul, det_transpose, mul_right_comm, hd, one_mul]

/-- Nonunits give two identical columns. -/
theorem Single.nonunit (h : Single s) {n : ZMod N} (hn : ¬IsUnit n) :
    (table s n).det = 0 := by
  have hbad : ¬Function.Injective (fun j ↦ n * j) := by
    intro hinj
    obtain ⟨b, hb⟩ := Finite.surjective_of_injective hinj 1
    exact hn (.of_mul_eq_one b hb)
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hbad
  exact det_zero_of_column_eq hne fun k ↦ by rw [h.entry, h.entry, hij]

/-- At a unit the sign uses all residues, including zero. -/
theorem Single.unit (h : Single s) (u : (ZMod N)ˣ) :
    (table s u).det = (Equiv.Perm.sign (Units.mulLeft u) : ℤ) := by
  have ht : table s u = (1 : Matrix (ZMod N) (ZMod N) ℤ).submatrix id (Units.mulLeft u) := by
    ext i j
    rw [h.entry, submatrix_apply, Matrix.one_apply]
    rfl
  rw [ht, det_permute', det_one, mul_one, Int.cast_id]

/-- A Dirichlet character read directly from measured delays. -/
def Single.character (h : Single s) : DirichletCharacter ℂ N where
  toFun n := (table s n).det
  map_one' := by rw [h.one, det_one, Int.cast_one]
  map_mul' a b := by rw [← h.mul, det_mul, Int.cast_mul]
  map_nonunit' _ hn := by rw [h.nonunit hn, Int.cast_zero]

/-- The detector weights are the integer determinants. -/
theorem Single.character_apply (h : Single s) (n : ZMod N) :
    h.character n = (table s n).det := rfl

/-- Every table is self-dual, even when it factors through a smaller conductor. -/
theorem Single.self_dual (h : Single s) : h.character⁻¹ = h.character := by
  apply MulChar.IsQuadratic.inv
  intro a
  rw [h.character_apply]
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    rw [h.unit]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Units.mulLeft u)) with he | he <;> simp [he]
  simp [h.nonunit hu]

end

end TDCSG.Physics.Pulse
