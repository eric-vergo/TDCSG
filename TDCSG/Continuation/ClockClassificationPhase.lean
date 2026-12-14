/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ClockClassificationTables
public import TDCSG.Physics.PhaseSectorSeries

/-!
# Phase rank and one-character products for reciprocal clocks

The rank theorem allows any character modulus and any finite ordinary
Dirichlet polynomial. The sine equation reduces that test to five rows.
-/

@[expose] public section

open TDCSG.Physics.ReturnClock

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

open TDCSG.Physics.PhaseSector PeriodicSeries

/-- The residue register at period `2 * q`. -/
def readout (q : ℕ) (c : ℕ → ℝ) (x : ZMod (2 * q)) : ℂ := c x.val

variable {q : ℕ} {c : ℕ → ℝ}

theorem ReciprocalTable.period (ht : ReciprocalTable q c) : Function.Periodic c (2 * q) := by
  intro n
  rw [two_mul, ← Nat.add_assoc, ht.add, ht.add, neg_neg]

theorem ReciprocalTable.readout_natCast (ht : ReciprocalTable q c) (n : ℕ) :
    readout q c n = (c n : ℂ) := by
  rw [readout, ZMod.val_natCast, ht.period.map_mod_nat]

theorem ReciprocalTable.readout_one (ht : ReciprocalTable q c) : readout q c 1 = 1 := by
  simpa [ht.one] using ht.readout_natCast 1

variable [NeZero (2 * q)]

/-- The phase matrix with rows indexed by units detects precisely the five rows. -/
theorem ReciprocalTable.phase_iff (ht : ReciprocalTable q c) :
    (phase (readout q c)).rank = 1 ↔ ArithmeticRow q c := by
  rw [phase_rank_one_iff_minors (show readout q c 1 ≠ 0 by rw [ht.readout_one]; exact one_ne_zero)]
  simp only [ht.readout_one, mul_one]
  constructor
  · intro h
    refine ht.arithmetic fun i j hi _ ↦ Complex.ofReal_injective ?_
    have he := h (ZMod.unitOfCoprime i hi) (j : ZMod (2 * q))
    rw [ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ht.readout_natCast, ht.readout_natCast,
      ht.readout_natCast] at he
    rwa [Complex.ofReal_mul]
  · intro h u n
    have hm := (reciprocal_coprime_iff.mpr h).2
    have he := hm.unit_mul ht.period (ZMod.val_coe_unit_coprime u) n.val
    have h' := congrArg Complex.ofReal he
    rw [Complex.ofReal_mul, ← ht.readout_natCast, ← ht.readout_natCast,
      ← ht.readout_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h'
    exact h'

/-- Allowing singular powers as well removes the six-bin case. -/
theorem ReciprocalTable.table_iff (ht : ReciprocalTable q c) :
    (table (readout q c)).rank = 1 ↔ PrimitiveSize q ∧ c = row q := by
  rw [table_rank_one_iff ht.readout_one, ← reciprocal_complete_iff, and_iff_right ht]
  constructor
  · intro h i j
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← ht.readout_natCast, ← ht.readout_natCast,
      ← ht.readout_natCast, Nat.cast_mul, h]
  · intro hm u n
    have h := congrArg Complex.ofReal (hm u.val n.val)
    rw [Complex.ofReal_mul, ← ht.readout_natCast, ← ht.readout_natCast,
      ← ht.readout_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h
    exact h

/-- Even allowing arbitrary finite polynomial support and arbitrary character
modulus gives exactly the five reciprocal arithmetic rows. -/
theorem ReciprocalTable.product_iff (ht : ReciprocalTable q c) :
    (∃ m : ℕ, m ≠ 0 ∧ ∃ (ψ : DirichletCharacter ℂ m) (S : Finset ℕ) (p : ℕ → ℂ), 0 ∉ S ∧
      ∀ s : ℂ, 1 < s.re → extension (2 * q) (fun n ↦ (c n : ℂ)) s =
        (∑ d ∈ S, p d / (d : ℂ) ^ s) * extension m (fun n ↦ ψ n) s) ↔ ArithmeticRow q c := by
  have h : readout q c ≠ 0 := fun e ↦ one_ne_zero (ht.readout_one.symm.trans (congrFun e 1))
  rw [← ht.phase_iff, phase_rank_one_iff_product h]
  simp only [ht.readout_natCast]

/-- Realize a primitive sign row as a Dirichlet character with its specified modulus. -/
def PrimitiveSize.character (hs : PrimitiveSize q) : DirichletCharacter ℂ (2 * q) where
  toFun := readout q (row q)
  map_one' := hs.table.readout_one
  map_mul' := (table_rank_one_iff hs.table.readout_one).mp
    (hs.table.table_iff.mpr ⟨hs, rfl⟩)
  map_nonunit' x hx := by
    have h : ¬x.val.Coprime (2 * q) := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact hx
    simp only [readout, row, ite_eq_right h, Complex.ofReal_zero]

theorem PrimitiveSize.character_natCast (hs : PrimitiveSize q) (n : ℕ) :
    hs.character n = (row q n : ℂ) := hs.table.readout_natCast n

/-- Its conductor is the full period. -/
theorem PrimitiveSize.isPrimitive (hs : PrimitiveSize q) : hs.character.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hd := hs.character.conductor_dvd_level
  refine (Nat.le_of_dvd (NeZero.pos _) hd).eq_or_lt.resolve_right fun h ↦ ?_
  obtain ⟨k, hk, hk₁, hk'⟩ := hs.witness hd h
  have he := DirichletCharacter.changeLevel_eq_cast_of_dvd hs.character.primitiveCharacter hd
    (ZMod.unitOfCoprime k hk)
  have hm : (k : ZMod hs.character.conductor) = (1 : ℕ) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk₁
  rw [DirichletCharacter.changeLevel_primitiveCharacter, ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast hd, hm, Nat.cast_one, map_one, hs.character_natCast, hk'] at he
  norm_num at he

end

end TDCSG.Continuation.ReciprocalGrid
