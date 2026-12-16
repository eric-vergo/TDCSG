/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.ArcTest

/-! # Discrete phase cells of rational mechanical words -/

@[expose] public section

open TDCSG.CriticalRadius.Sturmian TDCSG.Tensor.CrossingPower
open TDCSG.Tiling.ArcTest

namespace TDCSG.Tiling.ArcGrid

variable {m p q : ℕ}

/-- The bit of the phase cell indexed by `k` at a natural tap. -/
def gridBit (p q k n : ℕ) : Bool :=
  decide (q ≤ (k + n * p) % q + p)

/-- The phase witnesses can be supplied as residues of the denominator. -/
def GridReads (T : Fin (2 * m) → Word m) (p q : ℕ) (tap : Fin m → ℕ) : Prop :=
  ∀ i, ∃ k : Fin q, ∀ j, gridBit p q k.val (tap j) = T i j

/-- Positive numbers of equal grid cells, one mass for each distinct row. -/
def AtMass (T : Fin (2 * m) → Word m) (p q : ℕ) : Prop :=
  ∃ w : Fin (2 * m) → ℕ, (∀ i, 0 < w i) ∧ ∑ i, w i = q ∧
    ∀ j, ∑ i, (if T i j then w i else 0) = p

/-- Every pair of taps has distance at most the given bound. -/
def SpanLE (tap : Fin m → ℕ) (B : ℕ) : Prop :=
  ∀ j k, tap j ≤ tap k + B

/-- Grid cells are left closed and right open, including exact floor ties. -/
theorem bit_eq_gridBit (hpq : p < q) {x : ℝ} {k : ℕ}
    (hk : ⌊(q : ℝ) * x⌋ = (k : ℤ)) (n : ℕ) :
    bit ((p : ℝ) / q) x n = gridBit p q k n := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hf (t : ℕ) : ⌊x + (t : ℝ) * ((p : ℝ) / q)⌋ = ((k + t * p) / q : ℕ) := by
    rw [show x + (t : ℝ) * ((p : ℝ) / q) =
        ((q : ℝ) * x + (↑(t * p) : ℝ)) / q by push_cast; field_simp,
      Int.floor_div_natCast, Int.floor_add_natCast, hk]
    norm_cast
  rw [bit, hf, hf, Nat.succ_mul, ← add_assoc, Nat.add_div (by omega : 0 < q),
    Nat.div_eq_of_lt hpq, Nat.mod_eq_of_lt hpq, add_zero, gridBit]
  split <;> simp_all

private theorem bit_fract (a x : ℝ) (n : ℕ) : bit a (Int.fract x) n = bit a x n := by
  simp only [bit, Int.fract, sub_add_eq_add_sub, Int.floor_sub_intCast, sub_sub_sub_cancel_right]

/-- One integer representative per phase cell suffices even for partial tables. -/
theorem readsAt_iff_gridReads {T : Fin (2 * m) → Word m} {tap : Fin m → ℕ}
    (hpq : p < q) : ReadsAt T ((p : ℝ) / q) tap ↔ GridReads T p q tap := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  constructor
  · intro h i
    obtain ⟨x, hx⟩ := h i
    let k : ℕ := ⌊(q : ℝ) * Int.fract x⌋₊
    have hk₀ : (k : ℤ) = ⌊(q : ℝ) * Int.fract x⌋ := by
      exact Int.natCast_floor_eq_floor (mul_nonneg hq.le (Int.fract_nonneg _))
    have hkq : k < q := by
      have hlt : (q : ℝ) * Int.fract x < q := by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hq
      exact_mod_cast (lt_of_le_of_lt (Nat.floor_le (mul_nonneg hq.le (Int.fract_nonneg _))) hlt :
        (k : ℝ) < q)
    refine ⟨⟨k, hkq⟩, fun j ↦ ?_⟩
    exact (bit_eq_gridBit hpq hk₀.symm _).symm.trans ((bit_fract _ _ _).trans (hx j))
  · intro h i
    obtain ⟨k, hk⟩ := h i
    have hf : ⌊(q : ℝ) * ((k.val : ℝ) / q)⌋ = (k.val : ℤ) := by
      rw [mul_comm, div_mul_cancel₀ _ hq.ne', Int.floor_natCast]
    exact ⟨(k.val : ℝ) / q, fun j ↦ (bit_eq_gridBit hpq hf _).trans (hk j)⟩

end TDCSG.Tiling.ArcGrid
