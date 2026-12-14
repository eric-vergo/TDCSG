/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PhaseCodeSpace
public import TDCSG.Physics.PhaseSectorSeries

/-!
# A single-state compression of finite powering

The amplitude at a destination is the sum over its preimages. Use the same
vector on both sides of the inner product, including for singular power maps.

The modulus-twelve example has squared norm nine. Its normalized readout has
unit rank one and is represented by the trivial character of conductor one.
The two local residue registers have a nonzero two-by-two amplitude minor.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Physics.PhaseCode TDCSG.Physics.PhaseSector

namespace TDCSG.Physics.PhaseCompression

variable {q : ℕ} [NeZero q]

/-- The pushforward matrix sends the basis at `j` to the basis at `n * j`. -/
def power (n : ZMod q) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun k j ↦ if n * j = k then 1 else 0

/-- Apply the power map to a state in the counting-measure register. -/
def push (n : ZMod q) (v : Register q) : Register q :=
  WithLp.toLp 2 ((power n).mulVec v.ofLp)

/-- Normalized matrix coefficient with identical preparation and readout. -/
def readout (v : Register q) (n : ZMod q) : ℂ :=
  ⟪v, push n v⟫_ℂ / (‖v‖ ^ 2 : ℝ)

/-- The amplitudes at residues zero through eleven. Equivalently, the amplitudes
at additive orders `1, 2, 3, 4, 6, 12` are `0, -1, -1, 0, 1, 1`. -/
def amplitude (j : ZMod 12) : ℤ := ![0, 1, 1, 0, -1, 1, -1, 1, -1, 0, 1, 1] j

/-- The state used for both preparation and readout. -/
def state : Register 12 := WithLp.toLp 2 fun j ↦ (amplitude j : ℂ)

/-- The unnormalized same-state matrix coefficients by residue. -/
def value (n : ZMod 12) : ℤ := ![0, 9, 4, -1, -4, 9, -4, 9, -4, -1, 4, 9] n

/-- The support of the finite factor of the continued readout. -/
def support : Finset ℕ := {1, 2, 3, 4, 6, 12}

/-- Integer coefficients of the finite factor before normalization. -/
def integerCoefficient (d : ℕ) : ℤ :=
  match d with
  | 1 => 9
  | 2 => -5
  | 3 => -10
  | 4 => -8
  | 6 => 2
  | 12 => 12
  | _ => 0

/-- Coefficients of the finite factor, including the normalization of the state. -/
def coefficient (d : ℕ) : ℂ := (integerCoefficient d : ℂ) / 9

/-- The divisor-supported factor after removing zeta. -/
def polynomial (s : ℂ) : ℂ := ∑ d ∈ support, coefficient d / (d : ℂ) ^ s

omit [NeZero q] in
@[simp]
theorem power_one : power (1 : ZMod q) = 1 := by
  classical
  ext k j
  simp [power, Matrix.one_apply, eq_comm]

theorem power_mul (m n : ZMod q) : power m * power n = power (m * n) := by
  classical
  ext k j
  simp only [Matrix.mul_apply, power, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]

theorem inner_push (n : ZMod q) (v : Register q) :
    ⟪v, push n v⟫_ℂ = ∑ j, conj (v (n * j)) * v j := by
  classical
  simp only [PiLp.inner_apply, RCLike.inner_apply, push,
    Matrix.mulVec, dotProduct, power, Matrix.of_apply, Finset.sum_mul, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact mul_comm _ _

private theorem amplitude_order_eq : ∀ j : ZMod 12,
    amplitude j = match 12 / Nat.gcd 12 j.val with
      | 2 | 3 => -1
      | 6 | 12 => 1
      | _ => 0 := by decide

/-- The state amplitudes are indexed by additive order. -/
theorem amplitude_order (j : ZMod 12) :
    amplitude j = match addOrderOf j with
      | 2 | 3 => -1
      | 6 | 12 => 1
      | _ => 0 := by
  have h := ZMod.addOrderOf_coe j.val (by decide : (12 : ℕ) ≠ 0)
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  exact amplitude_order_eq j

private theorem isUnit_coprime {n : ZMod 12} (h : IsUnit n) : n.val.Coprime 12 :=
  (ZMod.isUnit_iff_coprime n.val 12).mp (by simpa only [ZMod.natCast_zmod_val] using h)

private theorem amplitude_fixed : ∀ n j : ZMod 12, n.val.Coprime 12 →
    amplitude (n * j) = amplitude j := by decide

/-- Preparation occupies the trivial unit sector. -/
theorem state_fixed (u : (ZMod 12)ˣ) : push u state = state := by
  classical
  ext k
  have h (j : ZMod 12) : (u : ZMod 12) * j = k ↔ j = ↑u⁻¹ * k :=
    (Units.eq_inv_mul_iff_mul_eq u).symm
  simp [push, power, Matrix.mulVec, dotProduct, h, state,
    amplitude_fixed _ _ (isUnit_coprime u⁻¹.isUnit)]

private theorem integer_table : ∀ n : ZMod 12,
    (∑ j, amplitude (n * j) * amplitude j) = value n := by decide

/-- The positive state normalization uses all twelve coordinate amplitudes. -/
theorem norm_state_sq : ‖state‖ ^ 2 = 9 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h : (∑ j : ZMod 12, amplitude j ^ 2) = (9 : ℤ) := by decide
  simp only [state, Complex.norm_intCast, sq_abs]
  exact_mod_cast h

/-- The normalized same-state measurement, including residue zero. -/
theorem readout_table (n : ZMod 12) : readout state n = (value n : ℂ) / 9 := by
  rw [readout, norm_state_sq, inner_push]
  congr 1
  simpa [state, ← Int.cast_mul, ← Int.cast_sum] using congrArg (fun i : ℤ ↦ (i : ℂ))
    (integer_table n)

/-- All-residue control detects the failure of complete multiplicativity. -/
theorem readout_not_multiplicative : readout state (2 * 2) ≠ readout state 2 * readout state 2 := by
  simp only [readout_table, show value (2 * 2) = -4 by decide, show value 2 = 4 by decide]
  norm_num

private theorem value_fixed : ∀ n j : ZMod 12, n.val.Coprime 12 →
    value (n * j) = value j := by decide

theorem readout_one : readout state 1 = 1 := by
  rw [readout_table]
  norm_num [show value 1 = 9 by decide]

/-- The cut with the controlled unit register has rank one. -/
theorem readout_rank_one : (phase (readout state)).rank = 1 := by
  have hn : readout state ≠ 0 := by
    intro h
    have he := congrFun h 1
    simp [readout_one] at he
  refine (phase_rank_one_iff hn).mpr fun u ↦ ⟨1, fun n ↦ ?_⟩
  simp [readout_table, value_fixed _ _ (isUnit_coprime u.isUnit)]

/-- The cut between the modulus-four and modulus-three coordinates is entangled.
The residues `0, 4, 6, 10` form a minor with determinant `-1`. -/
theorem state_not_product : ¬ ∃ (a : ZMod 4 → ℂ) (b : ZMod 3 → ℂ),
    ∀ j : ZMod 12, state j = a (j.val : ZMod 4) * b (j.val : ZMod 3) := by
  rintro ⟨a, b, h⟩
  have h0 : (0 : ℂ) = a 0 * b 0 := by
    convert h 0 using 1 <;> first | rfl | norm_num [state, show amplitude 0 = 0 by decide]
  have h4 : (-1 : ℂ) = a 0 * b 1 := by
    convert h 4 using 1 <;> first | rfl | norm_num [state, show amplitude 4 = -1 by decide]
  have h6 : (-1 : ℂ) = a 2 * b 0 := by
    convert h 6 using 1 <;> first | rfl | norm_num [state, show amplitude 6 = -1 by decide]
  have h10 : (1 : ℂ) = a 2 * b 1 := by
    convert h 10 using 1 <;> first | rfl | norm_num [state, show amplitude 10 = 1 by decide]
  have hm : (0 : ℂ) * 1 = (-1) * (-1) := calc
    _ = (a 0 * b 0) * (a 2 * b 1) := congrArg₂ (· * ·) h0 h10
    _ = (a 0 * b 1) * (a 2 * b 0) := by ring
    _ = _ := congrArg₂ (· * ·) h4.symm h6.symm
  norm_num at hm

private theorem support_dvd (d : ℕ) (hd : d ∈ support) : d ∣ 12 := by
  simp only [support, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem coefficient_support (d : ℕ) (hd : d ∉ support) : coefficient d = 0 := by
  unfold coefficient integerCoefficient
  split <;> simp_all [support]

@[simp]
theorem character_one (j : ZMod 1) : (1 : DirichletCharacter ℂ 1) j = 1 := by
  rw [Subsingleton.elim j 1, map_one]

private theorem value_divisor : ∀ n : ZMod 12, value n =
    ∑ d ∈ support, if d ∣ n.val then integerCoefficient d else 0 := by decide

theorem support_ne_zero : 0 ∉ support := by decide

/-- The table agrees with the normalized divisor polynomial at every positive
Dirichlet index, including all positive multiples of twelve. -/
theorem readout_represents : Represents (readout state) (1 : DirichletCharacter ℂ 1)
    support coefficient := by
  refine ⟨coefficient_support, fun n hn ↦ ?_⟩
  rw [convolution_eq_sum _ coefficient_support hn, readout_table, value_divisor]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have he : d ∣ n % 12 ↔ d ∣ n := by
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd n (support_dvd d hd)]
  by_cases h : d ∣ n <;> simp [dilate, coefficient, he, h]

end TDCSG.Physics.PhaseCompression
