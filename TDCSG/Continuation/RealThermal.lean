/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealThermalPeriod

/-!
# A single real reading of a Dirichlet character

For positive levels and a rational argument strictly between zero and one, with
denominator at least three or both levels even, the real part of the ordinary
generating function identifies the entire coefficient sequence up to conjugation.
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal

open DigitNorm RationalRow

noncomputable section

open Finset ThermalCover

variable {N M L : ℕ} [NeZero N] [NeZero M] {q : ℚ}

private theorem norm_q (hq : 0 < q) (hlt : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_ratCast, abs_of_pos (Rat.cast_pos.mpr hq)]
  exact_mod_cast hlt

private theorem trace_period (χ : DirichletCharacter ℂ N) (hN : N ∣ L) (hz : ‖(q : ℂ)‖ < 1) :
    (q : ℂ) * block (fun i ↦ tr (sample χ 1 i)) q L =
      (1 - (q : ℂ) ^ L) * tr (kernel χ q) := by
  have hx := period_kernel χ hN hz
  have hy := congrArg (conj : ℂ →+* ℂ) hx
  simp only [map_mul, map_sub, map_pow, map_one, block, map_sum, map_ratCast] at hy
  simp only [block, tr, sample, one_mul, add_mul, sum_add_distrib, mul_add]
  exact congrArg₂ (· + ·) hx hy

private theorem trace_iff (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hN : N ∣ L) (hM : M ∣ L) (hL : 0 < L) (hq : 0 < q) (hlt : q < 1) :
    (kernel χ q).re = (kernel ψ q).re ↔
      block (diff (sample χ 1) (sample ψ 1)) q L = 0 := by
  have hz := norm_q hq hlt
  have he : (1 - (q : ℂ) ^ L) ≠ 0 := by
    intro h
    have hn : ‖(q : ℂ) ^ L‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hL.ne'
    rw [← sub_eq_zero.mp h, norm_one] at hn
    exact lt_irrefl _ hn
  have hh : (q : ℂ) * block (diff (sample χ 1) (sample ψ 1)) q L =
      (1 - (q : ℂ) ^ L) * (tr (kernel χ q) - tr (kernel ψ q)) := by
    rw [mul_sub (1 - _)]
    conv_lhs => simp only [diff, block, sub_mul, sum_sub_distrib, mul_sub]
    exact congrArg₂ (· - ·) (trace_period χ hN hz) (trace_period ψ hM hz)
  rw [← mul_eq_zero_iff_left (Rat.cast_ne_zero.mpr hq.ne' : (q : ℂ) ≠ 0), hh,
    mul_eq_zero_iff_left he, sub_eq_zero, tr, tr, Complex.add_conj, Complex.add_conj]
  simp

omit [NeZero N] [NeZero M] in
private theorem complete (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hN : N ∣ L) (hM : M ∣ L) (hL : 0 < L)
    (h : ∀ i < L, tr (sample χ 1 i) = tr (sample ψ 1 i)) :
    ∀ i : ℕ, tr (χ i) = tr (ψ i) := by
  have aux {A : ℕ} (w : DirichletCharacter ℂ A) (hA : A ∣ L) (i : ℕ) :
      sample w 1 ((i + (L - 1)) % L) = w i := by
    have hp : Function.Periodic (sample w 1) L := fun j ↦ by
      simp [sample, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hA]
    refine (hp.map_mod_nat _).trans ?_
    rw [sample, one_mul, show i + (L - 1) + 1 = i + L by omega,
      Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hA, add_zero]
  intro i
  rw [← aux χ hN i, ← aux ψ hM i]
  exact h _ (Nat.mod_lt _ hL)

omit [NeZero N] [NeZero M] in
private theorem rigid (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hN : N ∣ 2 * L) (hM : M ∣ 2 * L) (hL : 14 ≤ L)
    (hq : 0 < q) (hlt : q < 1) (hb : 3 ≤ q.den ∨ (2 ∣ N ∧ 2 ∣ M))
    (hz : block (diff (sample χ 1) (sample ψ 1)) q (2 * L) = 0) :
    ∀ i : ℕ, tr (χ i) = tr (ψ i) := by
  have hn := Rat.num_pos.mpr hq
  have he := Int.natAbs_of_nonneg hn.le
  have hq' : (q.num.natAbs : ℚ) / q.den = q := by
    rw [← Int.cast_natCast, he, Rat.num_div_den]
  have ha : q.num.natAbs < q.den := by
    exact_mod_cast (div_lt_one (by exact_mod_cast q.den_pos : (0 : ℚ) < q.den)).mp
      (hq'.trans_lt hlt)
  rw [show (q : ℂ) = (q.num.natAbs : ℂ) / q.den by
    rw [Rat.cast_def, ← Int.cast_natCast q.num.natAbs, he]] at hz
  apply complete χ ψ hN hM (by omega)
  by_cases hd : 3 ≤ q.den
  · have hp : 2 * L = (2 * L - 1) + 1 := by omega
    rw [hp] at hz hN hM ⊢
    exact full_period χ ψ hN hM (by omega) (by omega) ha q.reduced hd hz
  rw [show q.num.natAbs = 1 by omega, show q.den = 2 by omega, Nat.cast_one, Nat.cast_ofNat] at hz
  exact even_period χ ψ hN hM hL (hb.resolve_left hd).1 (hb.resolve_left hd).2 hz

/-- One real thermal kernel reading identifies the complete row up to one global
choice of conjugation, even when the two positive levels differ. -/
theorem kernel_eq_iff (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hq : 0 < q) (hlt : q < 1) (hb : 3 ≤ q.den ∨ (2 ∣ N ∧ 2 ∣ M)) :
    (kernel χ q).re = (kernel ψ q).re ↔
      (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  let L := N * M * 14
  have hL : 14 ≤ L := by
    have hp := Nat.mul_pos (NeZero.pos N) (NeZero.pos M)
    unfold L
    omega
  have hN : N ∣ 2 * L := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_right N M) _) _
  have hM : M ∣ 2 * L := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_left M N) _) _
  rw [trace_iff χ ψ hN hM (by omega) hq hlt]
  constructor
  · intro hz
    have hr := rigid χ ψ hN hM hL hq hlt hb hz
    apply orientation (x := fun i ↦ χ i) (y := fun i ↦ ψ i) hr
    intro i j
    rw [← map_mul, ← map_mul, ← Nat.cast_mul, ← Nat.cast_mul]
    exact hr _
  intro he
  apply sum_eq_zero
  intro i _
  rw [diff, sample, sample]
  rcases he with he | he <;> rw [he]
  · simp
  simp [tr, add_comm]

/-- The ordinary generating series uses geometric weights starting at one.
At one half this theorem requires two even levels. -/
theorem series_eq_iff (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hq : 0 < q) (hlt : q < 1) (hb : 3 ≤ q.den ∨ (2 ∣ N ∧ 2 ∣ M)) :
    (∑' i : ℕ, χ (↑(i + 1 : ℕ)) * (q : ℂ) ^ (i + 1)).re =
      (∑' i : ℕ, ψ (↑(i + 1 : ℕ)) * (q : ℂ) ^ (i + 1)).re ↔
        (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  have hz := norm_q hq hlt
  rw [(hasSum_kernel χ hz).tsum_eq, (hasSum_kernel ψ hz).tsum_eq,
    RealThermal.kernel_eq_iff χ ψ hq hlt hb]

/-- Real reading with an explicit gate on odd inputs, retaining their original weights. -/
def gated (χ : DirichletCharacter ℂ N) (q : ℚ) : ℝ :=
  (∑' i : ℕ, if Odd (i + 1) then χ (↑(i + 1 : ℕ)) * (q : ℂ) ^ (i + 1) else 0).re

omit [NeZero N] in
/-- Doubling the level implements the odd gate without changing any odd entries. -/
theorem raised (χ : DirichletCharacter ℂ N) (i : ℕ) :
    χ.changeLevel (dvd_mul_right N 2) i = if Odd i then χ i else 0 := by
  by_cases hi : i.Coprime (N * 2)
  · have he := χ.changeLevel_eq_cast_of_dvd (dvd_mul_right N 2) (ZMod.unitOfCoprime i hi)
    rw [ite_eq_left (Nat.coprime_two_right.mp (hi.of_dvd_right (dvd_mul_left _ _)))]
    simpa only [ZMod.coe_unitOfCoprime, dvd_mul_right, ZMod.cast_natCast] using he
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime i _).mp hi)]
  split
  · rename_i ho
    symm
    apply χ.map_nonunit
    exact fun hu ↦ hi (((ZMod.isUnit_iff_coprime _ _).mp hu).mul_right ho.coprime_two_right)
  rfl

omit [NeZero N] in
/-- The gated series is the ordinary series of the raised character. -/
theorem gated_eq (χ : DirichletCharacter ℂ N) (q : ℚ) :
    gated χ q = (∑' i : ℕ,
      χ.changeLevel (dvd_mul_right N 2) (↑(i + 1 : ℕ)) * (q : ℂ) ^ (i + 1)).re := by
  unfold gated
  simp only [raised, ite_mul, zero_mul]

/-- With the odd gate every rational weight identifies the odd row up to conjugation. -/
theorem gated_eq_iff (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hq : 0 < q) (hlt : q < 1) : gated χ q = gated ψ q ↔
      (∀ i : ℕ, Odd i → χ i = ψ i) ∨ (∀ i : ℕ, Odd i → χ i = conj (ψ i)) := by
  rw [gated_eq, gated_eq, RealThermal.series_eq_iff _ _ hq hlt
    (.inr ⟨dvd_mul_left _ _, dvd_mul_left _ _⟩)]
  apply or_congr <;> apply forall_congr' <;> intro i <;>
    by_cases hi : Odd i <;> simp [raised, hi]

/-- For odd levels, every residue in the common period has an odd representative. -/
theorem gated_odd_iff (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hN : Odd N) (hM : Odd M) (hq : 0 < q) (hlt : q < 1) : gated χ q = gated ψ q ↔
      (∀ i : ℕ, χ i = ψ i) ∨ (∀ i : ℕ, χ i = conj (ψ i)) := by
  rw [gated_eq_iff χ ψ hq hlt]
  have aux (i : ℕ) : ∃ j : ℕ, Odd j ∧ χ i = χ j ∧ ψ i = ψ j := by
    by_cases hi : Odd i
    · exact ⟨i, hi, rfl, rfl⟩
    refine ⟨i + N * M, (Nat.not_odd_iff_even.mp hi).add_odd (hN.mul hM), ?_, ?_⟩
    · rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _), add_zero]
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left _ _), add_zero]
  apply or_congr
  · refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
    obtain ⟨j, hj, hx, hy⟩ := aux i
    rw [hx, hy, h j hj]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
  obtain ⟨j, hj, hx, hy⟩ := aux i
  rw [hx, hy, h j hj]

end

end TDCSG.Continuation.RealThermal
