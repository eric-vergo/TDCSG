/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RationalRowCharacter
public import TDCSG.Continuation.ThermalCoverSeries

/-!
# One rational value identifies a Dirichlet coefficient row

The point is in the ordinary generating variable. The series starts with the coefficient
at one. Characters at different levels can encode the same sequence, so the conclusion
compares their values at every natural number.
-/

@[expose] public section

open Finset

namespace TDCSG.Continuation.RationalRow

open DigitNorm ThermalCover

variable {N M L : ℕ} [NeZero N] [NeZero M] {q : ℚ} {z : ℂ}

/-- An entire period of positive-index coefficients, retaining the last term even if the
value at zero is nonzero. The length may be any multiple of the modulus. -/
theorem period_kernel (x : ZMod N → ℂ) (hN : N ∣ L) (hz : ‖z‖ < 1) :
    z * block (fun i ↦ x (↑(i + 1 : ℕ))) z L = (1 - z ^ L) * kernel x z := by
  have hs := hasSum_kernel x hz
  have ht : HasSum (fun i : ℕ ↦ x (↑(i + L + 1 : ℕ)) * z ^ (i + L + 1))
      (z ^ L * kernel x z) := by
    apply (hs.mul_left _).congr_fun
    intro i
    rw [show i + L + 1 = i + 1 + L by omega, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hN,
      add_zero, pow_add]
    ring
  have he := ht.unique ((hasSum_nat_add_iff' L).mpr hs)
  calc
    _ = ∑ i ∈ range L, x (↑(i + 1 : ℕ)) * z ^ (i + 1) := by
      rw [block, mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
    _ = _ := by linear_combination he

private theorem norm_lt_one (hq : 0 < q) (hq' : q < 1) : ‖(q : ℂ)‖ < 1 := by
  rw [Complex.norm_ratCast, abs_of_pos (Rat.cast_pos.mpr hq)]
  exact_mod_cast hq'

private theorem fraction (hq : 0 < q) (hq' : q < 1) :
    0 < q.num.natAbs ∧ q.num.natAbs < q.den ∧
    (q : ℂ) = (q.num.natAbs : ℂ) / q.den := by
  have hn := Rat.num_pos.mpr hq
  have he := Int.natAbs_of_nonneg hn.le
  have he' : (q.num.natAbs : ℚ) / q.den = q := by
    rw [← Int.cast_natCast, he, Rat.num_div_den]
  refine ⟨by omega, ?_, ?_⟩
  · have hl := (div_lt_one (by exact_mod_cast q.den_pos : (0 : ℚ) < q.den)).mp
      (he'.trans_lt hq')
    exact_mod_cast hl
  · rw [Rat.cast_def, ← Int.cast_natCast q.num.natAbs, he]

private theorem block_zero (x : ZMod N → ℂ) (y : ZMod M → ℂ) (hN : N ∣ L) (hM : M ∣ L)
    (hq : 0 < q) (hq' : q < 1) (h : kernel x q = kernel y q) :
    block ((fun i ↦ x (↑(i + 1 : ℕ))) - (fun i ↦ y (↑(i + 1 : ℕ)))) q L = 0 := by
  have hz := norm_lt_one hq hq'
  apply mul_left_cancel₀ (Rat.cast_ne_zero (α := ℂ) |>.mpr hq.ne')
  simp only [block, Pi.sub_apply, sub_mul, sum_sub_distrib, mul_sub, mul_zero]
  rw [← block, ← block, period_kernel x hN hz, period_kernel y hM hz, h, sub_self]

omit [NeZero N] [NeZero M] in
private theorem extend (x : ZMod N → ℂ) (y : ZMod M → ℂ) (hN : N ∣ L) (hM : M ∣ L)
    (hL : 0 < L) (h : ∀ i < L, x (↑(i + 1 : ℕ)) = y (↑(i + 1 : ℕ))) :
    ∀ i : ℕ, x i = y i := by
  have aux {A : ℕ} (w : ZMod A → ℂ) (hA : A ∣ L) (i : ℕ) :
      w (↑((i + (L - 1)) % L + 1 : ℕ)) = w i := by
    have hp : Function.Periodic (fun j : ℕ ↦ w (↑(j + 1 : ℕ))) L := fun j ↦ by
      simp [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hA]
    refine (hp.map_mod_nat _).trans ?_
    rw [show i + (L - 1) + 1 = i + L by omega, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hA,
      add_zero]
  intro i
  exact (aux x hN i).symm.trans ((h _ (Nat.mod_lt _ hL)).trans (aux y hM i))

private theorem common_period (N M : ℕ) [NeZero N] [NeZero M] :
    ∃ k : ℕ, N ∣ k + 1 ∧ M ∣ k + 1 ∧ 4 ≤ k := by
  have hp : 0 < N * M := Nat.mul_pos (NeZero.pos N) (NeZero.pos M)
  refine ⟨N * M * 5 - 1, ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    by omega⟩

/-- Away from one half, a rational reading separates arbitrary periodic digit tables. -/
theorem digit_kernel (x : ZMod N → ℂ) (y : ZMod M → ℂ)
    (hx : ∀ i, Digit (x i)) (hy : ∀ i, Digit (y i))
    (hq : 0 < q) (hq' : q < 1) (hb : 3 ≤ q.den) (h : kernel x q = kernel y q) :
    ∀ i : ℕ, x i = y i := by
  obtain ⟨k, hN, hM, _⟩ := common_period N M
  have hz := block_zero x y hN hM hq hq' h
  rw [(fraction hq hq').2.2] at hz
  apply extend x y hN hM (Nat.succ_pos k)
  exact block_rigid (fun _ ↦ hx _) (fun _ ↦ hy _) q.reduced hb hz

/-- Exact identification from the thermal kernel at one rational point. -/
theorem kernel_eq_iff (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hq : 0 < q) (hq' : q < 1) : kernel χ q = kernel ψ q ↔ ∀ n : ℕ, χ n = ψ n := by
  constructor
  · intro h
    by_cases hb : 3 ≤ q.den
    · exact digit_kernel χ ψ (Digit.mulChar χ) (Digit.mulChar ψ) hq hq' hb h
    obtain ⟨k, hN, hM, hk⟩ := common_period N M
    have hz := block_zero χ ψ hN hM hq hq' h
    obtain ⟨ha, hab, he⟩ := fraction hq hq'
    rw [he, show q.num.natAbs = 1 by omega, show q.den = 2 by omega, Nat.cast_one,
      Nat.cast_ofNat] at hz
    exact extend χ ψ hN hM (Nat.succ_pos k) (half_rigid χ ψ hN hM hk hz)
  · intro h
    have hz := norm_lt_one hq hq'
    exact (hasSum_kernel χ hz).unique ((hasSum_kernel ψ hz).congr_fun fun i ↦ by rw [h])

/-- At a fixed level a single reading is injective on characters. -/
theorem kernel_injective (N : ℕ) [NeZero N] (hq : 0 < q) (hq' : q < 1) :
    Function.Injective (fun χ : DirichletCharacter ℂ N ↦ kernel χ q) := by
  intro χ ψ h
  ext i
  simpa using (kernel_eq_iff χ ψ hq hq').mp h i.val.val

/-- The ordinary generating functions agree at one rational point strictly between zero
and one exactly when all coefficients agree, even across different positive moduli. -/
theorem series_eq_iff (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hq : 0 < q) (hq' : q < 1) :
    (∑' n : ℕ, χ (↑(n + 1 : ℕ)) * (q : ℂ) ^ (n + 1)) =
    (∑' n : ℕ, ψ (↑(n + 1 : ℕ)) * (q : ℂ) ^ (n + 1)) ↔ ∀ n : ℕ, χ n = ψ n := by
  have hz := norm_lt_one hq hq'
  rw [(hasSum_kernel χ hz).tsum_eq, (hasSum_kernel ψ hz).tsum_eq, kernel_eq_iff χ ψ hq hq']

end TDCSG.Continuation.RationalRow
