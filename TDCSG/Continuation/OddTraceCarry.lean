/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.OddTraceSeparation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Transferring a collision to bounded tests

A periodic reading gives a polynomial identity over the rationals at a
primitive root. Evaluating at each primitive power and taking linear
combinations transfers the identity to the symmetrized tests.
-/

@[expose] public section

open ComplexConjugate Polynomial Finset

namespace TDCSG.Continuation.RealThermal.Half.OddTrace

open DigitNorm RationalRow ThermalCover

noncomputable section

variable {m L N M : ℕ} {ζ z : ℂ} {f : ℂ → ℤ}

/-- The common alphabet includes zero outside the units. -/
def Allowed (m : ℕ) (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ i : ℕ, χ i = 0 ∨ χ i ^ m = 1

private theorem phase_poly (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    (hz : z = 0 ∨ z ^ m = 1) : ∃ P : ℚ[X], ∀ k : ℕ, 0 < k → aeval (ζ ^ k) P = z ^ k := by
  have : NeZero m := ⟨hm.ne'⟩
  rcases hz with rfl | hz
  · exact ⟨0, fun k hk ↦ by rw [map_zero, zero_pow hk.ne']⟩
  obtain ⟨i, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  exact ⟨X ^ i, fun k _ ↦ by rw [map_pow, aeval_X, ← pow_mul, mul_comm, pow_mul]⟩

private def mode (k : ℕ) (z : ℂ) := z ^ k + (conj z) ^ k

/-- A period of a transformed character row starting at index one. -/
def period (χ : DirichletCharacter ℂ N) (F : ℂ → ℂ) (L : ℕ) :=
  block (fun i ↦ F (χ (i + 1 : ℕ))) (1 / 2) L

variable {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}

private theorem period_poly (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (hχ : Allowed m χ)
    (L : ℕ) : ∃ P : ℚ[X], ∀ k : ℕ, 0 < k → aeval (ζ ^ k) P = period χ (mode k) L := by
  induction L with
  | zero => exact ⟨0, fun _ _ ↦ by simp [period, block]⟩
  | succ L ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, hQ⟩ := phase_poly hm hζ (hχ (L + 1))
    have hc : conj (χ (L + 1 : ℕ)) = 0 ∨ conj (χ (L + 1 : ℕ)) ^ m = 1 := by
      rcases hχ (L + 1) with h | h
      · exact .inl (by rw [h, map_zero])
      exact .inr (by rw [← map_pow, h, map_one])
    obtain ⟨R, hR⟩ := phase_poly hm hζ hc
    refine ⟨P + (Q + R) * C ((1 / 2 : ℚ) ^ L), fun k hk ↦ ?_⟩
    rw [map_add, map_mul, map_add, hP k hk, hQ k hk, hR k hk, aeval_C, period, period, block_succ]
    simp [mode]

private theorem primitive_period (hm : 0 < m) (hχ : Allowed m χ) (hψ : Allowed m ψ)
    (h : period χ tr L = period ψ tr L) {k : ℕ} (hk : 0 < k) (hc : k.Coprime m) :
    period χ (mode k) L = period ψ (mode k) L := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  obtain ⟨P, hP⟩ := period_poly hm hζ hχ L
  obtain ⟨Q, hQ⟩ := period_poly hm hζ hψ L
  have hh := hζ.pow_of_coprime _ hc
  rw [← hP k hk, ← hQ k hk, ← sub_eq_zero, ← map_sub, ← minpoly.dvd_iff,
    ← cyclotomic_eq_minpoly_rat hh hm, cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime 1
      (Nat.coprime_one_left _)) hm, minpoly.dvd_iff, map_sub, hP 1 (by decide), hQ 1 (by decide)]
  simpa [mode, tr, period] using sub_eq_zero.mpr h

/-- Symmetrization across a conjugate pair. -/
def obs (f : ℂ → ℤ) (z : ℂ) : ℂ := (f z : ℂ) + (f (conj z) : ℂ)

/-- Primitive tests preserve a trace identity on any common period. -/
theorem test_period (hm : 0 < m) (hf : Test m f)
    (hχ : Allowed m χ) (hψ : Allowed m ψ)
    (h : period χ tr L = period ψ tr L) : period χ (obs f) L = period ψ (obs f) L := by
  obtain ⟨ι, s, c, k, hk, he⟩ := hf.expansion
  have eq {A : ℕ} {φ : DirichletCharacter ℂ A} (hφ : Allowed m φ) :
      period φ (obs f) L = ∑ i ∈ s, c i * period φ (mode (k i)) L := by
    have hc (i : ℕ) : conj (φ i) = 0 ∨ conj (φ i) ^ m = 1 := by
      rcases hφ i with h' | h'
      · exact .inl (by rw [h', map_zero])
      exact .inr (by rw [← map_pow, h', map_one])
    unfold period block
    simp only [obs, he _ (hφ _), he _ (hc _), ← sum_add_distrib, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by unfold mode; ring
  rw [eq hχ, eq hψ]
  refine sum_congr rfl fun i hi ↦ ?_
  by_cases hz : c i = 0
  · rw [hz, zero_mul, zero_mul]
  rw [primitive_period hm hχ hψ h (hk i hi hz).1 (hk i hi hz).2]

variable [NeZero N] [NeZero M]

/-- Clearing a common period of the real kernel. -/
theorem trace_period (χ : DirichletCharacter ℂ N) (hN : N ∣ L) :
    1 / 2 * period χ tr L = (1 - (1 / 2 : ℂ) ^ L) * tr (kernel χ (1 / 2)) := by
  have hx := period_kernel χ hN (z := 1 / 2) (by norm_num)
  have hy := congrArg (conj : ℂ →+* ℂ) hx
  simp only [map_mul, map_sub, map_pow, map_one, block, map_sum, map_div₀, map_ofNat] at hy
  simp only [period, block, tr, add_mul, sum_add_distrib, mul_add]
  exact congrArg₂ (· + ·) hx hy

omit [NeZero N] [NeZero M] in
private theorem obs_digit (hf : Test m f) (ho : Oriented f) (hz : Digit z) :
    Digit (obs f z) := by
  have aux (w : ℂ) : Digit (f w : ℂ) := by
    have := abs_le.mp (hf.bound w)
    rcases show f w = 0 ∨ f w = 1 ∨ f w = -1 by omega with h | h | h
    · left; simp [h]
    · exact .inr ⟨1, by decide, by simp [h]⟩
    exact .inr ⟨2, by decide, by simp [h]⟩
  rw [obs, conj_inv hz]
  by_cases h : f z = 0
  · simpa [h] using aux z⁻¹
  simpa [ho z h] using aux z

private theorem even (hm : Odd m) (hχ : Allowed m χ) : χ (-1) = 1 := by
  have h := hχ (-1 : ZMod N).val
  rw [ZMod.natCast_zmod_val] at h
  have he : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  exact simultaneousAux he (h.resolve_left (ne_zero (by decide : 0 < 2) he))
where
  simultaneousAux {u : ℂ} (h : u ^ 2 = 1) (h' : u ^ m = 1) : u = 1 := by
    simpa [(Nat.coprime_two_left.mpr hm).gcd_eq_one] using pow_gcd_eq_one.mpr ⟨h, h'⟩

private theorem reflect (hm : Odd m) (hχ : Allowed m χ) (hN : N ∣ L)
    (i : ℕ) (hi : i ≤ L) : χ (L - i : ℕ) = χ i := by
  rw [Nat.cast_sub hi, (ZMod.natCast_eq_zero_iff _ _).mpr hN, zero_sub, ← neg_one_mul,
    map_mul, even hm hχ, one_mul]

omit [NeZero N] in
private theorem last (hf : Test m f) (ho : Oriented f) (χ : DirichletCharacter ℂ N)
    (hN : N ∣ L) : obs f (χ L) = 0 := by
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hN]
  by_cases hn : N = 1
  · subst N
    have h : f 1 = 0 := by
      by_contra he
      exact he (by simpa using ho 1 he)
    rw [show (0 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one]
    simp [obs, h]
  simp [obs, χ.map_zero' hn, hf.zero]

/-- Reflection and the strict binary tail bound recover the whole symmetrized
test row, even when the two levels differ. -/
theorem obs_eq (hm : Odd m) (hf : Test m f) (ho : Oriented f)
    (hχ : Allowed m χ) (hψ : Allowed m ψ)
    (h : (kernel χ (1 / 2)).re = (kernel ψ (1 / 2)).re) (i : ℕ) :
    obs f (χ i) = obs f (ψ i) := by
  let L := N * M * (i + 1) - 1
  have hl : L + 1 = N * M * (i + 1) := Nat.sub_add_cancel
    (Nat.mul_pos (Nat.mul_pos (NeZero.pos N) (NeZero.pos M)) (Nat.succ_pos _))
  have hi : i ≤ L := by
    have := Nat.le_mul_of_pos_left (i + 1) (Nat.mul_pos (NeZero.pos N) (NeZero.pos M))
    omega
  have hn : N ∣ L + 1 := hl.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hq : M ∣ L + 1 := hl.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have he : period χ tr (L + 1) = period ψ tr (L + 1) := by
    apply mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0)
    rw [trace_period χ hn, trace_period ψ hq, tr, tr, Complex.add_conj, Complex.add_conj, h]
  have ht := test_period hm.pos hf hχ hψ he
  rw [period, period, block_succ, block_succ, last hf ho χ hn, last hf ho ψ hq] at ht
  let x := fun j : ℕ ↦ obs f (χ (j + 1 : ℕ))
  let y := fun j : ℕ ↦ obs f (ψ (j + 1 : ℕ))
  have hz : block (x - y) (1 / 2) L = 0 := by
    simpa only [block, Pi.sub_apply, sub_mul, sum_sub_distrib, sub_eq_zero, x, y] using
      add_right_cancel ht
  cases i with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, ← (ZMod.natCast_eq_zero_iff _ _).mpr hn,
      ← (ZMod.natCast_eq_zero_iff _ _).mpr hq, last hf ho χ hn, last hf ho ψ hq]
  | succ i =>
    apply reflected_rigid (x := x) (y := y) (fun _ ↦ obs_digit hf ho (Digit.mulChar χ _))
      (fun _ ↦ obs_digit hf ho (Digit.mulChar ψ _)) hz _ i hi
    intro j hj
    rw [Pi.sub_apply, Pi.sub_apply]
    dsimp only [x, y]
    rw [show L - 1 - j + 1 = L + 1 - (j + 1) by omega,
      reflect hm hχ hn _ (by omega), reflect hm hψ hq _ (by omega)]

end

end TDCSG.Continuation.RealThermal.Half.OddTrace
