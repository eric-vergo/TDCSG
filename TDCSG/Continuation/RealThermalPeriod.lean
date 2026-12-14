/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.RealThermalBlock

/-!
# Trimming and subsampling a common period
-/

@[expose] public section

open ComplexConjugate

namespace TDCSG.Continuation.RealThermal

open DigitNorm RationalRow

noncomputable section

variable {N M n a b : ℕ}

private theorem last (χ : DirichletCharacter ℂ N) (hN : N ∣ n + 1) :
    tr (sample χ 1 n) = 0 ∨ tr (sample χ 1 n) = 2 := by
  rw [sample, one_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hN]
  have he : χ 0 * (χ 0 - 1) = 0 := by rw [mul_sub, ← map_mul]; simp
  rcases mul_eq_zero.mp he with hz | hz
  · exact .inl (by rw [hz, tr_zero])
  exact .inr (by rw [sub_eq_zero.mp hz, tr_one])

/-- The last difference at a common period vanishes, including at modulus one. -/
theorem full_period (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hN : N ∣ n + 1) (hM : M ∣ n + 1) (hn : 14 ≤ n)
    (ha : 0 < a) (hab : a < b) (hc : a.Coprime b) (hb : 3 ≤ b)
    (hz : block (diff (sample χ 1) (sample ψ 1)) ((a : ℂ) / b) (n + 1) = 0) :
    ∀ i < n + 1, tr (sample χ 1 i) = tr (sample ψ 1 i) := by
  have hd := (sample_rows χ ψ 1).bounds
  have hi := integral_last hd.integral hc (by omega) hz
  have he : diff (sample χ 1) (sample ψ 1) n = 0 := by
    have hm := small hi fun σ ↦ by
      rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast]
      have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
      apply (div_lt_one (by linarith : (0 : ℝ) < b)).mpr
      rw [diff]
      rcases last χ hN with h | h <;> rcases last ψ hM with k | k <;>
        norm_num [h, k, map_ofNat] <;> linarith
    exact (div_eq_zero_iff.mp hm).resolve_right (Nat.cast_ne_zero.mpr (by omega))
  rw [block_succ, he, zero_mul, add_zero] at hz
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · have hp : 1 * (n - 1) + 2 = n + 1 := by omega
    exact RealThermal.block_rigid χ ψ (by rwa [hp]) (by rwa [hp]) hn ha hab hc hb
      (.inl rfl) hz i hi
  exact sub_eq_zero.mp he

private theorem vanishes (χ : DirichletCharacter ℂ N) (hN : 2 ∣ N) (i : ℕ) :
    sample χ 1 (2 * i + 1) = 0 := by
  rw [sample, one_mul]
  apply χ.map_nonunit
  rw [ZMod.isUnit_iff_coprime]
  intro h
  have ht : Nat.Coprime 2 2 := h.of_dvd (by omega) hN
  exact absurd ht (by decide)

private theorem compress (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hN : 2 ∣ N) (hM : 2 ∣ M) (z : ℂ) (k : ℕ) :
    block (diff (sample χ 1) (sample ψ 1)) z (2 * k) =
      block (diff (sample χ 2) (sample ψ 2)) (z ^ 2) k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [Nat.mul_succ, block_succ, block_succ, ih, block_succ, diff, diff,
      vanishes χ hN, vanishes ψ hM, sub_self, zero_mul, add_zero, ← pow_mul]
    simp [diff, sample]

/-- At one half and even levels the odd entries form a base-four block. -/
theorem even_period (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ M)
    (hN : N ∣ 2 * n) (hM : M ∣ 2 * n) (hn : 14 ≤ n) (hu : 2 ∣ N) (hv : 2 ∣ M)
    (hz : block (diff (sample χ 1) (sample ψ 1)) (1 / 2) (2 * n) = 0) :
    ∀ i < 2 * n, tr (sample χ 1 i) = tr (sample ψ 1 i) := by
  rw [compress χ ψ hu hv, show (1 / 2 : ℂ) ^ 2 = (↑(1 : ℕ) : ℂ) / ↑(4 : ℕ) by norm_num] at hz
  have hp : 2 * (n - 1) + 2 = 2 * n := by omega
  have he := RealThermal.block_rigid χ ψ (s := 2) (by rwa [hp]) (by rwa [hp]) hn
    (by decide) (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩) hz
  intro i hi
  rcases show i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 by omega with h | h
  · rw [h]
    simpa [sample] using he (i / 2) (by omega)
  rw [h, vanishes χ hu, vanishes ψ hv]

end

end TDCSG.Continuation.RealThermal
