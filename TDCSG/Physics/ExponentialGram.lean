/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ExponentialGramBasic
public import Mathlib.NumberTheory.Real.Irrational

/-! # An irrational entry on a rationally independent triple

Integer combinations in a box give a grid whose common denominator grows
at most exponentially in the product of two side lengths.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.ExponentialGram

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {v : ι → ℝ} {w : κ → ℝ}
  {m n : ℕ} {t : ℝ}

/-- Normalize each grid separately so all its points lie in the unit interval about zero. -/
def scale (v : ι → ℝ) : ℝ := 1 + ∑ i, |v i|

theorem scale_pos (v : ι → ℝ) : 0 < scale v := by
  unfold scale
  positivity

/-- Scaled sums with coefficients from zero through `m - 1`. -/
def grid (v : ι → ℝ) (m : ℕ) (a : ι → Fin m) : ℝ :=
  (∑ i, ((a i).val : ℝ) * v i) / (m * scale v)

theorem grid_le (v : ι → ℝ) (hm : 0 < m) (a : ι → Fin m) :
    |grid v m a| ≤ 1 := by
  have hp := scale_pos v
  rw [grid, abs_div, abs_of_pos (by positivity : 0 < (m : ℝ) * scale v),
    div_le_one (by positivity)]
  calc
    _ ≤ ∑ i, |((a i).val : ℝ) * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (m : ℝ) * |v i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (a i).isLt.le) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum, scale]; gcongr; simp

theorem grid_injective (hv : LinearIndependent ℚ v) (hm : 0 < m) :
    Function.Injective (grid v m) := by
  intro a b h
  have hp := scale_pos v
  have he := (div_left_inj₀ (by positivity : (m : ℝ) * scale v ≠ 0)).mp h
  have hc := Fintype.linearIndependent_iffₛ.mp hv (fun i ↦ ((a i).val : ℚ))
    (fun i ↦ ((b i).val : ℚ)) (by simpa only [Rat.smul_def, Rat.cast_natCast] using he)
  funext i
  exact Fin.ext (by exact_mod_cast hc i)

/-- Clear one raised rational entry by padding its denominator to a fixed power. -/
private theorem clear_power (q : ℚ) {d k : ℕ} (hk : k ≤ d) :
    ∃ z : ℤ, (q.den : ℝ) ^ d * (q : ℝ) ^ k = z := by
  refine ⟨(q.den : ℤ) ^ (d - k) * q.num ^ k, ?_⟩
  have hq : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [← Nat.sub_add_cancel hk, pow_add, mul_assoc, ← mul_pow, Rat.cast_def, mul_div_cancel₀ _ hq,
    Nat.sub_add_cancel hk]
  push_cast
  rfl

/-- Each grid entry is a monomial in the original entries. -/
theorem grid_exp (t : ℝ) (v : ι → ℝ) (w : κ → ℝ)
    (hm : 0 < m) (hn : 0 < n) (a : ι → Fin m) (b : κ → Fin n) :
    Real.exp (((m * n : ℕ) : ℝ) * (t * scale v * scale w) * grid v m a * grid w n b) =
      ∏ i, ∏ j, Real.exp (t * v i * w j) ^ ((a i).val * (b j).val) := by
  have hv := scale_pos v
  have hw := scale_pos w
  let k (i : ι) (j : κ) := (a i).val * (b j).val
  have he : ((m * n : ℕ) : ℝ) * (t * scale v * scale w) * grid v m a * grid w n b =
      ∑ i, ∑ j, (k i j : ℝ) * (t * v i * w j) := by
    rw [show ((m * n : ℕ) : ℝ) * (t * scale v * scale w) * grid v m a * grid w n b =
        t * ((∑ i, ((a i).val : ℝ) * v i) * ∑ j, ((b j).val : ℝ) * w j) by
      rw [grid, grid, Nat.cast_mul]
      field_simp]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold k
    rw [Nat.cast_mul]
    ring
  rw [he]
  simp only [Real.exp_sum, Real.exp_nat_mul, k]

/-- The original denominators need only be multiplied once each before raising to `m * n`. -/
theorem grid_integral {q : ι → κ → ℚ} (hq : ∀ i j, Real.exp (t * v i * w j) = q i j)
    (hm : 0 < m) (hn : 0 < n) (a : ι → Fin m) (b : κ → Fin n) :
    ∃ z : ℤ, (((∏ i, ∏ j, (q i j).den) ^ (m * n) : ℕ) : ℝ) *
      Real.exp (((m * n : ℕ) : ℝ) * (t * scale v * scale w) * grid v m a * grid w n b) = z := by
  have hk (i : ι) (j : κ) : (a i).val * (b j).val ≤ m * n :=
    Nat.mul_le_mul (a i).isLt.le (b j).isLt.le
  choose z hz using fun i j ↦ clear_power (q i j) (hk i j)
  refine ⟨∏ i, ∏ j, z i j, ?_⟩
  rw [grid_exp t v w hm hn]
  simp only [hq, Nat.cast_pow, Nat.cast_prod,
    Int.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib, hz]

/-- Rationality on the generating rectangle controls the heights on every grid. -/
theorem grid_heights (ht : 0 < t) (hr : ∀ i j, ¬ Irrational (Real.exp (t * v i * w j))) :
    ∃ K : ℕ, 0 < K ∧ ∀ m n : ℕ, 0 < m → 0 < n → ∃ (D : ℕ) (T : ℝ),
      0 < D ∧ D ≤ 2 ^ (K * (m * n)) ∧ 0 < T ∧ Real.exp T ≤ 2 ^ (K * (m * n)) ∧
      ∀ a b, ∃ z : ℤ, (D : ℝ) * Real.exp (T * grid v m a * grid w n b) = z := by
  choose q hq using fun i j ↦ exists_rat_of_not_irrational (hr i j)
  let B := ∏ i, ∏ j, (q i j).den
  have hB : 0 < B := Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  let S := t * scale v * scale w
  have hS : 0 < S := mul_pos (mul_pos ht (scale_pos _)) (scale_pos _)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (max (B : ℝ) (Real.exp S))
    (by norm_num : (1 : ℝ) < 2)
  have hK₁ : B ≤ 2 ^ K := by exact_mod_cast ((le_max_left _ _).trans hK.le)
  have hK₂ : Real.exp S ≤ 2 ^ K := (le_max_right _ _).trans hK.le
  have hp : 0 < K := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hK₂
    exact (Real.one_lt_exp_iff.mpr hS).not_ge hK₂
  refine ⟨K, hp, fun m n hm hn ↦ ⟨B ^ (m * n), ((m * n : ℕ) : ℝ) * S, by positivity,
    ?_, by positivity, ?_, grid_integral hq hm hn⟩⟩
  · rw [pow_mul (2 : ℕ) K]
    exact Nat.pow_le_pow_left hK₁ _
  · rw [Real.exp_nat_mul, pow_mul (2 : ℝ) K]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hK₂ _

/-- Some entry on a rationally independent triple must be irrational. -/
theorem irrational_entry {v : Fin 3 → ℝ} (ht : 0 < t) (hv : LinearIndependent ℚ v) :
    ∃ i j, Irrational (Real.exp (t * v i * v j)) := by
  by_contra! hr
  obtain ⟨K, hK, h⟩ := grid_heights ht hr
  let m := 56 * K + 1
  have hm : 0 < m := by unfold m; omega
  obtain ⟨D, T, hD, hd, hT, he, hz⟩ := h m m hm hm
  have hc := card_le (by positivity) hD hd hT he (grid_injective hv hm) (grid_le v hm) hz
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
  have hlt : 56 * K < m := by unfold m; omega
  exact hc.not_gt (by simpa only [show m ^ 3 = m * (m * m) by ring, mul_assoc] using
    mul_lt_mul_of_pos_right hlt (by positivity : 0 < m * m))

/-- The five consecutive powers supply all entries of the symmetric triple. -/
theorem irrational_pow {u : ℝ} (ht : 0 < t) (hu : LinearIndependent ℚ ![(1 : ℝ), u, u ^ 2]) :
    ∃ j : ℕ, j ≤ 4 ∧ Irrational (Real.exp (t * u ^ j)) := by
  obtain ⟨i, j, hij⟩ := irrational_entry ht hu
  have h (k : Fin 3) : ![(1 : ℝ), u, u ^ 2] k = u ^ k.val := by fin_cases k <;> simp
  refine ⟨i.val + j.val, by omega, ?_⟩
  rwa [h, h, mul_assoc, ← pow_add] at hij

end TDCSG.Physics.ExponentialGram
