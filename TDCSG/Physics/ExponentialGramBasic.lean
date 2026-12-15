/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Exponential Gram matrices and power moments -/

@[expose] public noncomputable section

namespace TDCSG.Physics.ExponentialGram

variable {ι : Type*} [Fintype ι] {x : ι → ℝ} {a : ι → ℤ} {T : ℝ}

/-- Pair the matrix with an integer vector on both sides. -/
def form (T : ℝ) (x : ι → ℝ) (a : ι → ℤ) : ℝ :=
  ∑ i, ∑ j, (a i : ℝ) * a j * Real.exp (T * x i * x j)

/-- Power moment of the signed atomic measure at the given locations. -/
def moment (x : ι → ℝ) (a : ι → ℤ) (k : ℕ) : ℝ := ∑ i, (a i : ℝ) * x i ^ k

private theorem exp_series (t : ℝ) :
    HasSum (fun k : ℕ ↦ t ^ k / k.factorial) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable t).hasSum

/-- The exponential quadratic form sums squares of the power moments. -/
theorem hasSum_form (T : ℝ) (x : ι → ℝ) (a : ι → ℤ) :
    HasSum (fun k : ℕ ↦ T ^ k / k.factorial * moment x a k ^ 2) (form T x a) := by
  have h := hasSum_sum (s := Finset.univ) (fun i _ ↦
    hasSum_sum (s := Finset.univ) (fun j _ ↦
      (exp_series (T * x i * x j)).mul_left ((a i : ℝ) * a j)))
  unfold form
  convert h using 1
  funext k
  rw [moment, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Distinct locations separate integer weights by moments of order below the sample size. -/
theorem exists_moment_ne_zero (hx : Function.Injective x) (ha : a ≠ 0) :
    ∃ k < Fintype.card ι, moment x a k ≠ 0 := by
  by_contra! he
  let e := (Fintype.equivFin ι).symm
  have hz : (fun j ↦ (a (e j) : ℝ)) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hx.comp e.injective) fun k ↦ by
      simpa only [Function.comp_apply, Equiv.sum_comp, moment] using
        ((e.sum_comp (fun i ↦ (a i : ℝ) * x i ^ (k : ℕ))).trans (he _ k.isLt))
  apply ha
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  simpa using congrFun hz j

/-- Strict positivity follows from just one nonzero moment. -/
theorem form_pos (hT : 0 < T) (hx : Function.Injective x) (ha : a ≠ 0) :
    0 < form T x a := by
  obtain ⟨k, -, hk⟩ := exists_moment_ne_zero hx ha
  exact lt_of_lt_of_le (by positivity) (le_hasSum (hasSum_form T x a) k (by
    intro j _
    positivity))

/-- The signed sum along a column is controlled by the same moments. -/
theorem hasSum_column (T y : ℝ) (x : ι → ℝ) (a : ι → ℤ) :
    HasSum (fun k : ℕ ↦ T ^ k / k.factorial * moment x a k * y ^ k)
      (∑ i, (a i : ℝ) * Real.exp (T * x i * y)) := by
  have h := hasSum_sum (s := Finset.univ) (fun i _ ↦
    (exp_series (T * x i * y)).mul_left (a i : ℝ))
  convert h using 1
  funext k
  simp only [moment, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring


private theorem abs_moment_le {H : ℕ} (hH : 0 < H) (hn : Fintype.card ι ≤ H ^ 2)
    (hx : ∀ i, |x i| ≤ 1) (ha : ∀ i, |a i| < (H : ℤ)) (k : ℕ) :
    |moment x a k| < (H : ℝ) ^ 3 := by
  calc
    _ ≤ ∑ i, |(a i : ℝ) * x i ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, ((H : ℝ) - 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_pow]
      have hi : |(a i : ℝ)| ≤ (H : ℝ) - 1 := by
        exact_mod_cast (show |a i| ≤ (H : ℤ) - 1 by have := ha i; omega)
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (hx i))).trans hi
    _ = (Fintype.card ι : ℝ) * (H - 1 : ℝ) := by simp [mul_sub]
    _ ≤ (H : ℝ) ^ 2 * (H - 1 : ℝ) := by
      have h : (1 : ℝ) ≤ H := by exact_mod_cast hH
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (sub_nonneg.mpr h)
    _ < _ := by nlinarith [sq_pos_of_pos (Nat.cast_pos (α := ℝ) |>.mpr hH)]

/-- A common code for the first moments, with mesh one over the fourth power of the height. -/
private def code (H : ℕ) (s : ℝ) : ℕ := ⌊(s + (H : ℝ) ^ 3) * (H : ℝ) ^ 4⌋₊

private theorem code_lt {H : ℕ} {s : ℝ} (hH : 2 ≤ H) (hs : |s| < (H : ℝ) ^ 3) :
    code H s < H ^ 8 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hs
  have h : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have h₀ : 0 < (H : ℝ) := by linarith
  apply (Nat.floor_lt (mul_nonneg (by linarith : 0 ≤ s + (H : ℝ) ^ 3)
    (pow_nonneg h₀.le 4))).mpr
  push_cast
  calc
    _ < 2 * (H : ℝ) ^ 3 * (H : ℝ) ^ 4 := by gcongr; linarith
    _ ≤ (H : ℝ) * (H : ℝ) ^ 3 * (H : ℝ) ^ 4 := by gcongr
    _ = _ := by ring

private theorem close_of_code_eq {H : ℕ} {s t : ℝ} (hH : 0 < H)
    (hs : |s| < (H : ℝ) ^ 3) (ht : |t| < (H : ℝ) ^ 3) (he : code H s = code H t) :
    |s - t| ≤ 1 / (H : ℝ) ^ 4 := by
  let f (u : ℝ) := (u + (H : ℝ) ^ 3) * (H : ℝ) ^ 4
  have h (u : ℝ) (hu : |u| < (H : ℝ) ^ 3) : 0 ≤ f u :=
    mul_nonneg (by linarith [(abs_lt.mp hu).1]) (by positivity)
  have h₁ := Nat.floor_le (h s hs)
  have h₂ := Nat.floor_le (h t ht)
  have h₃ := Nat.lt_floor_add_one (f s)
  have h₄ := Nat.lt_floor_add_one (f t)
  change ⌊f s⌋₊ = ⌊f t⌋₊ at he
  rw [he] at h₁ h₃
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (show 0 < (H : ℝ) ^ 4 by positivity),
    ← abs_mul, show (s - t) * (H : ℝ) ^ 4 = f s - f t by unfold f; ring, abs_le]
  constructor <;> linarith

/-- The coefficient alphabet of size `A` may be smaller than the height `H` controlling
the mesh. Two vectors with identical codes supply a short integer difference. -/
theorem exists_small_moments_of_card_lt {A H L : ℕ} (hA : 2 ≤ A) (hAH : A ≤ H)
    (hn : Fintype.card ι ≤ H ^ 2) (hL : (H ^ 8) ^ L < A ^ Fintype.card ι)
    (hx : ∀ i, |x i| ≤ 1) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ (∀ i, |a i| < (A : ℤ)) ∧
      ∀ k < L, |moment x a k| ≤ 1 / (H : ℝ) ^ 4 := by
  classical
  have hH := hA.trans hAH
  let v (b : ι → Fin A) (i : ι) : ℤ := (b i).val
  have hv (b : ι → Fin A) (i : ι) : |v b i| < (H : ℤ) := by
    simpa [v] using (b i).isLt.trans_le hAH
  have hb (b : ι → Fin A) (k : ℕ) := abs_moment_le (by omega) hn hx (hv b) k
  let record (b : ι → Fin A) (k : Fin L) : Fin (H ^ 8) :=
    ⟨code H (moment x (v b) k), code_lt hH (hb b k)⟩
  obtain ⟨b, c, hbc, he⟩ := Fintype.exists_ne_map_eq_of_card_lt record (by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hL)
  refine ⟨v b - v c, ?_, ?_, ?_⟩
  · intro hz
    apply hbc
    funext i
    apply Fin.ext
    simpa [v] using congrFun (sub_eq_zero.mp hz) i
  · intro i
    have hi := (b i).isLt
    have hj := (c i).isLt
    simp only [v, Pi.sub_apply, abs_lt]
    omega
  · intro k hk
    have h := close_of_code_eq (by omega : 0 < H) (hb b k) (hb c k)
      (congrArg Fin.val (congrFun he ⟨k, hk⟩))
    simpa only [moment, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib] using h

/-- At the full coefficient alphabet the counting condition simplifies. -/
theorem exists_small_moments {H L : ℕ} (hH : 2 ≤ H) (hn : Fintype.card ι ≤ H ^ 2)
    (hL : 8 * L < Fintype.card ι) (hx : ∀ i, |x i| ≤ 1) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ (∀ i, |a i| < (H : ℤ)) ∧
      ∀ k < L, |moment x a k| ≤ 1 / (H : ℝ) ^ 4 := by
  apply exists_small_moments_of_card_lt hH le_rfl hn _ hx
  rw [← pow_mul]
  exact pow_lt_pow_right₀ hH hL

/-- The same envelope works below the cutoff by coding and above it by size. -/
private theorem moment_le {H t : ℕ} (hH : H = 2 ^ t) (hn : Fintype.card ι ≤ H ^ 2)
    (hx : ∀ i, |x i| ≤ 1) (ha : ∀ i, |a i| < (H : ℤ))
    (hm : ∀ k < 7 * t, |moment x a k| ≤ 1 / (H : ℝ) ^ 4) (k : ℕ) :
    |moment x a k| ≤ (1 + 2 ^ k) / (H : ℝ) ^ 4 := by
  have h₀ : 0 < H := hH ▸ by positivity
  by_cases hk : k < 7 * t
  · exact (hm _ hk).trans (by gcongr; simp)
  refine (abs_moment_le h₀ hn hx ha k).le.trans ?_
  rw [le_div_iff₀ (by positivity), ← pow_add]
  have h : H ^ (3 + 4) ≤ 2 ^ k := by
    rw [hH, ← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (by decide) (le_of_not_gt hk)
  exact (show (H : ℝ) ^ (3 + 4) ≤ 2 ^ k by exact_mod_cast h).trans (by linarith)

private theorem column_le {y H : ℝ} (hT : 0 < T) (hy : |y| ≤ 1)
    (hm : ∀ k : ℕ, |moment x a k| ≤ (1 + 2 ^ k) / H ^ 4) :
    |∑ i, (a i : ℝ) * Real.exp (T * x i * y)| ≤
      (Real.exp T + Real.exp (2 * T)) / H ^ 4 := by
  have hb := ((exp_series T).add (exp_series (2 * T))).div_const (H ^ 4)
  have h (k : ℕ) :
      |T ^ k / k.factorial * moment x a k * y ^ k| ≤
        (T ^ k / k.factorial + (2 * T) ^ k / k.factorial) / H ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < T ^ k / k.factorial), abs_pow]
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hy)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hm k) (by positivity)).trans_eq ?_
    ring
  have hs := hasSum_column T y x a
  exact abs_le'.mpr ⟨hasSum_le (fun k ↦ (abs_le'.mp (h k)).1) hs hb,
    hasSum_le (fun k ↦ (abs_le'.mp (h k)).2) hs.neg hb⟩

private theorem envelope_lt {H : ℝ} (hH : 2 ≤ H) (he : Real.exp T ≤ H) :
    (Real.exp T + Real.exp (2 * T)) / H ^ 4 < 1 / H := by
  have hp : 0 < H := by linarith
  rw [two_mul, Real.exp_add]
  calc
    _ ≤ (H + H * H) / H ^ 4 := by gcongr
    _ < _ := by
      rw [div_lt_div_iff₀ (by positivity) hp]
      have hs : H + H * H < H * H * H := by
        nlinarith [mul_le_mul_of_nonneg_right hH (sq_nonneg H)]
      simpa only [one_mul, show H ^ 4 = H * H * H * H by ring] using
        mul_lt_mul_of_pos_right hs hp

/-- Simultaneously small signed sums at every requested column, with a separate
bit budget for the coefficients. The column family need not be finite. -/
theorem exists_small_columns {κ : Type*} {y : κ → ℝ} {t p : ℕ} (ht : 0 < t) (htp : t ≤ p)
    (hT : 0 < T) (he : Real.exp T ≤ 2 ^ p) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1)
    (hn : Fintype.card ι ≤ (2 ^ p : ℕ) ^ 2) (hc : 56 * p * p < t * Fintype.card ι) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ (∀ i, |a i| < 2 ^ t) ∧
      ∀ j, |∑ i, (a i : ℝ) * Real.exp (T * x i * y j)| < 1 / (2 : ℝ) ^ p := by
  have hA : 2 ≤ (2 : ℕ) ^ t :=
    (pow_one (2 : ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) ht)
  have hAH := Nat.pow_le_pow_right (by decide : 0 < 2) htp
  have hL : ((2 ^ p : ℕ) ^ 8) ^ (7 * p) < (2 ^ t : ℕ) ^ Fintype.card ι := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, show p * (8 * (7 * p)) = 56 * p * p by ring]
    exact pow_lt_pow_right₀ (by decide) hc
  obtain ⟨a, ha, hb, hm⟩ := exists_small_moments_of_card_lt hA hAH hn hL hx
  refine ⟨a, ha, by exact_mod_cast hb, fun j ↦ ?_⟩
  have hb' (i) : |a i| < ((2 ^ p : ℕ) : ℤ) := (hb i).trans_le (by exact_mod_cast hAH)
  have hH : (2 : ℝ) ≤ ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast hA.trans hAH
  have he' : Real.exp T ≤ ((2 ^ p : ℕ) : ℝ) := by simpa using he
  simpa using (column_le hT (hy j) (moment_le rfl hn hx hb' hm)).trans_lt (envelope_lt hH he')

/-- The denominator makes sufficiently small column sums vanish exactly. -/
private theorem column_eq_zero {H D : ℕ} {y : ℝ} (hD : 0 < D) (hd : D ≤ H)
    (hz : ∀ i, ∃ z : ℤ, (D : ℝ) * Real.exp (T * x i * y) = z)
    (hs : |∑ i, (a i : ℝ) * Real.exp (T * x i * y)| < 1 / H) :
    ∑ i, (a i : ℝ) * Real.exp (T * x i * y) = 0 := by
  choose z he using hz
  have hp : 0 < (D : ℝ) := by positivity
  have heq : (D : ℝ) * (∑ i, (a i : ℝ) * Real.exp (T * x i * y)) =
      ((∑ i, a i * z i : ℤ) : ℝ) := by
    rw [Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, he]
  have h : |∑ i, a i * z i| < (1 : ℤ) := by
    suffices h : |((∑ i, a i * z i : ℤ) : ℝ)| < 1 by exact_mod_cast h
    rw [← heq, abs_mul, abs_of_pos hp, mul_comm, ← lt_div_iff₀ hp]
    exact hs.trans_le (one_div_le_one_div_of_le hp (by exact_mod_cast hd))
  have hzero : ∑ i, a i * z i = 0 := by
    rw [abs_lt] at h
    omega
  rw [hzero, Int.cast_zero] at heq
  exact (mul_eq_zero.mp heq).resolve_left hp.ne'

/-- One nonzero column already puts the number of locations below the square of the
height. This removes a sample-size assumption from the moment estimate. -/
private theorem coarse_bound {H D : ℕ} {y : ℝ} (hD : 0 < D) (hd : D ≤ H)
    (hT : 0 < T) (he : Real.exp T ≤ H) (hi : Function.Injective x)
    (hx : ∀ i, |x i| ≤ 1) (hy : |y| ≤ 1) (hy₀ : y ≠ 0)
    (hz : ∀ i, ∃ z : ℤ, (D : ℝ) * Real.exp (T * x i * y) = z) :
    Fintype.card ι ≤ H ^ 2 := by
  choose z hz using hz
  have h (i : ι) : 0 < z i := by
    suffices (0 : ℝ) < z i by exact_mod_cast this
    rw [← hz]
    positivity
  have h' (i : ι) : z i ≤ ((H ^ 2 : ℕ) : ℤ) := by
    suffices (z i : ℝ) ≤ (H : ℝ) ^ 2 by exact_mod_cast this
    rw [← hz, sq]
    refine mul_le_mul (by exact_mod_cast hd) ((Real.exp_le_exp.mpr ?_).trans he)
      (Real.exp_pos _).le (by positivity)
    rw [mul_assoc]
    apply mul_le_of_le_one_right hT.le
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans (hx i)
  have hi' : Function.Injective z := by
    intro i j hij
    have heq := (hz i).trans ((congrArg Int.cast hij).trans (hz j).symm)
    exact hi (mul_left_cancel₀ hT.ne' (mul_right_cancel₀ hy₀
      (Real.exp_injective (mul_left_cancel₀ (by positivity : (D : ℝ) ≠ 0) heq))))
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.Icc 1
    ((H ^ 2 : ℕ) : ℤ)) z (fun i _ ↦ Finset.mem_Icc.mpr ⟨h i, h' i⟩) hi'.injOn
  simpa only [Finset.card_univ, Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast] using hc

/-- A matrix of bounded real exponentials with a common denominator has few rows
if its columns separate integer weights. The location lists may be different. -/
theorem card_le_of_separates {κ : Type*} {y : κ → ℝ} {t D : ℕ} (ht : 0 < t)
    (hD : 0 < D) (hd : D ≤ 2 ^ t) (hT : 0 < T) (he : Real.exp T ≤ 2 ^ t)
    (hi : Function.Injective x) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1)
    (hy₀ : ∃ j, y j ≠ 0)
    (hz : ∀ i j, ∃ z : ℤ, (D : ℝ) * Real.exp (T * x i * y j) = z)
    (hs : ∀ a : ι → ℤ, (∀ j, ∑ i, (a i : ℝ) * Real.exp (T * x i * y j) = 0) → a = 0) :
    Fintype.card ι ≤ 56 * t := by
  by_contra! hn
  obtain ⟨j, hj⟩ := hy₀
  have he' : Real.exp T ≤ ((2 ^ t : ℕ) : ℝ) := by simpa using he
  have hc := coarse_bound hD hd hT he' hi hx (hy j) hj (fun i ↦ hz i j)
  have hb : 56 * t * t < t * Fintype.card ι := by
    rw [mul_comm (56 * t)]
    exact Nat.mul_lt_mul_of_pos_left hn ht
  obtain ⟨a, ha, -, hm⟩ := exists_small_columns ht le_rfl hT he hx hy hc hb
  exact ha (hs a fun k ↦ column_eq_zero hD hd (fun i ↦ hz i k) (by simpa using hm k))

/-- The columns at the original locations separate integer weights. -/
theorem symmetric_columns_separate (hT : 0 < T) (hi : Function.Injective x) (a : ι → ℤ)
    (ha : ∀ j, ∑ i, (a i : ℝ) * Real.exp (T * x i * x j) = 0) : a = 0 := by
  by_contra h
  apply (form_pos hT hi h).ne'
  unfold form
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← zero_mul (a j : ℝ), ← ha j, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A finite symmetric exponential correlation matrix has at most 56 locations per
bit of height. Neither the number of locations nor their minimum spacing is an input. -/
theorem card_le {t D : ℕ} (ht : 0 < t) (hD : 0 < D) (hd : D ≤ 2 ^ t)
    (hT : 0 < T) (he : Real.exp T ≤ 2 ^ t) (hi : Function.Injective x)
    (hx : ∀ i, |x i| ≤ 1)
    (hz : ∀ i j, ∃ z : ℤ, (D : ℝ) * Real.exp (T * x i * x j) = z) :
    Fintype.card ι ≤ 56 * t := by
  by_cases hx₀ : ∃ i, x i ≠ 0
  · exact card_le_of_separates ht hD hd hT he hi hx hx hx₀ hz (symmetric_columns_separate hT hi)
  · push Not at hx₀
    exact (Fintype.card_le_one_iff.mpr fun i j ↦ hi ((hx₀ i).trans (hx₀ j).symm)).trans
      (by omega)

end TDCSG.Physics.ExponentialGram
