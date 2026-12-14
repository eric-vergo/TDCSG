/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SimplexAdjointAttain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The exact cost of positivity for simultaneous selectors

The positive and symmetric optima agree at zero and both singular endpoints.
At every other overlap in the closed range, positivity strictly increases the error.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace TensorProduct

namespace TDCSG.Physics.Holography.SimplexDetector.Adjoint

variable {ι H K : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {k a b r E : ℝ} {u : ι → H} {e : ι → K}

variable {T p t : ℝ}

private theorem negative (hk : 2 ≤ k) (hr : r < 0) (hb : 0 < b) (hb' : b < 1)
    (hn : a ^ 2 + b ^ 2 = 1) (ht : 0 < T) (hT : T ^ 2 = (k * a) ^ 2 + b ^ 2) :
    (k ^ 2 * r / (T + (k - 1) * b)) ^ 2 < (k * r) ^ 2 := by
  have hk' : 0 < k := by linarith
  have hl : 0 < k - 1 := by linarith
  have hs : (k - (k - 1) * b) ^ 2 < T ^ 2 := by
    have h := mul_pos (mul_pos hk' hl) (mul_pos hb (sub_pos.mpr hb'))
    linear_combination -hT - k ^ 2 * hn + 2 * h
  have hd : k < T + (k - 1) * b := by nlinarith [sq_nonneg (k - (k - 1) * b - T)]
  have hdist : k * r < k ^ 2 * r / (T + (k - 1) * b) := by
    rw [lt_div_iff₀ (by positivity)]
    linear_combination mul_lt_mul_of_neg_left hd (mul_neg_of_pos_of_neg hk' hr)
  have hsign : k ^ 2 * r / (T + (k - 1) * b) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hr) (by positivity)
  nlinarith

private theorem positive (hk : 2 ≤ k) (hr : 0 < r) (hb : 0 < b)
    (hn : a ^ 2 + b ^ 2 = 1) (hw : k * r = (k + 1) * a ^ 2 - 1)
    (ht : 0 < T) (hT : T ^ 2 = (k * a) ^ 2 + b ^ 2) (hp : p * b = a)
    (he : 2 * t ^ 2 + p * t = 2 * k + 1) (hcap : t ^ 2 ≤ k) :
    (k ^ 2 * r / (T + (k - 1) * b)) ^ 2 < curved k b p t := by
  have hk' : 0 < k := by linarith
  have hl : 0 < k - 1 := by linarith
  let q := 2 * t + p
  let z := b * (k - t ^ 2)
  let L := Real.sqrt (q ^ 2 + 1)
  have hL : L ^ 2 = q ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hq : 3 < L := by
    have htq : t * q = 2 * k + 1 := by unfold q; linarith
    have h := mul_le_mul_of_nonneg_right hcap (sq_nonneg q)
    rw [← mul_pow, htq] at h
    have h' : 9 < q ^ 2 := by
      apply lt_of_mul_lt_mul_left _ hk'.le
      nlinarith [sq_nonneg (k - 2)]
    have : 0 ≤ L := Real.sqrt_nonneg _
    nlinarith
  have hid : k ^ 2 * r = (k * a * q + 2 * k * b) * z := by
    have hx : k * a - t * b = q * z := by
      unfold q z
      linear_combination t * b * he - k * hp
    have hy : (k + 1 - t ^ 2) * b - t * a = -z := by
      unfold z
      linear_combination -b * he + t * hp
    have heq := congrArg (fun x : ℝ ↦ k * a * x) hx
    unfold z at heq hy ⊢
    linear_combination k * hw + k * hn + heq - k * b * hy
  have hz : 0 < z := by
    refine lt_of_le_of_ne (mul_nonneg hb.le (sub_nonneg.mpr hcap)) ?_
    intro h
    rw [← h, mul_zero] at hid
    exact (mul_pos (sq_pos_of_pos hk') hr).ne hid.symm
  have hcs : k * a * q + b ≤ T * L := by
    have hs : (k * a * q + b) ^ 2 ≤ (T * L) ^ 2 := by
      rw [mul_pow, hT, hL]
      linear_combination sq_nonneg (k * a - b * q)
    have : 0 < T * L := mul_pos ht (by linarith)
    nlinarith
  have hlt : k * a * q + 2 * k * b < (T + (k - 1) * b) * L := by
    have h : 2 * k - 1 < (k - 1) * L := by nlinarith
    linear_combination hcs + b * h
  have hbound : k ^ 2 * r / (T + (k - 1) * b) < z * L := by
    rw [div_lt_iff₀ (by positivity), hid]
    linear_combination z * hlt
  have hsq := pow_lt_pow_left₀ hbound (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow z, hL] at hsq
  exact hsq

/-- Strict cost at every nonzero overlap strictly between the singularities. -/
theorem strict_gap (hk : 2 ≤ k) (hr : -1 / k < r) (hr' : r < 1) (hr₀ : r ≠ 0) :
    value k r < optimum k r := by
  let a := Real.sqrt ((1 + k * r) / (k + 1))
  let b := Real.sqrt (k * (1 - r) / (k + 1))
  have hk' : 0 < k := by linarith
  have hm : 0 < k + 1 := by linarith
  have ha : 0 < a := Real.sqrt_pos_of_pos (div_pos
    (by linarith [(div_lt_iff₀ hk').mp hr]) hm)
  have hb : 0 < b := Real.sqrt_pos_of_pos (div_pos (mul_pos hk' (sub_pos.mpr hr')) hm)
  obtain ⟨hn, hw, _, hT, ht, _⟩ := weights hk hr.le hr'.le
  change a ^ 2 + b ^ 2 = 1 at hn
  change k * r = (k + 1) * a ^ 2 - 1 at hw
  dsimp only [value, optimum, amplitude]
  apply div_lt_div_of_pos_right _ (sq_pos_of_pos hm)
  rcases hr₀.lt_or_gt with h | h
  · rw [ite_eq_left h.le]
    exact negative hk h hb (by nlinarith) hn ht hT
  rw [ite_eq_right h.not_ge, ite_eq_right hr'.ne]
  have hp : 1 ≤ k * (a / b) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hb)]
    linarith [mul_pos hk' h]
  obtain ⟨_, he, hcap⟩ := root_spec hk (div_pos ha hb).le hp
  exact positive hk h hb hn hw ht hT (div_mul_cancel₀ a hb.ne') he hcap

/-- The only overlaps at which positivity is free. -/
theorem equality_iff (hk : 2 ≤ k) (hr : -1 / k ≤ r) (hr' : r ≤ 1) :
    value k r = optimum k r ↔ r = -1 / k ∨ r = 0 ∨ r = 1 := by
  have hk' : 0 < k := by linarith
  constructor
  · intro h
    by_contra! h'
    exact (strict_gap hk (lt_of_le_of_ne hr (Ne.symm h'.1))
      (lt_of_le_of_ne hr' h'.2.2) h'.2.1).ne h
  rintro (rfl | rfl | rfl)
  · rw [value_left hk]
    dsimp only [optimum]
    rw [ite_eq_left (div_nonpos_of_nonpos_of_nonneg (by norm_num) hk'.le),
      mul_div_cancel₀ _ hk'.ne']
    norm_num
  · simp [value, amplitude, optimum]
  · simp [value_right hk, optimum]

/-- No positive measurement attains the adjoint optimum in the strict regime. -/
theorem not_realizable (hk : 2 ≤ k) (hc : (Fintype.card ι : ℝ) = k + 1)
    (hr : -1 / k < r) (hr' : r < 1) (hr₀ : r ≠ 0)
    (hu : Common u r) (he : Orthonormal ℂ e) : ¬Realizable u e (value k r) :=
  fun h ↦ (strict_gap hk hr hr' hr₀).not_ge
    ((SimplexDetector.optimal hk hc hr hr' hu he).2 h)

/-- Without the adjoint test, dual vectors select the labels exactly.
Split the unused action equally to get a resolution on the entire ambient space. -/
theorem exact_without_adjoint (hk : 2 ≤ k) (hc : (Fintype.card ι : ℝ) = k + 1)
    (hr : -1 / k < r) (hr' : r < 1) (hu : Common u r) (he : Orthonormal ℂ e) :
    ∃ F : ι → H →ₗ[ℂ] H, (∑ i, F i) = 1 ∧ Acts u e F 0 := by
  have hk' : 0 < k := by linarith
  have hq : 0 < 1 + k * r := by linarith [(div_lt_iff₀ hk').mp hr]
  have hq' := Complex.ofReal_ne_zero.mpr hq.ne'
  let m := ((k + 1 : ℝ) : ℂ)
  have hm : m ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hc' : (Fintype.card ι : ℂ) = m := by unfold m; exact_mod_cast hc
  let d := fun i ↦ ((1 - r : ℝ) : ℂ)⁻¹ • (u i -
    ((r / (1 + k * r) : ℝ) : ℂ) • ∑ j, u j)
  have hd (i j : ι) : ⟪d i, u j⟫_ℂ = if i = j then 1 else 0 := by
    have h : ⟪∑ l, u l, u j⟫_ℂ = ((1 + k * r : ℝ) : ℂ) := by
      rw [← inner_conj_symm, inner_total hc hu, Complex.conj_ofReal]
    simp only [d, inner_smul_left, map_inv₀, Complex.conj_ofReal, inner_sub_left, hu i j, h]
    rw [Complex.ofReal_div, div_mul_cancel₀ _ hq']
    split
    · rw [Complex.ofReal_sub, Complex.ofReal_one, inv_mul_cancel₀ (sub_ne_zero.mpr
        (by exact_mod_cast hr'.ne.symm))]
    · rw [sub_self, mul_zero]
  let P := fun i ↦ (InnerProductSpace.rankOne ℂ (u i) (d i)).toLinearMap
  have hp (i j : ι) : P i (u j) = if i = j then u j else 0 := by
    change ⟪d i, u j⟫_ℂ • u i = _
    rw [hd]
    split
    next h => rw [h, one_smul]
    next => rw [zero_smul]
  have hs (j : ι) : (∑ i, P i) (u j) = u j := by
    simp only [LinearMap.sum_apply, hp, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨fun i ↦ P i + m⁻¹ • (1 - ∑ j, P j), ?_, (bounds_iff hu he _).mpr ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, hc', smul_inv_smul₀ hm, add_sub_cancel]
  intro i j
  simp only [LinearMap.add_apply, hp, LinearMap.smul_apply, LinearMap.sub_apply,
    one_apply_eq_self, hs, sub_self, smul_zero, add_zero, norm_zero]
  norm_num

end TDCSG.Physics.Holography.SimplexDetector.Adjoint
