/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SimplexDetector
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Error of simultaneous selectors with an adjoint test

A displacement of the dual test vectors gives a sharp lower bound for arbitrary
symmetric selectors. The proof uses the common Gram matrix even at singular inputs.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace TensorProduct

namespace TDCSG.Physics.Holography.SimplexDetector.Adjoint

variable {ι H K : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {k a b r E : ℝ} {u : ι → H} {e : ι → K}

/-- Full coherent action test on the joint code. -/
def Acts (u : ι → H) (e : ι → K) (F : ι → H →ₗ[ℂ] H) (E : ℝ) : Prop :=
  ∀ i (c : ι → ℂ), ‖TensorProduct.map (F i) LinearMap.id (record u e c) -
    c i • (u i ⊗ₜ[ℂ] e i)‖ ^ 2 ≤ E * ‖record u e c‖ ^ 2

/-- Symmetric selectors resolving the identity. No positivity is required. -/
def Symmetric (u : ι → H) (e : ι → K) (E : ℝ) : Prop :=
  ∃ F : ι → H →ₗ[ℂ] H, (∀ i, (F i).IsSymmetric) ∧ (∑ i, F i) = 1 ∧ Acts u e F E

/-- Both the map and its ambient adjoint must pass the action test.
The pairing condition makes sense without finite dimensionality. -/
def Tested (u : ι → H) (e : ι → K) (E : ℝ) : Prop :=
  ∃ F G : ι → H →ₗ[ℂ] H, (∀ i x y, ⟪F i x, y⟫_ℂ = ⟪x, G i y⟫_ℂ) ∧
    (∑ i, F i) = 1 ∧ Acts u e F E ∧ Acts u e G E

/-- Signed amplitude error scaled by the number of labels. -/
def amplitude (k r : ℝ) :=
  k ^ 2 * r / (Real.sqrt (k + k * (k - 1) * r) +
    (k - 1) * Real.sqrt (k * (1 - r) / (k + 1)))

/-- Minimum squared error on coherent superpositions, including leakage. -/
def value (k r : ℝ) := amplitude k r ^ 2 / (k + 1) ^ 2

omit [DecidableEq ι] in
/-- A symmetric witness passes both tests. -/
theorem Symmetric.tested (h : Symmetric u e E) : Tested u e E := by
  obtain ⟨F, hs, hf, hc⟩ := h
  exact ⟨F, F, hs, hf, hc, hc⟩

/-- Averaging a map and its adjoint cannot increase the uniform error. -/
theorem tested_iff (hu : Common u r) (he : Orthonormal ℂ e) :
    Tested u e E ↔ Symmetric u e E := by
  refine ⟨?_, Symmetric.tested⟩
  rintro ⟨F, G, h, hf, hf', hg'⟩
  have hg : ∑ i, G i = 1 := by
    ext y
    apply ext_inner_left ℂ
    intro x
    rw [LinearMap.sum_apply, inner_sum]
    simp only [← h, ← sum_inner, ← LinearMap.sum_apply, hf, one_apply_eq_self]
  refine ⟨fun i ↦ (2 : ℂ)⁻¹ • (F i + G i), ?_, ?_, (bounds_iff hu he _).mpr ?_⟩
  · intro i x y
    have h' : ⟪G i x, y⟫_ℂ = ⟪x, F i y⟫_ℂ := by
      rw [← inner_conj_symm, ← h, inner_conj_symm]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, h, h', map_inv₀, map_ofNat]
    ring
  · rw [← Finset.smul_sum, Finset.sum_add_distrib, hf, hg]
    module
  intro i j
  let y := if i = j then u j else 0
  have ha := (bounds_iff hu he F).mp hf' i j
  have hb := (bounds_iff hu he G).mp hg' i j
  let x := F i (u j) - y
  let z := G i (u j) - y
  change ‖x‖ ^ 2 ≤ E at ha
  change ‖z‖ ^ 2 ≤ E at hb
  change ‖(2 : ℂ)⁻¹ • (F i (u j) + G i (u j)) - y‖ ^ 2 ≤ E
  rw [show (2 : ℂ)⁻¹ • (F i (u j) + G i (u j)) - y = (2 : ℂ)⁻¹ • (x + z) by
    unfold x z
    module, norm_smul, norm_inv, Complex.norm_ofNat]
  nlinarith [norm_add_le x z, norm_nonneg (x + z), sq_nonneg (‖x‖ - ‖z‖)]

variable {T : ℝ}

omit [DecidableEq ι] in
theorem weights (hk : 2 ≤ k) (hr : -1 / k ≤ r) (hr' : r ≤ 1) :
    let a := Real.sqrt ((1 + k * r) / (k + 1))
    let b := Real.sqrt (k * (1 - r) / (k + 1))
    let T := Real.sqrt (k + k * (k - 1) * r)
    a ^ 2 + b ^ 2 = 1 ∧ k * r = (k + 1) * a ^ 2 - 1 ∧
      T ^ 2 = k + k * (k - 1) * r ∧ T ^ 2 = (k * a) ^ 2 + b ^ 2 ∧ 0 < T ∧ b ≤ T := by
  have hk' : 0 < k := by linarith
  have hn : 0 ≤ 1 + k * r := by linarith [(div_le_iff₀ hk').mp hr]
  have ht : 0 < k + k * (k - 1) * r := by
    nlinarith [mul_nonneg (show 0 ≤ k - 1 by linarith) hn]
  have ha := Real.sq_sqrt (show 0 ≤ (1 + k * r) / (k + 1) by positivity)
  have hb := Real.sq_sqrt (show 0 ≤ k * (1 - r) / (k + 1) by
    have := sub_nonneg.mpr hr'
    positivity)
  have hT := Real.sq_sqrt ht.le
  dsimp only
  refine ⟨?_, ?_, hT, ?_, Real.sqrt_pos_of_pos ht, ?_⟩
  · rw [ha, hb]
    field_simp
    ring
  · rw [ha]
    field_simp
    ring
  · rw [mul_pow, ha, hb, hT]
    field_simp
    ring
  · apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by linarith)]
    linear_combination (k ^ 2) * hn

theorem inner_total (hc : (Fintype.card ι : ℝ) = k + 1) (hu : Common u r) (i : ι) :
    ⟪u i, ∑ j, u j⟫_ℂ = ((1 + k * r : ℝ) : ℂ) := by
  have h (j : ι) : ⟪u i, u j⟫_ℂ = (if i = j then (1 - r : ℂ) else 0) + r := by
    rw [hu]
    split <;> ring
  have hc' : (Fintype.card ι : ℂ) = (k : ℂ) + 1 := by exact_mod_cast hc
  simp only [inner_sum, h, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc']
  push_cast
  ring

theorem norm_rest (hc : (Fintype.card ι : ℝ) = k + 1) (hu : Common u r)
    (hT : T ^ 2 = k + k * (k - 1) * r) (ht : 0 < T) (j : ι) :
    ‖(∑ i, u i) - u j‖ = T := by
  have hs : ⟪∑ i, u i, u j⟫_ℂ = ((1 + k * r : ℝ) : ℂ) := by
    rw [← inner_conj_symm, inner_total hc hu, Complex.conj_ofReal]
  apply (sq_eq_sq₀ (norm_nonneg _) ht.le).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
    hs, inner_total hc hu, hu, ite_eq_left rfl, sum_inner]
  simp [inner_total hc hu, hc, hT]
  ring

private theorem norm_wrong (hk : 2 ≤ k) (hc : (Fintype.card ι : ℝ) = k + 1)
    (hu : Common u r) (hb : b ^ 2 = k * (1 - r) / (k + 1)) (hb' : 0 ≤ b)
    (hT : T ^ 2 = k + k * (k - 1) * r) (ht : 0 < T) {i j : ι} (hij : i ≠ j) :
    ‖u i - (((T - b) / (k * T) : ℝ) : ℂ) • ((∑ l, u l) - u j)‖ = b := by
  have hk' : 0 < k := by linarith
  apply (sq_eq_sq₀ (norm_nonneg _) hb').mp
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, inner_sub_right, inner_total hc hu, hu,
    ite_eq_right hij, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    norm_rest hc hu hT ht, norm_sq_eq_re_inner (𝕜 := ℂ), hu, ite_eq_left rfl]
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_mul, RCLike.one_re]
  change 1 - 2 * ((T - b) / (k * T) * (1 + k * r - r)) +
    ((T - b) / (k * T)) ^ 2 * T ^ 2 = b ^ 2
  rw [eq_div_iff (by linarith : k + 1 ≠ 0)] at hb
  have h : T * T = k * (1 + k * r - r) := by linarith
  have h' : k ^ 2 - T ^ 2 + b ^ 2 = k ^ 2 * b ^ 2 := by
    linear_combination -hT - (k - 1) * hb
  field_simp
  linear_combination T * h' + 2 * (T - b) * h

private theorem pairing (x z : H) : |(⟪x, z⟫_ℂ).re| ≤ ‖x‖ * ‖z‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-- The test vector in column `j` may be displaced by any `s j` because the errors
sum to zero in that column. -/
private theorem balance (hc : (Fintype.card ι : ℝ) = k + 1) (hu : Common u r)
    {F : ι → H →ₗ[ℂ] H} (hs : ∀ i, (F i).IsSymmetric) (hf : ∑ i, F i = 1) (s : ι → H) :
    ∑ j, ∑ i, ((⟪u i - s j, F i (u j)⟫_ℂ).re +
      if i = j then (⟪∑ l, u l, u j - F j (u j)⟫_ℂ).re -
        (⟪u j - s j, u j⟫_ℂ).re else 0) = (k + 1) * (k * r) := by
  have h (i : ι) :
      ∑ j, (⟪u i, F i (u j)⟫_ℂ).re = (⟪∑ l, u l, F i (u i)⟫_ℂ).re := by
    rw [← Complex.re_sum, ← inner_sum, ← map_sum, ← hs]
    exact inner_re_symm (𝕜 := ℂ) _ _
  have h' (j : ι) : ∑ i, (⟪s j, F i (u j)⟫_ℂ).re = (⟪s j, u j⟫_ℂ).re := by
    rw [← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, hf, one_apply_eq_self]
  have hr (j : ι) : (⟪∑ l, u l, u j⟫_ℂ).re = 1 + k * r := by
    rw [← inner_conj_symm, inner_total hc hu, Complex.conj_ofReal, Complex.ofReal_re]
  simp only [inner_sub_left, inner_sub_right, Complex.sub_re, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h', hr,
    show ∀ j, ⟪u j, u j⟫_ℂ = 1 from fun j ↦ by rw [hu, ite_eq_left rfl], Complex.one_re,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  rw [Finset.sum_comm]
  simp_rw [h]
  ring

/-- A bound for any symmetric resolution of the identity, including both
singular Gram matrices. -/
theorem lower (hk : 2 ≤ k) (hc : (Fintype.card ι : ℝ) = k + 1)
    (hr : -1 / k ≤ r) (hr' : r ≤ 1) (hu : Common u r) (he : Orthonormal ℂ e)
    (h : Symmetric u e E) : value k r ≤ E := by
  obtain ⟨F, hs, hf, hF⟩ := h
  have hcol := (bounds_iff hu he F).mp hF
  let T := Real.sqrt (k + k * (k - 1) * r)
  let b := Real.sqrt (k * (1 - r) / (k + 1))
  let S := ∑ i, u i
  let s := fun j ↦ (((T - b) / (k * T) : ℝ) : ℂ) • (S - u j)
  have hk' : 0 < k := by linarith
  have hm : 0 < k + 1 := by linarith
  have hb : b ^ 2 = k * (1 - r) / (k + 1) := Real.sq_sqrt (by
    have := sub_nonneg.mpr hr'
    positivity)
  have hb' : 0 ≤ b := Real.sqrt_nonneg _
  obtain ⟨_, _, hT, _, ht, htb⟩ := weights hk hr hr'
  change 0 < T at ht
  change T ^ 2 = k + k * (k - 1) * r at hT
  change b ≤ T at htb
  have hd (j : ι) : ‖S - (u j - s j)‖ = ((k + 1) * T - b) / k := by
    rw [show S - (u j - s j) =
      ((1 + (T - b) / (k * T) : ℝ) : ℂ) • (S - u j) by
        unfold s
        rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
        abel, norm_smul, norm_rest hc hu hT ht, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by have := sub_nonneg.mpr htb; positivity)]
    field_simp
    ring
  let d := ((k + 1) * T - b) / k
  let f := fun j i ↦ (⟪u i - s j, F i (u j)⟫_ℂ).re +
      if i = j then (⟪S, u j - F j (u j)⟫_ℂ).re - (⟪u j - s j, u j⟫_ℂ).re else 0
  have htest (j i : ι) : |f j i| ≤ ((if i = j then d - b else 0) + b) * Real.sqrt E := by
    unfold f
    have hx := Real.le_sqrt_of_sq_le (hcol i j)
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left rfl, ite_eq_left rfl, sub_add_cancel]
      rw [ite_eq_left rfl, norm_sub_rev] at hx
      rw [show (⟪u j - s j, F j (u j)⟫_ℂ).re + ((⟪S, u j - F j (u j)⟫_ℂ).re -
        (⟪u j - s j, u j⟫_ℂ).re) = (⟪S - (u j - s j), u j - F j (u j)⟫_ℂ).re by
          simp only [inner_sub_left, inner_sub_right, Complex.sub_re]
          ring]
      exact (pairing _ _).trans (mul_le_mul (hd j).le hx (norm_nonneg _)
        ((norm_nonneg _).trans (hd j).le))
    · rw [ite_eq_right hij, ite_eq_right hij, add_zero, zero_add]
      rw [ite_eq_right hij, sub_zero] at hx
      exact (pairing _ _).trans (mul_le_mul (norm_wrong hk hc hu hb hb' hT ht hij).le hx
        (norm_nonneg _) hb')
  have hsum : |∑ j, ∑ i, f j i| ≤ (k + 1) * ((d + k * b) * Real.sqrt E) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hi (j : ι) : |∑ i, f j i| ≤ (d + k * b) * Real.sqrt E := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ htest j i).trans_eq
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hc]
      ring
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc] using
      Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hi j
  have hbal : ∑ j, ∑ i, f j i = (k + 1) * (k * r) := balance hc hu hs hf s
  rw [hbal, abs_mul, abs_of_pos hm, mul_le_mul_iff_right₀ hm] at hsum
  have hn : 0 < T + (k - 1) * b := by
    have : 0 < k - 1 := by linarith
    positivity
  have hbound : |amplitude k r| ≤ (k + 1) * Real.sqrt E := by
    change |k ^ 2 * r / (T + (k - 1) * b)| ≤ _
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, sq, mul_assoc, abs_mul, abs_of_pos hk']
    apply (mul_le_mul_of_nonneg_left hsum hk'.le).trans_eq
    unfold d
    field_simp
    ring
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by exact_mod_cast hc.symm ▸ hm)
  obtain ⟨i⟩ := hne
  have hE := (sq_nonneg _).trans (hcol i i)
  have hz := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hE, mul_comm] at hz
  exact (div_le_iff₀ (sq_pos_of_pos hm)).mpr hz

end TDCSG.Physics.Holography.SimplexDetector.Adjoint
