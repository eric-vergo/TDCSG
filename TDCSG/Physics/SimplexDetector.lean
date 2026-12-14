/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SimplexDetectorEffect
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Sharp simultaneous approximation of sector selectors

For common real overlap strictly between the two singular endpoints, `optimal`
identifies the least squared operator error on the coherent product code.
The measurement acts only on the first factor. No projection back to the code
is made. The right labels need only be orthonormal.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace TensorProduct

namespace TDCSG.Physics.Holography.SimplexDetector

variable {ι H K : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {k a b r E : ℝ} {v : H} {w u : ι → H} {e : ι → K}

/-- Unit inputs with the same real inner product at every pair of distinct labels. -/
def Common (u : ι → H) (r : ℝ) : Prop :=
  ∀ i j, ⟪u i, u j⟫_ℂ = if i = j then 1 else (r : ℂ)

/-- The coherent product code, with one complex amplitude per label. -/
def record (u : ι → H) (e : ι → K) (c : ι → ℂ) :=
  ∑ j, c j • (u j ⊗ₜ[ℂ] e j)

/-- Uniform squared error of a positive measurement on arbitrary superpositions.
The target for outcome `i` retains just the `i`th term of the record. -/
def Realizable (u : ι → H) (e : ι → K) (E : ℝ) : Prop :=
  ∃ F : ι → H →ₗ[ℂ] H, (∀ i, (F i).IsPositive) ∧ (∑ i, F i) = 1 ∧
    ∀ i (c : ι → ℂ), ‖TensorProduct.map (F i) LinearMap.id (record u e c) -
      c i • (u i ⊗ₜ[ℂ] e i)‖ ^ 2 ≤ E * ‖record u e c‖ ^ 2

/-- The least squared error as a function of the simplex dimension and overlap. -/
def optimum (k r : ℝ) : ℝ :=
  let a := Real.sqrt ((1 + k * r) / (k + 1))
  let b := Real.sqrt (k * (1 - r) / (k + 1))
  let p := a / b
  (if r ≤ 0 then (k * r) ^ 2 else
    if r = 1 then k ^ 2 else curved k b p (root k p)) / (k + 1) ^ 2

omit [DecidableEq ι] in
/-- Pythagorean identity for arbitrary, possibly unnormalized, left vectors. -/
theorem record_sq (he : Orthonormal ℂ e) (u : ι → H) (c : ι → ℂ) :
    ‖record u e c‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 * ‖u j‖ ^ 2 := by
  let f := fun j ↦ c j • (u j ⊗ₜ[ℂ] e j)
  change ‖∑ j, f j‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [← norm_sq_eq_re_inner]
    simp [f, norm_smul, TensorProduct.norm_tmul, he.1, mul_pow]
  · intro i _ hij
    unfold f
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      TensorProduct.inner_tmul ℂ, he.inner_eq_zero hij.symm, mul_zero]
  · simp

/-- The column criterion also applies to operators without positivity. -/
theorem bounds_iff (hu : Common u r) (he : Orthonormal ℂ e) (F : ι → H →ₗ[ℂ] H) :
    (∀ i (c : ι → ℂ), ‖TensorProduct.map (F i) LinearMap.id (record u e c) -
      c i • (u i ⊗ₜ[ℂ] e i)‖ ^ 2 ≤ E * ‖record u e c‖ ^ 2) ↔
    ∀ i j, ‖F i (u j) - (if i = j then u j else 0)‖ ^ 2 ≤ E := by
  have hs (c : ι → ℂ) : ‖record u e c‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
    rw [record_sq he]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (u j), hu, ite_eq_left rfl, RCLike.one_re, mul_one]
  have hr (T : H →ₗ[ℂ] H) (i : ι) (c : ι → ℂ) :
      ‖TensorProduct.map T LinearMap.id (record u e c) - c i • (u i ⊗ₜ[ℂ] e i)‖ ^ 2 =
        ∑ j, ‖c j‖ ^ 2 * ‖T (u j) - (if i = j then u j else 0)‖ ^ 2 := by
    rw [← record_sq he (fun j ↦ T (u j) - (if i = j then u j else 0))]
    have hm (j : ι) : c j • ((if i = j then u j else 0) ⊗ₜ[ℂ] e j) =
        if i = j then c j • (u j ⊗ₜ[ℂ] e j) else 0 := by split <;> simp
    simp only [record, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.sub_tmul, smul_sub, Finset.sum_sub_distrib, hm, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  constructor
  · intro h i j
    have ht := h i (fun l ↦ if j = l then 1 else 0)
    rw [hr, hs] at ht
    simpa [apply_ite norm, ite_pow, ite_mul] using ht
  · intro h i c
    rw [hr, hs, mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h i j) (sq_nonneg _)

/-- Orthogonal right labels reduce the full error, including leakage, to individual
columns. No independence of the left labels is required. -/
theorem realizable_iff (hu : Common u r) (he : Orthonormal ℂ e) :
    Realizable u e E ↔ Feasible u E := by
  simp only [Realizable, Feasible, bounds_iff hu he]

theorem Frame.common (h : Frame k v w) (hu : a ^ 2 + b ^ 2 = 1)
    (hr : k * r = (k + 1) * a ^ 2 - 1) : Common (state a b v w) r := by
  intro i j
  simp only [state, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    h.unit, h.perp, h.perp', h.gram, Complex.conj_ofReal]
  split
  · have h₁ : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hu
    linear_combination h₁
  · have h₁ : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hu
    have h₂ : (k : ℂ) * r = (k + 1 : ℂ) * a ^ 2 - 1 := by exact_mod_cast hr
    have hk := Complex.ofReal_ne_zero.mpr h.pos.ne'
    field_simp
    linear_combination -h₁ - h₂

/-- Every nonsingular common-overlap family has the required simplex form in
its own ambient space. -/
theorem Common.frame (hu : Common u r) (hk : 2 ≤ k) (hc : (Fintype.card ι : ℝ) = k + 1)
    (ha : 0 < a) (hb : 0 < b) (hn : a ^ 2 + b ^ 2 = 1)
    (hr : k * r = (k + 1) * a ^ 2 - 1) :
    ∃ v w, Frame k v w ∧ u = state a b v w := by
  let m := (k : ℂ) + 1
  let v := (m * a)⁻¹ • ∑ i, u i
  let w := fun i ↦ (b : ℂ)⁻¹ • (u i - (a : ℂ) • v)
  have hm : m ≠ 0 := by
    unfold m
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
  have hn' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  have hr' : (k : ℂ) * r = ((k : ℂ) + 1) * a ^ 2 - 1 := by exact_mod_cast hr
  have hc' : (Fintype.card ι : ℂ) = m := by unfold m; exact_mod_cast hc
  have hs (i : ι) : ⟪u i, v⟫_ℂ = a := by
    have hi (j : ι) : ⟪u i, u j⟫_ℂ = (if i = j then (1 - r : ℂ) else 0) + r := by
      rw [hu]
      split <;> ring
    simp only [v, inner_smul_right, inner_sum, hi, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      hc', smul_eq_mul]
    field_simp
    unfold m
    linear_combination hr'
  have hs' (i : ι) : ⟪v, u i⟫_ℂ = a := by rw [← inner_conj_symm, hs, Complex.conj_ofReal]
  have hv : ⟪v, v⟫_ℂ = 1 := by
    calc
      _ = ⟪v, (m * a)⁻¹ • ∑ i, u i⟫_ℂ := rfl
      _ = 1 := by
        simp only [inner_smul_right, inner_sum, hs', Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℂ, hc', smul_eq_mul]
        field_simp
  refine ⟨v, w, ⟨hk, hc, hv, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    simp only [w, inner_smul_right, inner_sub_right, hs', hv, mul_one, sub_self, mul_zero]
  · intro i j
    simp only [w, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      map_inv₀, Complex.conj_ofReal, hs, hs', hv, hu i j]
    split
    · field_simp
      linear_combination -hn'
    · field_simp
      linear_combination hn' + hr'
  · simp only [w, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, hc', v]
    rw [smul_comm (m * ↑a)⁻¹ m, smul_comm (a : ℂ) m, smul_smul m,
      smul_inv_smul₀ (mul_ne_zero hm ha'), sub_self, smul_zero]
  · funext i
    unfold state w
    rw [smul_inv_smul₀ hb', add_sub_cancel]

private theorem weights (hk : 2 ≤ k) (hr : -1 / k ≤ r) (hr' : r ≤ 1) :
    let a := Real.sqrt ((1 + k * r) / (k + 1))
    let b := Real.sqrt (k * (1 - r) / (k + 1))
    a ^ 2 + b ^ 2 = 1 ∧ k * r = (k + 1) * a ^ 2 - 1 := by
  have hk' : 0 < k := by linarith
  have hm : 0 < k + 1 := by linarith
  have hn : 0 ≤ 1 + k * r := by linarith [(div_le_iff₀ hk').mp hr]
  have ht := mul_nonneg hk'.le (sub_nonneg.mpr hr')
  dsimp
  rw [Real.sq_sqrt (div_nonneg hn hm.le), Real.sq_sqrt (div_nonneg ht hm.le)]
  constructor <;> field_simp <;> ring

private theorem certificate_one (hk : 2 ≤ k) : Certificate k 1 0 0 0 (k ^ 2) := by
  have hk' : k ≠ 0 := by linarith
  constructor
  · norm_num
  · linarith
  · simp [axis, planar]
  · intro s q _ _
    simp [axis, planar, pow_two]
  · simp [wrong, axis, hk']
    linarith [le_abs_self k]

/-- The explicit simplex family includes both singular endpoints. -/
theorem Frame.optimal_record (h : Frame k v w) (hr : -1 / k ≤ r) (hr' : r ≤ 1)
    (he : Orthonormal ℂ e) :
    IsLeast {E | Realizable (state (Real.sqrt ((1 + k * r) / (k + 1)))
      (Real.sqrt (k * (1 - r) / (k + 1))) v w) e E} (optimum k r) := by
  let a := Real.sqrt ((1 + k * r) / (k + 1))
  let b := Real.sqrt (k * (1 - r) / (k + 1))
  obtain ⟨hn, hw⟩ := weights h.large hr hr'
  have hs := h.common hn hw
  simp_rw [realizable_iff hs he]
  dsimp only [optimum]
  by_cases hr₀ : r ≤ 0
  · simp only [hr₀, ite_true]
    exact h.optimal (certificate_nonpos h.large hn hw hr₀)
  rw [ite_eq_right hr₀]
  by_cases hr₁ : r = 1
  · have hm : k + 1 ≠ 0 := by linarith [h.large]
    subst r
    simp only [ite_true, mul_one, add_comm 1 k, div_self hm, Real.sqrt_one, sub_self,
      mul_zero, zero_div, Real.sqrt_zero]
    exact h.optimal (certificate_one h.large)
  rw [ite_eq_right hr₁]
  have hk := h.pos
  have ha : 0 < a := Real.sqrt_pos_of_pos (by have := lt_of_not_ge hr₀; positivity)
  have hb : 0 < b :=
    Real.sqrt_pos_of_pos (by have := sub_pos.mpr (lt_of_le_of_ne hr' hr₁); positivity)
  have hp : 1 ≤ k * (a / b) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hb)]
    change a ^ 2 + b ^ 2 = 1 at hn
    change k * r = (k + 1) * a ^ 2 - 1 at hw
    linarith [mul_pos hk (lt_of_not_ge hr₀)]
  obtain ⟨_, hroot, hcap⟩ := root_spec h.large (div_pos ha hb).le hp
  have c := certificate_curved (b := b) h.large hcap hroot
  rw [div_mul_cancel₀ a hb.ne'] at c
  exact h.optimal c

/-- For any finite common-overlap family in the nonsingular range, the optimum
is attained and no positive measurement improves it. -/
theorem optimal (hk : 2 ≤ k) (hc : (Fintype.card ι : ℝ) = k + 1) (hr : -1 / k < r)
    (hr' : r < 1) (hu : Common u r) (he : Orthonormal ℂ e) :
    IsLeast {E | Realizable u e E} (optimum k r) := by
  have hk' : 0 < k := by linarith
  have hm : 0 < k + 1 := by linarith
  have ha : 0 < 1 + k * r := by linarith [(div_lt_iff₀ hk').mp hr]
  have hb := mul_pos hk' (sub_pos.mpr hr')
  obtain ⟨hn, hw⟩ := weights hk hr.le hr'.le
  obtain ⟨v, w, h, rfl⟩ := hu.frame hk hc (Real.sqrt_pos_of_pos (div_pos ha hm))
    (Real.sqrt_pos_of_pos (div_pos hb hm)) hn hw
  exact h.optimal_record hr.le hr'.le he

end TDCSG.Physics.Holography.SimplexDetector
