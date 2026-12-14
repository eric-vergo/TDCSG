/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PhaseCodeChannel

/-!
# Exact quantum capacity at prescribed Schmidt weights

A single decoder works after loss of the control precisely when the
projected logical columns have scalar Gram matrix in every sector.
The active sectors must each accommodate the entire logical system.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Physics.PhaseSector

namespace TDCSG.Physics.PhaseCode

variable {q K : ℕ} [NeZero q] {J : Fin K → Register q} {p : Label q → ℝ}

/-- A probability distribution on the character labels. -/
structure Law (p : Label q → ℝ) : Prop where
  nonneg : ∀ ψ, 0 ≤ p ψ
  total : ∑ ψ, p ψ = 1

/-- Scalar compression of every character projection. -/
def Gram (J : Fin K → Register q) (p : Label q → ℝ) : Prop :=
  ∀ ψ i j, ⟪part ψ (J i), part ψ (J j)⟫_ℂ = if i = j then (p ψ : ℂ) else 0

/-- Every nonzero encoded vector has the prescribed relative sector energies. -/
def Weights (J : Fin K → Register q) (p : Label q → ℝ) : Prop :=
  ∀ a ∈ Submodule.span ℂ (Set.range J), a ≠ 0 → ∀ ψ,
    mass (project a.ofLp ψ) / mass a.ofLp = p ψ

/-- Capacity counts orthonormal columns of a correctable code. -/
def Achievable (p : Label q → ℝ) (K : ℕ) : Prop :=
  ∃ J : Fin K → Register q, Orthonormal ℂ J ∧ Correctable J ∧ Weights J p

private theorem energy (a : Register q) : ⟪a, a⟫_ℂ = (mass a.ofLp : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, mass, ← EuclideanSpace.norm_sq_eq a, Complex.ofReal_pow]
  rfl

theorem Gram.orthonormal (hg : Gram J p) (hp : Law p) : Orthonormal ℂ J := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_eq_sum]
  unfold Gram at hg
  simp only [hg]
  by_cases h : i = j <;> simp [h, ← Complex.ofReal_sum, hp.total]

theorem Correctable.gram [NeZero K] (h : Correctable J) (hJ : Orthonormal ℂ J) :
    ∃ p : Label q → ℝ, Law p ∧ Gram J p := by
  obtain ⟨B, _, D, hd⟩ := h
  let p : Label q → ℝ := fun ψ ↦ mass (part ψ (J 0)).ofLp
  refine ⟨p, ⟨fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩, ?_⟩
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simp only [p, ← energy, ← inner_eq_sum]
    exact (orthonormal_iff_ite.mp hJ 0 0).trans (ite_eq_left rfl)
  · intro ψ i j
    rw [hd.part_gram, energy]

theorem Gram.weights (hg : Gram J p) (hp : Law p) : Weights J p := by
  intro a ha hn ψ
  have he : ⟪part ψ a, part ψ a⟫_ℂ = (p ψ : ℂ) * ⟪a, a⟫_ℂ := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ha
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, orthonormal_iff_ite.mp (hg.orthonormal hp), hg ψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split <;> ring
  have hne : a.ofLp ≠ 0 := fun h ↦ hn (WithLp.ofLp_injective 2 h)
  apply (div_eq_iff (mass_pos hne).ne').mpr
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul]
  rw [energy, energy] at he
  exact he

open Matrix in
/-- The weights are the eigenvalues of the actual normalized control state. -/
theorem Weights.spectrum (h : Weights J p) {a : Register q}
    (ha : a ∈ Submodule.span ℂ (Set.range J)) (hn : a ≠ 0) (ψ : Label q) :
    (reduced a.ofLp) *ᵥ wave ψ = (p ψ : ℂ) • wave ψ := by
  rw [reduced_wave, ← h a ha hn ψ, Complex.ofReal_div]

open scoped Classical in
theorem Weights.rank (h : Weights J p) {a : Register q}
    (ha : a ∈ Submodule.span ℂ (Set.range J)) (hn : a ≠ 0) :
    (phase a.ofLp).rank = Fintype.card {ψ // 0 < p ψ} := by
  have hne : a.ofLp ≠ 0 := fun he ↦ hn (WithLp.ofLp_injective 2 he)
  have he : (fun ψ ↦ project a.ofLp ψ ≠ 0) = (fun ψ ↦ 0 < p ψ) := by
    funext ψ
    rw [← h a ha hn ψ]
    apply propext
    constructor
    · exact fun h' ↦ div_pos (mass_pos h') (mass_pos hne)
    · intro h' he
      simp [he, mass] at h'
  rw [phase_rank]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun ψ ↦ Iff.of_eq (congrFun he ψ))

private theorem Gram.normalized (hg : Gram J p) (hp : Law p) :
    ∃ A : (ψ : Label q) → Fin K → sector ψ,
      (∀ ψ, 0 < p ψ → Orthonormal ℂ (A ψ)) ∧
      ∀ ψ i, part ψ (J i) = (Real.sqrt (p ψ) : ℂ) • (A ψ i).val := by
  let A (ψ : Label q) (i : Fin K) : sector ψ :=
    ⟨(Real.sqrt (p ψ) : ℂ)⁻¹ • part ψ (J i), (sector ψ).smul_mem _ (part_mem ψ _)⟩
  refine ⟨A, ?_, ?_⟩
  · intro ψ hψ
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪(A ψ i).val, (A ψ j).val⟫_ℂ = _
    have he : (Real.sqrt (p ψ) : ℂ) ^ 2 = p ψ := by
      exact_mod_cast Real.sq_sqrt hψ.le
    have hn : (Real.sqrt (p ψ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hψ).ne'
    simp only [A, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, hg ψ]
    split
    · field_simp
      exact he.symm
    · simp
  · intro ψ i
    by_cases hψ : 0 < p ψ
    · exact (smul_inv_smul₀ (by exact_mod_cast (Real.sqrt_pos.mpr hψ).ne' :
        (Real.sqrt (p ψ) : ℂ) ≠ 0) _).symm
    have he : p ψ = 0 := le_antisymm (not_lt.mp hψ) (hp.nonneg ψ)
    have hz : part ψ (J i) = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (by
      rw [hg ψ]; simp [he])
    simp [he, hz]

theorem Gram.bound (hg : Gram J p) (hp : Law p) (ψ : Label q) (hψ : 0 < p ψ) :
    K ≤ width ψ := by
  obtain ⟨A, hA, -⟩ := hg.normalized hp
  simpa [finrank_sector] using (hA ψ hψ).linearIndependent.fintype_card_le_finrank

theorem Gram.correctable [NeZero K] (hg : Gram J p) (hp : Law p) : Correctable J := by
  classical
  obtain ⟨A, hA, he⟩ := hg.normalized hp
  let S := {ψ // 0 < p ψ}
  let F : S × Fin K → Register q := fun z ↦ (A z.1.val z.2).val
  have hf : Orthonormal ℂ F := by
    rw [orthonormal_iff_ite]
    rintro ⟨ψ, i⟩ ⟨φ, j⟩
    by_cases h : ψ = φ
    · subst φ
      simpa using orthonormal_iff_ite.mp (hA ψ.val ψ.property) i j
    have hne : ψ.val ≠ φ.val := fun e ↦ h (Subtype.ext e)
    rw [sector_orthogonal (A ψ.val i).property (A φ.val j).property hne]
    simp [h]
  obtain ⟨B, _, D, c, hc⟩ := exists_decoder F hf
  let d (ψ : Label q) (e : B) := if h : 0 < p ψ then c ⟨ψ, h⟩ e else 0
  refine ⟨B, inferInstance, D, recovers_of_scalar (hg.orthonormal hp)
    (fun u e ↦ ∑ ψ : Label q, ψ u * ((Real.sqrt (p ψ) : ℂ) * d ψ e)) ?_⟩
  intro u e i k
  rw [rotate_eq_sum, inner_sum]
  conv_rhs => rhs; rw [← Finset.sum_const_zero (s := Finset.univ (α := Label q)) (M := ℂ)]
  rw [← Finset.sum_ite_irrel]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [inner_smul_right, he, inner_smul_right]
  by_cases h : 0 < p ψ
  · rw [show ⟪D.row e k, (A ψ i).val⟫_ℂ = _ from hc ⟨ψ, h⟩ e i k]
    simp [d, h, mul_ite]
  · simp [show p ψ = 0 from le_antisymm (not_lt.mp h) (hp.nonneg ψ)]

/-- Recovery after tracing out the control is equivalent to scalar compression. -/
theorem correctable_iff [NeZero K] (hJ : Orthonormal ℂ J) :
    Correctable J ↔ ∃ p, Law p ∧ Gram J p :=
  ⟨fun h ↦ h.gram hJ, fun ⟨_, hp, hg⟩ ↦ hg.correctable hp⟩

/-- Assemble an encoder by independently embedding the logical system into
each required sector and adding with square-root amplitudes. -/
theorem exists_gram (hp : Law p) (h : ∀ ψ, 0 < p ψ → K ≤ width ψ) :
    ∃ J : Fin K → Register q, Gram J p := by
  classical
  have hev (ψ : Label q) : ∃ A : Fin K → sector ψ, 0 < p ψ → Orthonormal ℂ A := by
    by_cases hψ : 0 < p ψ
    · have hk : K ≤ Module.finrank ℂ (sector ψ) := by rw [finrank_sector]; exact h ψ hψ
      let b := stdOrthonormalBasis ℂ (sector ψ)
      exact ⟨fun i ↦ b (Fin.castLE hk i), fun _ ↦ b.orthonormal.comp _ (Fin.castLE_injective hk)⟩
    · exact ⟨0, fun he ↦ (hψ he).elim⟩
  choose A hA using hev
  let J : Fin K → Register q := fun i ↦ ∑ ψ : Label q, (Real.sqrt (p ψ) : ℂ) • (A ψ i).val
  have hj (ψ : Label q) (i : Fin K) :
      part ψ (J i) = (Real.sqrt (p ψ) : ℂ) • (A ψ i).val := by
    simp [J, map_sum, part_of_mem (A _ _).property, smul_ite]
  refine ⟨J, ?_⟩
  intro ψ i j
  rw [hj, hj, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← sq,
    ← Complex.ofReal_pow, Real.sq_sqrt (hp.nonneg ψ)]
  by_cases hψ : 0 < p ψ
  · rw [show ⟪(A ψ i).val, (A ψ j).val⟫_ℂ = _ from orthonormal_iff_ite.mp (hA ψ hψ) i j]
    simp [mul_ite]
  · simp [show p ψ = 0 from le_antisymm (not_lt.mp hψ) (hp.nonneg ψ)]

/-- For positive logical dimension, the maximum is the least divisor count
among characters with positive prescribed Schmidt weight. -/
theorem achievable_iff [NeZero K] (hp : Law p) :
    Achievable p K ↔ ∀ ψ, 0 < p ψ → K ≤ width ψ := by
  constructor
  · rintro ⟨J, hJ, hc, hw⟩
    obtain ⟨r, hr, hg⟩ := hc.gram hJ
    have hm : J 0 ∈ Submodule.span ℂ (Set.range J) :=
      Submodule.subset_span (Set.mem_range_self _)
    have he : p = r := funext fun ψ ↦
      (hw _ hm (hJ.ne_zero 0) ψ).symm.trans (hg.weights hr _ hm (hJ.ne_zero 0) ψ)
    rw [he]
    exact hg.bound hr
  · intro h
    obtain ⟨J, hg⟩ := exists_gram hp h
    exact ⟨J, hg.orthonormal hp, hg.correctable hp, hg.weights hp⟩

end TDCSG.Physics.PhaseCode
