/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PhaseSectorBlock
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Orthogonal primitive blocks and exact register rank

Fourier averaging extracts each unit character component. The column space
of the controlled register has a basis consisting of exactly the characters
whose components survive. No normalization of the input is needed.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace TDCSG.Physics.PhaseSector

variable {q : ℕ} [NeZero q] {a b : ZMod q → ℂ} {ψ φ : DirichletCharacter ℂ q}

/-- Average with the inverse acting on the coefficient index. -/
def project (a : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) (x : ZMod q) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ u : (ZMod q)ˣ, ψ u * a (↑u⁻¹ * x)

/-- Each average is a unit eigenvector, possibly zero. -/
theorem eigen_project (a : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) :
    Eigen (project a ψ) ψ := by
  intro v x
  unfold project
  rw [mul_left_comm (ψ v), Finset.mul_sum (a := ψ v)]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u ↦ ?_
  simp [mul_assoc]

/-- Fourier inversion at every residue, including nonunits. -/
theorem sum_project (a : ZMod q → ℂ) (x : ZMod q) :
    ∑ ψ : DirichletCharacter ℂ q, project a ψ x = a x := by
  have hq : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  unfold project
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, DirichletCharacter.sum_characters_eq, Units.val_eq_one]
  simp [ite_mul, hq]

/-- Distinct unit sectors are orthogonal in the unweighted residue norm. -/
theorem Eigen.orthogonal (ha : Eigen a ψ) (hb : Eigen b φ) (h : ψ ≠ φ) :
    ∑ x, conj (a x) * b x = 0 := by
  by_contra hn
  apply h
  apply MulChar.ext
  intro u
  apply mul_right_cancel₀ hn
  rw [Finset.mul_sum, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv u.mulLeft _ _ fun x ↦ ?_
  have hu : ψ u ≠ 0 := by simpa using (ψ.toUnitHom u).ne_zero
  change φ u * (conj (a x) * b x) = ψ u * (conj (a (u * x)) * b (u * x))
  rw [ha, hb, map_mul, ← Complex.inv_eq_conj (ψ.unit_norm_eq_one u)]
  field_simp

/-- Each component has its own uniquely supported polynomial. -/
theorem project_represents (a : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) :
    ∃! p, Represents (project a ψ) ψ.primitiveCharacter (q / ψ.conductor).divisors p :=
  eigen_iff_represents.mp (eigen_project a ψ)

/-- Entrywise factorization into unit waves and their coefficient rows. -/
theorem phase_expansion (a : ZMod q → ℂ) (u : (ZMod q)ˣ) (x : ZMod q) :
    phase a u x = ∑ ψ : DirichletCharacter ℂ q, ψ u * project a ψ x := by
  simp_rw [← fun ψ ↦ eigen_project a ψ u x]
  exact (sum_project a (u * x)).symm

/-- A character restricted to units, as a control vector. -/
def wave (ψ : DirichletCharacter ℂ q) : (ZMod q)ˣ → ℂ := fun u ↦ ψ u

theorem wave_independent (q : ℕ) [NeZero q] :
    LinearIndependent ℂ (wave (q := q)) := by
  let g : DirichletCharacter ℂ q → (ZMod q)ˣ →* ℂ :=
    fun ψ ↦ (Units.coeHom ℂ).comp ψ.toUnitHom
  have hg : Function.Injective g := fun _ _ e ↦ MulChar.ext fun u ↦ DFunLike.congr_fun e u
  convert (linearIndependent_monoidHom (ZMod q)ˣ ℂ).comp g hg using 1
  funext ψ u
  exact (MulChar.coe_toUnitHom ψ u).symm

/-- The register waves form a complete basis. -/
theorem span_wave (q : ℕ) [NeZero q] :
    Submodule.span ℂ (Set.range (wave (q := q))) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (wave_independent q), Module.finrank_pi, ZMod.card_units_eq_totient,
    ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

open Submodule in
private theorem wave_mem_span (h : project a ψ ≠ 0) :
    wave ψ ∈ span ℂ (Set.range (phase a).col) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  change project a ψ x ≠ 0 at hx
  rw [← smul_mem_iff _ hx]
  have he : project a ψ x • wave ψ = (q.totient : ℂ)⁻¹ •
      ∑ v : (ZMod q)ˣ, ψ v • (phase a).col (↑v⁻¹ * x) := by
    funext u
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, wave]
    rw [mul_comm, ← eigen_project a ψ u x]
    simp [project, Matrix.col, phase, mul_left_comm]
  rw [he]
  exact smul_mem _ _ (sum_mem fun v _ ↦ smul_mem _ _ (subset_span (Set.mem_range_self _)))

open scoped Classical in
open Submodule in
/-- The phase rank counts distinct contributing primitive blocks. This includes
the zero readout and all composite periods. -/
theorem phase_rank (a : ZMod q → ℂ) :
    (phase a).rank = Fintype.card {ψ : DirichletCharacter ℂ q // project a ψ ≠ 0} := by
  let I := {ψ : DirichletCharacter ℂ q // project a ψ ≠ 0}
  let f : I → (ZMod q)ˣ → ℂ := fun i ↦ wave i.1
  have h : span ℂ (Set.range (phase a).col) = span ℂ (Set.range f) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨x, rfl⟩
      have he : (phase a).col x = ∑ ψ : DirichletCharacter ℂ q, project a ψ x • wave ψ := by
        funext u
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wave]
        exact (phase_expansion a u x).trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm ..)
      rw [he]
      apply sum_mem
      intro ψ _
      by_cases hp : project a ψ = 0
      · simp [hp]
      exact smul_mem _ _ (subset_span ⟨⟨ψ, hp⟩, rfl⟩)
    · apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact wave_mem_span i.2
  have hi : LinearIndependent ℂ f := (wave_independent q).comp Subtype.val Subtype.val_injective
  rw [Matrix.rank_eq_finrank_span_cols, h, finrank_span_eq_card hi]

open Matrix

private theorem adjoint_wave (a : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) (x : ZMod q) :
    ((phase a)ᴴ *ᵥ wave ψ) x = (q.totient : ℂ) * conj (project a ψ x) := by
  have hq : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  simp only [mulVec, dotProduct, conjTranspose_apply, Complex.star_def, phase, of_apply, wave,
    project, map_mul, map_inv₀, map_natCast, map_sum, mul_inv_cancel_left₀ hq]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun u ↦ ?_
  have hu : conj (ψ ↑u⁻¹) = ψ u := by
    rw [← Complex.inv_eq_conj (ψ.unit_norm_eq_one u⁻¹)]
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, Units.inv_mul, map_one])
  simp only [Equiv.inv_apply, inv_inv, hu, mul_comm]

private theorem phase_pair (a : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    ∑ x, phase a u x * conj (project a ψ x) = ψ u * ↑(∑ n, ‖project a ψ n‖ ^ 2) := by
  simp_rw [phase_expansion, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single ψ]
  · rw [Complex.ofReal_sum, Finset.mul_sum]
    simp_rw [Complex.sq_norm, ← Complex.mul_conj, mul_assoc]
  · intro φ _ h
    have he := (eigen_project a ψ).orthogonal (eigen_project a φ) h.symm
    simp_rw [mul_assoc, mul_comm (project a φ _) (conj _), ← Finset.mul_sum, he, mul_zero]
  · simp

/-- Gram eigenvalues on the unit register. Normalizing the state divides these
by the number of units times the squared norm of the original coefficients. -/
theorem phase_gram (a : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) :
    (phase a * (phase a)ᴴ) *ᵥ (fun u ↦ ψ u) =
      ((q.totient : ℂ) * ↑(∑ n, ‖project a ψ n‖ ^ 2)) • (fun u ↦ ψ u : (ZMod q)ˣ → ℂ) := by
  funext u
  rw [← mulVec_mulVec]
  change (∑ x, phase a u x * ((phase a)ᴴ *ᵥ wave ψ) x) = _ * ψ u
  simp_rw [adjoint_wave, mul_left_comm (phase a u _) (q.totient : ℂ), ← Finset.mul_sum,
    phase_pair]
  ring

/-- A single marker at the unit residue excites every character. -/
theorem phase_rank_delta (q : ℕ) [NeZero q] :
    (phase (fun n : ZMod q ↦ if n = 1 then 1 else 0)).rank = q.totient := by
  classical
  let δ : ZMod q → ℂ := fun n ↦ if n = 1 then 1 else 0
  have h (ψ : DirichletCharacter ℂ q) : project δ ψ ≠ 0 := by
    have hq : (q.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    intro he
    have he' := congrFun he 1
    simp [project, δ, Units.val_eq_one, hq] at he'
  change (phase δ).rank = _
  rw [phase_rank, ← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeUnivEquiv h),
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

/-- Squared Euclidean norm of a residue vector. -/
def mass (a : ZMod q → ℂ) : ℝ := ∑ x, ‖a x‖ ^ 2

theorem mass_pos (ha : a ≠ 0) : 0 < mass a := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp ha
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x, Finset.mem_univ _, sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr hx)⟩

/-- Reduced matrix of the normalized pure state on units and residues.
The input must be nonzero for trace one. -/
def reduced (a : ZMod q → ℂ) : Matrix (ZMod q)ˣ (ZMod q)ˣ ℂ :=
  ((q.totient : ℂ) * mass a)⁻¹ • (phase a * (phase a)ᴴ)

theorem trace_reduced (ha : a ≠ 0) : (reduced a).trace = 1 := by
  have hq : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have h (u : (ZMod q)ˣ) : (phase a * (phase a)ᴴ) u u = (mass a : ℂ) := by
    rw [Matrix.mul_apply, mass, Complex.ofReal_sum]
    refine Fintype.sum_equiv u.mulLeft _ _ fun x ↦ ?_
    simp [phase, Complex.sq_norm, Complex.mul_conj]
  rw [reduced, Matrix.trace_smul, smul_eq_mul]
  simp only [Matrix.trace, Matrix.diag_apply, h, Finset.sum_const, Finset.card_univ,
    ZMod.card_units_eq_totient, nsmul_eq_mul]
  exact inv_mul_cancel₀ (mul_ne_zero hq (Complex.ofReal_ne_zero.mpr (mass_pos ha).ne'))

/-- The squared Schmidt weights are relative energies of the primitive blocks. -/
theorem reduced_wave (a : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) :
    reduced a *ᵥ wave ψ = ((mass (project a ψ) : ℂ) / mass a) • wave ψ := by
  have hq : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  unfold wave
  rw [reduced, smul_mulVec, phase_gram, smul_smul]
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hq, mul_comm, div_eq_mul_inv]
  rfl

end TDCSG.Physics.PhaseSector
