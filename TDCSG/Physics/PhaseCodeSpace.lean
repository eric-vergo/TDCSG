/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PhaseSectorMixture
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Residue spaces and unit character projections

The primitive polynomial coefficients give linear coordinates on each sector.
For inner products we use counting measure on all residues.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Physics.PhaseSector

namespace TDCSG.Physics.PhaseCode

/-- Residue register. -/
abbrev Register (q : ℕ) := EuclideanSpace ℂ (ZMod q)

/-- Characters labeling the sectors. -/
abbrev Label (q : ℕ) := DirichletCharacter ℂ q

variable {q : ℕ} [NeZero q]

/-- Multiplicity of the character in the residue register. -/
def width (ψ : Label q) : ℕ := (q / ψ.conductor).divisors.card

/-- Unit eigenspace with its inherited Hilbert structure. -/
def sector (ψ : Label q) : Submodule ℂ (Register q) where
  carrier := {a | Eigen a.ofLp ψ}
  zero_mem' := by intro u x; simp
  add_mem' := by
    intro a b ha hb u x
    change a _ + b _ = ψ u * (a x + b x)
    rw [show a _ = _ from ha u x, show b _ = _ from hb u x, mul_add]
  smul_mem' := by
    intro c a ha u x
    change c * a _ = ψ u * (c * a x)
    rw [show a _ = _ from ha u x, mul_left_comm]

/-- Every choice of primitive polynomial coefficients is available, uniquely. -/
theorem finrank_sector (ψ : Label q) :
    Module.finrank ℂ (sector ψ) = width ψ := by
  classical
  let S := (q / ψ.conductor).divisors
  let extend (f : S → ℂ) (d : ℕ) : ℂ := if h : d ∈ S then f ⟨d, h⟩ else 0
  have hs (f : S → ℂ) : Represents (block ψ (extend f)) ψ.primitiveCharacter S (extend f) :=
    block_represents fun d h ↦ dite_eq_right h
  let L : (S → ℂ) →ₗ[ℂ] sector ψ :=
    { toFun := fun f ↦ ⟨WithLp.toLp 2 (block ψ (extend f)), eigen_block ψ _⟩
      map_add' := by
        intro f g
        ext x
        simp only [Submodule.coe_add, PiLp.add_apply, block,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d hd
        simp [extend, show d ∈ S from hd, add_mul]
      map_smul' := by
        intro c f
        ext x
        simp [block, extend, Finset.mul_sum, mul_assoc, mul_dite] }
  have hi : Function.Injective L := by
    intro f g e
    have h : block ψ (extend f) = block ψ (extend g) :=
      congrArg (fun v : sector ψ ↦ v.val.ofLp) e
    have hz : 0 ∉ S := fun he ↦ (Nat.lt_irrefl _) (Nat.pos_of_mem_divisors he)
    have he := (hs f).unique (h.symm ▸ hs g) hz hz
    funext d
    simpa [extend, d.property] using congrFun he d.val
  have ho : Function.Surjective L := by
    intro a
    obtain ⟨p, hp, -⟩ := eigen_iff_represents.mp (show Eigen a.val.ofLp ψ from a.property)
    refine ⟨fun d ↦ p d, Subtype.ext ?_⟩
    have h : extend (fun d ↦ p d) = p := by
      funext d
      by_cases hd : d ∈ S
      · simp [extend, hd]
      exact (dite_eq_right hd).trans (hp.1 d hd).symm
    dsimp [L]
    rw [h, ← hp.eq_block]
  rw [← (LinearEquiv.ofBijective L ⟨hi, ho⟩).finrank_eq, Module.finrank_pi, Fintype.card_coe]
  rfl

/-- The residue branch indexed by the erased control. -/
def rotate (u : (ZMod q)ˣ) (a : Register q) : Register q :=
  WithLp.toLp 2 ((phase a.ofLp).row u)

theorem rotate_inner (u : (ZMod q)ˣ) (a b : Register q) :
    ⟪rotate u a, rotate u b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Fintype.sum_equiv u.mulLeft _ _ fun _ ↦ rfl

/-- Fourier component of a residue vector. -/
def part (ψ : Label q) : Register q →ₗ[ℂ] Register q where
  toFun a := WithLp.toLp 2 (project a.ofLp ψ)
  map_add' := by
    intro a b
    ext x
    simp [project, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c a
    ext x
    simp [project, Finset.mul_sum, mul_left_comm]

theorem part_mem (ψ : Label q) (a : Register q) : part ψ a ∈ sector ψ :=
  eigen_project _ _

theorem part_eq_sum (ψ : Label q) (a : Register q) :
    part ψ a = (q.totient : ℂ)⁻¹ • ∑ u : (ZMod q)ˣ, ψ u • rotate u⁻¹ a := by
  ext x
  simp [part, project, rotate, WithLp.ofLp_sum, Matrix.row, phase]

theorem rotate_eq_sum (u : (ZMod q)ˣ) (a : Register q) :
    rotate u a = ∑ ψ : Label q, ψ u • part ψ a := by
  ext x
  simpa [rotate, Matrix.row, part, WithLp.ofLp_sum] using phase_expansion a.ofLp u x

theorem sum_part (a : Register q) : ∑ ψ : Label q, part ψ a = a := by
  ext x
  simpa [part, WithLp.ofLp_sum] using sum_project a.ofLp x

theorem sector_orthogonal {ψ φ : Label q} {a b : Register q} (ha : a ∈ sector ψ)
    (hb : b ∈ sector φ) (h : ψ ≠ φ) : ⟪a, b⟫_ℂ = 0 := by
  simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using
    Eigen.orthogonal (a := a.ofLp) (b := b.ofLp) ha hb h

theorem inner_part_of_mem {ψ : Label q} {a : Register q} (ha : a ∈ sector ψ)
    (b : Register q) : ⟪a, part ψ b⟫_ℂ = ⟪a, b⟫_ℂ := by
  conv_rhs => rw [← sum_part b, inner_sum]
  rw [Finset.sum_eq_single ψ (fun φ _ h ↦ sector_orthogonal ha (part_mem φ b) h.symm)
    (by simp)]

open scoped Classical in
theorem part_of_mem {φ : Label q} {a : Register q} (ha : a ∈ sector φ) (ψ : Label q) :
    part ψ a = if ψ = φ then a else 0 := by
  split_ifs with h
  · subst φ
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_right, inner_part_of_mem ((sector ψ).sub_mem (part_mem ψ a) ha), sub_self]
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_part_of_mem (part_mem ψ a), sector_orthogonal (part_mem ψ a) ha h]

theorem inner_eq_sum (a b : Register q) :
    ⟪a, b⟫_ℂ = ∑ ψ : Label q, ⟪part ψ a, part ψ b⟫_ℂ := by
  simp_rw [inner_part_of_mem (part_mem _ _), ← sum_inner, sum_part]

end TDCSG.Physics.PhaseCode
