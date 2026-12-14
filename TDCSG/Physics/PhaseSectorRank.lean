/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic

/-!
# Rank of the controlled powering matrix

The identity row anchors the rank test. Unit control allows arbitrary values on
nonunits subject to covariance. Control by all residues tests multiplicativity.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Physics.PhaseSector

variable {q : ℕ} [NeZero q] {a : ZMod q → ℂ}

/-- Amplitudes after applying the inverse unit permutation to the readout register. -/
def phase (a : ZMod q → ℂ) : Matrix (ZMod q)ˣ (ZMod q) ℂ :=
  Matrix.of fun u n ↦ a (u * n)

/-- Multiplicative table using all residues, including singular power maps. -/
def table (a : ZMod q → ℂ) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun u n ↦ a (u * n)

/-- Covariance under units. This imposes no normalization at the identity. -/
def Eigen (a : ZMod q → ℂ) (ψ : DirichletCharacter ℂ q) : Prop :=
  ∀ (u : (ZMod q)ˣ) (n : ZMod q), a (u * n) = ψ u * a n

open Submodule in
private theorem rank_one_iff {ι : Type} [Finite ι] (M : Matrix ι (ZMod q) ℂ)
    (i : ι) (hi : M.row i = a) (ha : a ≠ 0) :
    M.rank = 1 ↔ ∀ u, ∃ c : ℂ, ∀ n, M u n = c * a n := by
  have hm (u : ι) : M.row u ∈ span ℂ (Set.range M.row) :=
    subset_span (Set.mem_range_self u)
  have h : a ∈ span ℂ (Set.range M.row) := hi ▸ hm i
  rw [Matrix.rank_eq_finrank_span_row]
  constructor
  · intro hr u
    have hu := hm u
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hr h ha] at hu
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hu
    exact ⟨c, fun n ↦ congrFun hc.symm n⟩
  · intro hr
    have he : span ℂ (Set.range M.row) = ℂ ∙ a := by
      refine le_antisymm (span_le.mpr ?_) (span_le.mpr (Set.singleton_subset_iff.mpr h))
      rintro _ ⟨u, rfl⟩
      obtain ⟨c, hc⟩ := hr u
      exact mem_span_singleton.mpr ⟨c, funext fun n ↦ (hc n).symm⟩
    rw [he, finrank_span_singleton ha]

/-- Rank one is equivalent to proportionality to the initial readout. -/
theorem phase_rank_one_iff (ha : a ≠ 0) :
    (phase a).rank = 1 ↔ ∀ u : (ZMod q)ˣ, ∃ c : ℂ, ∀ n, a (u * n) = c * a n :=
  rank_one_iff (phase a) 1 (by ext; simp [Matrix.row, phase]) ha

/-- It suffices to use minors involving the identity row and one nonzero column. -/
theorem phase_rank_one_iff_minors {r : ZMod q} (hr : a r ≠ 0) :
    (phase a).rank = 1 ↔ ∀ (u : (ZMod q)ˣ) n, a (u * n) * a r = a (u * r) * a n := by
  rw [phase_rank_one_iff (show a ≠ 0 from fun h ↦ hr (congrFun h r))]
  constructor
  · intro h u n
    obtain ⟨c, hc⟩ := h u
    rw [hc, hc, mul_right_comm]
  · intro h u
    exact ⟨a (u * r) / a r, fun n ↦ by rw [div_mul_eq_mul_div, eq_div_iff hr, h]⟩

/-- A nonzero product state picks a unique character on the units. -/
theorem phase_rank_one_iff_eigen (ha : a ≠ 0) :
    (phase a).rank = 1 ↔ ∃! ψ, Eigen a ψ := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp ha
  change a r ≠ 0 at hr
  rw [phase_rank_one_iff ha]
  constructor
  · intro h
    choose c hc using h
    let ρ : (ZMod q)ˣ →* ℂ :=
      { toFun := c
        map_one' := mul_right_cancel₀ hr (by rw [← hc]; simp)
        map_mul' := fun u v ↦ mul_right_cancel₀ hr (by
          rw [← hc, Units.val_mul, mul_assoc, hc, hc, mul_assoc]) }
    refine ⟨MulChar.ofUnitHom ρ.toHomUnits, fun u n ↦ ?_, ?_⟩
    · rw [MulChar.ofUnitHom_coe]
      exact hc u n
    · intro ψ hψ
      apply MulChar.ext
      intro u
      rw [MulChar.ofUnitHom_coe]
      exact mul_right_cancel₀ hr ((hψ u r).symm.trans (hc u r))
  · rintro ⟨ψ, hψ, -⟩ u
    exact ⟨ψ u, hψ u⟩

/-- The stronger rank test with every residue detects complete multiplicativity. -/
theorem table_rank_one_iff (ha : a 1 = 1) :
    (table a).rank = 1 ↔ ∀ u n, a (u * n) = a u * a n := by
  have h : a ≠ 0 := fun e ↦ one_ne_zero (ha.symm.trans (congrFun e 1))
  rw [rank_one_iff (table a) 1 (by ext; simp [Matrix.row, table]) h]
  constructor
  · intro he u n
    obtain ⟨c, hc⟩ := he u
    have hu : a u = c := by simpa [table, ha] using hc 1
    rw [hu]
    exact hc n
  · exact fun he u ↦ ⟨a u, he u⟩

end TDCSG.Physics.PhaseSector
