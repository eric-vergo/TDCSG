/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.StrideMellin
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Local factors and noncancellation of the stride determinant

At any admissible extension, removing its available ramified Euler factors
gives the Dirichlet L-function of the character on the original unit group.
Its nonvanishing at one makes the analytic determinant residue nonzero.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Module Set
open scoped Topology

namespace TDCSG.Continuation.AnonymousStride

open StableStride StrideMellin

variable {N : ℕ} [NeZero N] {B : ZMod N →* End ℂ (Space (ZMod N))}

/-- The character realizing a stride line induces the original unit character. -/
theorem realizes_line (h : Extends B) (χ : DirichletCharacter ℂ N) :
    ∃ (d : ℕ) (hd : d ∣ N) (ψ : DirichletCharacter ℂ d),
      ψ.changeLevel hd = χ ∧ ∀ n : ℕ, h.eigen χ n = ψ n := by
  obtain ⟨d, hd, ψ, hψ⟩ := h.dirichlet χ
  refine ⟨d, hd, ψ, ?_, hψ⟩
  apply MulChar.ext
  intro u
  have hu := hψ ((u : ZMod N).val)
  rw [ZMod.natCast_zmod_val, h.eigen_unit] at hu
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ← ZMod.natCast_val]
  exact hu.symm

private theorem series_eq_character {d : ℕ} [NeZero d] (h : Extends B)
    (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ d)
    (hc : ∀ n : ℕ, h.eigen χ n = ψ n) (hn : χ ≠ 1 → ψ ≠ 1) {s : ℂ}
    (hs : χ ≠ 1 ∨ s ≠ 1) : series (h.eigen χ) s = ψ.LFunction s := by
  have he : series (h.eigen χ) =ᶠ[𝓝 (2 : ℂ)] ψ.LFunction := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries ψ hz, LSeries,
      (ZMod.LSeriesSummable_of_one_lt_re ψ hz).tsum_eq_zero_add, LSeries.term_zero, zero_add]
    symm
    exact ((hasSum_series (h.eigen χ) hz).congr_fun fun n ↦ by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
      rw [hc (n + 1)]
      push_cast
      rfl).tsum_eq
  rcases hs with hχ | hs
  · have hf : AnalyticOnNhd ℂ (series (h.eigen χ)) univ :=
      fun z _ ↦ analytic_eigen h hχ z
    have hg : AnalyticOnNhd ℂ ψ.LFunction univ :=
      fun z _ ↦ (DirichletCharacter.differentiable_LFunction (hn hχ)).analyticAt z
    exact congrFun (hf.eq_of_eventuallyEq hg he) s
  · have hf : AnalyticOnNhd ℂ (series (h.eigen χ)) ({1}ᶜ : Set ℂ) :=
      fun _ hz ↦ PeriodicSeries.analyticAt_extension (NeZero.pos N) (periodic _)
        (.inr hz)
    have hg : AnalyticOnNhd ℂ ψ.LFunction ({1}ᶜ : Set ℂ) :=
      DifferentiableOn.analyticOnNhd (fun z hz ↦
        (ψ.differentiableAt_LFunction z (.inl hz)).differentiableWithinAt)
        isOpen_compl_singleton
    refine hf.eqOn_of_preconnected_of_eventuallyEq hg ?_ (z₀ := 2) (by simp) he hs
    exact (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected

/-- Clearing the factors available at primes dividing the original level gives the
original-level Dirichlet character's L-function. A killed line contributes a factor one. -/
theorem clear_local_factors (h : Extends B) (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : χ ≠ 1 ∨ s ≠ 1) :
    series (h.eigen χ) s * ∏ p ∈ N.primeFactors, (1 - h.eigen χ p * (p : ℂ) ^ (-s)) =
      χ.LFunction s := by
  obtain ⟨d, hd, ψ, hψ, hc⟩ := realizes_line h χ
  let : NeZero d := ⟨by rintro rfl; exact NeZero.ne N (zero_dvd_iff.mp hd)⟩
  have hn (hχ : χ ≠ 1) : ψ ≠ 1 := by
    intro he
    exact hχ (by rw [← hψ, he, DirichletCharacter.changeLevel_one])
  rw [series_eq_character h χ ψ hc hn hs, show χ.LFunction s = (ψ.changeLevel hd).LFunction s
    from congrArg (fun ξ ↦ DirichletCharacter.LFunction ξ s) hψ.symm,
    DirichletCharacter.LFunction_changeLevel hd ψ (hs.imp_left hn)]
  exact congrArg (ψ.LFunction s * ·) (prod_congr rfl fun p _ ↦ by rw [hc p])

/-- A local denominator has no zero in the positive half-plane. -/
theorem local_denominator_ne_zero (h : Extends B) (χ : DirichletCharacter ℂ N)
    {p : ℕ} (hp : 1 < p) {s : ℂ} (hs : 0 < s.re) :
    1 - h.eigen χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  obtain ⟨_, _, ψ, _, hc⟩ := realizes_line h χ
  intro he
  have hz : h.eigen χ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp he).symm
  have hn : ‖h.eigen χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [hc p, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega : 0 < p), Complex.neg_re]
    exact (mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (neg_lt_zero.mpr hs))
  rw [hz, norm_one] at hn
  exact (lt_irrefl 1) hn

/-- Local factor removal preserves the zeros of the continued line in the positive
half-plane, wherever the functions are regular. -/
theorem line_eq_zero_iff (h : Extends B) (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 0 < s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) :
    series (h.eigen χ) s = 0 ↔ χ.LFunction s = 0 := by
  rw [← clear_local_factors h χ hχs, mul_eq_zero]
  exact (or_iff_left (prod_ne_zero_iff.mpr fun p hp ↦
    local_denominator_ne_zero h χ (Nat.prime_of_mem_primeFactors hp).one_lt hs)).symm

/-- None of the nonprincipal stride lines vanishes at one. -/
theorem line_one_ne_zero (h : Extends B) {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    series (h.eigen χ) 1 ≠ 0 := by
  rw [ne_eq, line_eq_zero_iff h χ (by simp) (.inl hχ)]
  exact DirichletCharacter.LFunction_apply_one_ne_zero hχ

private theorem principal_value (h : Extends B) (j : ZMod N) :
    h.eigen 1 j = 0 ∨ h.eigen 1 j = 1 := by
  by_cases hj : h.eigen 1 j = 0
  · exact Or.inl hj
  right
  rw [h.eigen_eq 1 j hj,
    coefficient_of_lift _ (fun u _ ↦ MulChar.one_apply_coe u) _ (lift_spec j),
    MulChar.one_apply_coe]

/-- The determinant has a nonzero punctured residue at one for every extension. -/
theorem determinant_residue_ne_zero (h : Extends B) :
    ∃ r : ℂ, r ≠ 0 ∧
      Tendsto (fun s ↦ (s - 1) * LinearMap.det (matrixSeries B s)) (𝓝[≠] 1) (𝓝 r) := by
  classical
  refine ⟨_, mul_ne_zero (div_ne_zero ?_ (NeZero.ne _)) ?_, determinant_residue h⟩
  · have hpos : 0 < ∑ j, (h.eigen 1 j).re := by
      refine sum_pos' (fun j _ ↦ ?_) ⟨1, mem_univ _, ?_⟩
      · rcases principal_value h j with hj | hj <;> simp [hj]
      · rw [map_one, one_re]
        exact zero_lt_one
    intro hz
    rw [← Complex.re_sum, hz, zero_re] at hpos
    exact (lt_irrefl 0) hpos
  · exact prod_ne_zero_iff.mpr fun χ hχ ↦ line_one_ne_zero h (mem_erase.mp hχ).1

/-- With only one possible local factor, one nonzero continued wave reading
extracts the selected prime coefficient without any derivatives. -/
theorem extract_single_factor (h : Extends B) (χ : DirichletCharacter ℂ N)
    {p : ℕ} (hp : p ∈ N.primeFactors)
    (hz : ∀ q ∈ N.primeFactors, q ≠ p → h.eigen χ q = 0)
    {s : ℂ} (hs : χ ≠ 1 ∨ s ≠ 1) (hn : series (h.eigen χ) s ≠ 0) :
    h.eigen χ p = (1 - χ.LFunction s / series (h.eigen χ) s) * (p : ℂ) ^ s := by
  have hpn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have he := clear_local_factors h χ hs
  have hprod : ∏ q ∈ N.primeFactors.erase p,
      (1 - h.eigen χ q * (q : ℂ) ^ (-s)) = 1 := by
    refine prod_eq_one fun q hq ↦ ?_
    rw [hz q (mem_erase.mp hq).2 (mem_erase.mp hq).1, zero_mul, sub_zero]
  rw [← mul_prod_erase _ _ hp, hprod, mul_one, Complex.cpow_neg] at he
  rw [← he, mul_div_cancel_left₀ _ hn, sub_sub_cancel, mul_assoc,
    inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.mpr (.inl hpn)), mul_one]

end TDCSG.Continuation.AnonymousStride
