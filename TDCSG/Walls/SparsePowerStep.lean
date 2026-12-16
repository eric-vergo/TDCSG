/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SparsePowerFactors
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Removing one factor at a time

A dominant factor preserves a definite fraction of the peak. For two
separated factors at least one does so by a two-by-two determinant.
-/

open Polynomial Finset Filter Topology

namespace TDCSG.Walls.SparsePower

noncomputable section

/-- Uniform estimate in the direction, summable input and error budget. -/
@[expose] public def Estimate (m : ℕ) (K : ℝ) (p : ℂ[X]) : Prop :=
  ∀ (d : ℂ), d ≠ 0 → ∀ (f : ℂ → ℂ) (M ε : ℝ), Summable f → (∑' x, ‖f x‖) ≤ M →
    (∀ z, ‖act d p f z‖ ≤ ε) → ∀ x, ‖f x‖ ^ m ≤ K * ε * M ^ (m - 1)

variable {f : ℂ → ℂ} {M K L δ : ℝ} {m : ℕ} {p : ℂ[X]}

public theorem Estimate.mono (h : Estimate m K p) (hk : K ≤ L) : Estimate m L p := by
  intro d hd f M ε hf hm he x
  have hM := (tsum_nonneg fun x ↦ norm_nonneg (f x)).trans hm
  have hε := (norm_nonneg _).trans (he 0)
  exact (h d hd f M ε hf hm he x).trans (by gcongr)

private theorem peak (hf : Summable f) : ∃ x, ∀ y, ‖f y‖ ≤ ‖f x‖ := by
  by_cases h : ∃ x, 0 < ‖f x‖
  · obtain ⟨x, hx⟩ := h
    have ht := eventually_cofinite.mp (hf.norm.tendsto_cofinite_zero.eventually (gt_mem_nhds hx))
    have hmem : x ∈ ht.toFinset := by simp
    obtain ⟨y, _, hy⟩ := exists_max_image ht.toFinset (fun z ↦ ‖f z‖) ⟨x, hmem⟩
    refine ⟨y, fun z ↦ ?_⟩
    by_cases hz : ‖f z‖ < ‖f x‖
    · exact hz.le.trans (hy x hmem)
    exact hy z (by simp [le_of_not_gt hz])
  push Not at h
  exact ⟨0, fun z ↦ (h z).trans (norm_nonneg _)⟩

private theorem act_lin (d : ℂ) (u : Factor) (f : ℂ → ℂ) (x : ℂ) :
    act d (lin u) f x = u.val.1 * f (x - d) + u.val.2 * f x := by
  rw [lin, map_add, LinearMap.add_apply, Pi.add_apply, act_mul, act_C, act_X, act_C]

private theorem lin_mass (d : ℂ) (u : Factor) (hf : Summable f) (hm : (∑' x, ‖f x‖) ≤ M) :
    Summable (act d (lin u) f) ∧ (∑' x, ‖act d (lin u) f x‖) ≤ 2 * M := by
  have hs : Summable (fun x ↦ f (x - d)) := (Equiv.subRight d).summable_iff.mpr hf
  have hl (x) : ‖act d (lin u) f x‖ ≤ ‖f (x - d)‖ + ‖f x‖ := by
    rw [act_lin]
    apply (norm_add_le ..).trans
    rw [norm_mul, norm_mul]
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp (factor_norm u).le
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h₁)
      (mul_le_of_le_one_left (norm_nonneg _) h₂)
  have ht : Summable (act d (lin u) f) := .of_norm_bounded (hs.norm.add hf.norm) hl
  refine ⟨ht, (ht.norm.tsum_le_tsum hl (hs.norm.add hf.norm)).trans ?_⟩
  rw [hs.norm.tsum_add hf.norm, two_mul]
  exact add_le_add (((Equiv.subRight d).tsum_eq (fun x ↦ ‖f x‖)).le.trans hm) hm

variable {D : ℕ} {t : Finset (Fin D)} {u : Fin D → Factor}

/-- It suffices to remove a factor which preserves a fixed fraction of the peak. -/
public theorem step (hδ : 0 < δ)
    (h : ∀ d : ℂ, ∀ f : ℂ → ℂ, Summable f → ∀ x, ∃ i ∈ t,
      Estimate m K (block (t.erase i) u) ∧ ∃ y, δ * ‖f x‖ ≤ ‖act d (lin (u i)) f y‖) :
    Estimate m (K * 2 ^ (m - 1) / δ ^ m) (block t u) := by
  intro d hd f M ε hf hm he x
  obtain ⟨i, hi, hq, y, hy⟩ := h d f hf x
  obtain ⟨hg, hl⟩ := lin_mass d (u i) hf hm
  have hp : block t u = block (t.erase i) u * lin (u i) :=
    (prod_erase_mul _ _ hi).symm
  simp_rw [hp, act_mul] at he
  have H := (pow_le_pow_left₀ (by positivity) hy m).trans (hq d hd _ _ _ hg hl he y)
  rw [mul_pow, mul_pow] at H
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  convert H using 1
  ring

/-- A dominant entry gives a lower bound by reverse triangle at a maximum. -/
public theorem dominant (u : Factor) (h : δ ≤ |‖u.val.1‖ - ‖u.val.2‖|)
    (d : ℂ) (hf : Summable f) (x : ℂ) :
    ∃ y, δ * ‖f x‖ ≤ ‖act d (lin u) f y‖ := by
  have aux (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by
    simpa using norm_sub_norm_le a (-b)
  obtain ⟨z, hz⟩ := peak hf
  suffices ∃ y, |‖u.val.1‖ - ‖u.val.2‖| * ‖f z‖ ≤ ‖act d (lin u) f y‖ by
    obtain ⟨y, hy⟩ := this
    exact ⟨y, (mul_le_mul h (hz x) (norm_nonneg _) (abs_nonneg _)).trans hy⟩
  rcases le_total ‖u.val.1‖ ‖u.val.2‖ with hu | hu
  · refine ⟨z, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hu), neg_sub, sub_mul, act_lin, add_comm]
    apply le_trans _ (aux ..)
    rw [norm_mul, norm_mul]
    gcongr
    exact hz _
  · refine ⟨z + d, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hu), sub_mul, act_lin, add_sub_cancel_right]
    apply le_trans _ (aux ..)
    rw [norm_mul, norm_mul]
    gcongr
    exact hz _

/-- The determinant certifies that two factors cannot both be small. -/
public theorem separated (u v : Factor)
    (h : 2 * δ ≤ ‖u.val.1 * v.val.2 - v.val.1 * u.val.2‖)
    (d : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    δ * ‖f x‖ ≤ ‖act d (lin u) f x‖ ∨ δ * ‖f x‖ ≤ ‖act d (lin v) f x‖ := by
  have e : (u.val.1 * v.val.2 - v.val.1 * u.val.2) * f x =
      u.val.1 * act d (lin v) f x - v.val.1 * act d (lin u) f x := by
    rw [act_lin, act_lin]
    ring
  have H := mul_le_mul_of_nonneg_right h (norm_nonneg (f x))
  rw [← norm_mul, e] at H
  have hh := H.trans (norm_sub_le ..)
  rw [norm_mul, norm_mul] at hh
  have h₁ := mul_le_of_le_one_left (norm_nonneg (act d (lin v) f x))
    (max_le_iff.mp (factor_norm u).le).1
  have h₂ := mul_le_of_le_one_left (norm_nonneg (act d (lin u) f x))
    (max_le_iff.mp (factor_norm v).le).1
  by_contra! hh'
  linarith

end

end TDCSG.Walls.SparsePower
