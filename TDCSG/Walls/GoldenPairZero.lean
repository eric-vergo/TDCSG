/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenPairOrbit
import all TDCSG.Walls.StarCode
import TDCSG.Walls.WindowPattern

/-!
# A forbidden displacement in the entire orbit of zero

Every third golden contraction of the long diagonal lies in one affine class.
Multiplying it by φ or φ⁴ gives a singleton residue modulo two, which cannot be
a difference of any two orbit points.
-/

@[expose] public section

open Set Filter TDCSG.CriticalRadius
open scoped goldenRatio Topology

namespace TDCSG.Five.GoldenPair

open Label Cyc

local notation "E" => embed pointE
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

/-- A sequence of physical displacements tending to zero. -/
noncomputable def diagonal (j : ℕ) : ℂ := (zeta ^ 2 - 1) * ((φ : ℂ) - 1) ^ (3 * j)

private theorem diagonal_class (j : ℕ) : ∃ x ∈ O, diagonal j = zeta ^ 2 - 1 + 2 * E * x := by
  have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton _)
  have ht : (φ : ℂ) - 1 ∈ O := by
    rw [← zeta_add_zeta_pow_four]
    exact add_mem hz (pow_mem hz _)
  have hh : ((φ : ℂ) - 1) ^ 3 = 1 + 2 * ((φ : ℂ) - 1 - 1) := by
    have hφ : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
    linear_combination ((φ : ℂ) - 2) * hφ
  obtain ⟨a, ha, he⟩ := proj_eq_pointE_mul (a := basis 2 - basis 0) (by simp)
  rw [map_sub, proj_basis, proj_basis, dir_zero] at he
  change zeta ^ 2 - 1 = E * a at he
  induction j with
  | zero => exact ⟨0, zero_mem _, by simp [diagonal]⟩
  | succ j ih =>
    obtain ⟨x, hx, hx'⟩ := ih
    refine ⟨_, add_mem (mul_mem ha (sub_mem ht (one_mem _))) (mul_mem hx (pow_mem ht 3)), ?_⟩
    rw [diagonal, Nat.mul_succ, pow_add, ← mul_assoc, ← diagonal, hx', hh, he]
    ring

/-- At every supercritical radius these pairs occur in the actual orbit. -/
theorem eventually_diagonal {r : ℝ} (hr : criticalRadius 5 < r) :
    ∀ᶠ j : ℕ in atTop, diagonal j ∈ orbit 5 5 r r 0 := by
  have ht : ‖(φ : ℂ) - 1‖ < 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio)]
    linarith [Real.goldenRatio_lt_two]
  have hl : Tendsto diagonal atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖((φ : ℂ) - 1) ^ 3‖ < 1 by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht (by decide))).const_mul (zeta ^ 2 - 1)
    unfold diagonal
    simpa only [pow_mul, mul_zero] using hh
  filter_upwards [hl.norm.eventually_lt_const (by simpa using sub_pos.mpr hr :
    ‖(0 : ℂ)‖ < r - criticalRadius 5)] with j hj
  exact (mem_orbit_zero_iff_cyclotomic hj).mpr ⟨2, diagonal_class j⟩

private theorem singleton_ne (i j : Fin 5) (a : Label) :
    dir i - dir j ≠ zeta + 2 * proj a := by
  intro h
  let b := basis i - basis j - basis 1 - (a + a)
  have hp : proj b = 0 := by
    simp only [b, map_sub, map_add, proj_basis, show dir 1 = zeta by simp [dir]]
    linear_combination h
  obtain ⟨m, hm⟩ := (proj_zero_iff_const _).mp hp
  have odd : m % 2 = 1 := by
    have he := congrArg weight (show b = (fun _ ↦ m : Label) from funext hm)
    simp [b, weight_apply (fun _ ↦ m : Label)] at he
    omega
  obtain ⟨k, hk⟩ : ∃ k : Fin 5, k ≠ i ∧ k ≠ j ∧ k ≠ 1 := by
    by_contra! hn
    have := hn 0
    have := hn 2
    have := hn 3
    have := hn 4
    omega
  have he := hm k
  simp [b, basis_apply, hk.1, hk.2.1, hk.2.2] at he
  omega

private theorem singleton_forbidden {r : ℝ} {x y v : ℂ} (hx : x ∈ orbit 5 5 r r 0)
    (hy : y ∈ orbit 5 5 r r 0) (hv : ∃ t ∈ O, v = zeta + 2 * t) : y - x ≠ v := by
  obtain ⟨i, a, ha, rfl⟩ := exists_affine_of_mem_orbit_zero hy
  obtain ⟨j, b, hb, rfl⟩ := exists_affine_of_mem_orbit_zero hx
  obtain ⟨t, ht, rfl⟩ := hv
  have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton _)
  have hE : E ∈ O := by
    rw [show E = zeta - zeta ^ 2 by simp [pointE, embed, sub_eq_add_neg]]
    exact sub_mem hz (pow_mem hz _)
  obtain ⟨l, hl⟩ := of_adjoin (sub_mem ht (mul_mem hE (sub_mem ha hb)))
  intro he
  apply singleton_ne i j l
  rw [hl, dir, dir]
  linear_combination he

/-- Both golden enlargements are absent everywhere, including on the rims. -/
theorem forbidden {r : ℝ} {x y : ℂ} (hx : x ∈ orbit 5 5 r r 0)
    (hy : y ∈ orbit 5 5 r r 0) (j : ℕ) :
    y - x ≠ (φ : ℂ) * diagonal j ∧ y - x ≠ (φ : ℂ) ^ 4 * diagonal j := by
  have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton _)
  have hE : E ∈ O := by
    rw [show E = zeta - zeta ^ 2 by simp [pointE, embed, sub_eq_add_neg]]
    exact sub_mem hz (pow_mem hz _)
  have hg : (φ : ℂ) ∈ O := by
    rw [← neg_neg (φ : ℂ), ← zeta_sq_add_zeta_cube]
    exact neg_mem (add_mem (pow_mem hz _) (pow_mem hz _))
  obtain ⟨a, ha, he⟩ := diagonal_class j
  have hd : diagonal j ∈ O := by
    rw [he]
    exact add_mem (sub_mem (pow_mem hz _) (one_mem _))
      (mul_mem (mul_mem (ofNat_mem _ _) hE) ha)
  have h : ∃ t ∈ O, (φ : ℂ) * diagonal j = zeta + 2 * t := by
    refine ⟨_, add_mem (add_mem (pow_mem hz 2) (pow_mem hz 3))
      (mul_mem hg (mul_mem hE ha)), ?_⟩
    rw [he]
    linear_combination (zeta ^ 2 - 1) * zeta_sq_add_zeta_cube - one_add_zeta_add - zeta_pow_five
  refine ⟨singleton_forbidden hx hy h, singleton_forbidden hx hy ?_⟩
  obtain ⟨t, ht, ht'⟩ := h
  refine ⟨_, add_mem ht (mul_mem (add_mem hg (one_mem _)) hd), ?_⟩
  have hφ : (φ : ℂ) ^ 2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
  linear_combination ht' + ((φ : ℂ) ^ 2 + φ + 2) * diagonal j * hφ

end TDCSG.Five.GoldenPair

end
