/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Interval exchanges along a segment and elements of infinite order

A permutation of `ℂ` that exchanges two adjacent collinear segments by translations acts on their
union as a rotation of a circle. If the ratio of the two lengths is irrational, that rotation has
infinite order, and so does the permutation.

## Main statements

* `TDCSG.orderOf_eq_zero_of_exchange`: if powers of `g` carry `p + u V` to `p + (u + 1) V` for
  `-ρ < u < 0` and to `p + (u - ρ) V` for `0 < u < 1`, up to countably many `u`, and `ρ` is
  irrational, then `g` has infinite order. The powers may depend on `u`.
-/

@[expose] public section

open Equiv Set

namespace TDCSG

/-- A permutation whose powers exchange the segments `p + (-ρ, 0) V` and `p + (0, 1) V` by
translations, up to countably many points, has infinite order when `ρ` is irrational. The power
used may depend on the point. -/
theorem orderOf_eq_zero_of_exchange {g : Perm ℂ} {p V : ℂ} (hV : V ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hirr : Irrational ρ) {bad : Set ℝ} (hbad : bad.Countable)
    (hneg : ∀ u ∈ Ioo (-ρ) 0, u ∉ bad → ∃ k : ℕ, (g ^ k) (p + u * V) = p + (u + 1 : ℝ) * V)
    (hpos : ∀ u ∈ Ioo 0 1, u ∉ bad → ∃ k : ℕ, (g ^ k) (p + u * V) = p + (u - ρ : ℝ) * V) :
    orderOf g = 0 := by
  have hcount : (⋃ m : ℕ, ⋃ n : ℕ, (fun u : ℝ ↦ u + m - n * ρ) ⁻¹' insert 0 bad).Countable := by
    refine countable_iUnion fun m ↦ countable_iUnion fun n ↦ (hbad.insert 0).preimage ?_
    intro x y h
    simpa using h
  obtain ⟨u, hu, hgen⟩ : ∃ u ∈ Ioo (0 : ℝ) 1,
      u ∉ ⋃ m : ℕ, ⋃ n : ℕ, (fun u : ℝ ↦ u + m - n * ρ) ⁻¹' insert 0 bad := by
    by_contra! h
    exact Cardinal.Real.Ioo_countable_iff.not.2 (by norm_num) (hcount.mono h)
  simp only [mem_iUnion, mem_preimage, mem_insert_iff, not_exists, not_or] at hgen
  have key (N : ℕ) : ∃ m n k : ℕ, m + n = N ∧ u + m - n * ρ ∈ Ioo (-ρ) 1 ∧
      (g ^ k) (p + u * V) = p + (u + m - n * ρ : ℝ) * V := by
    induction N with
    | zero => exact ⟨0, 0, 0, rfl, by simpa using ⟨by linarith [hu.1], hu.2⟩, by simp⟩
    | succ N ih =>
      obtain ⟨m, n, k, hN, hI, hk⟩ := ih
      obtain ⟨h0, hb⟩ := hgen m n
      rcases lt_or_gt_of_ne h0 with h | h
      · obtain ⟨j, hj⟩ := hneg _ ⟨hI.1, h⟩ hb
        refine ⟨m + 1, n, j + k, by omega, ⟨?_, ?_⟩, ?_⟩
        · push_cast; linarith [hI.1]
        · push_cast; linarith
        · rw [pow_add, Perm.mul_apply, hk, hj]; push_cast; ring
      · obtain ⟨j, hj⟩ := hpos _ ⟨h, hI.2⟩ hb
        refine ⟨m, n + 1, j + k, by omega, ⟨?_, ?_⟩, ?_⟩
        · push_cast; linarith
        · push_cast; linarith [hI.2]
        · rw [pow_add, Perm.mul_apply, hk, hj]; push_cast; ring
  choose m n k hN _ hk using key
  by_contra hg
  have hfin : (Submonoid.powers g : Set (Perm ℂ)).Finite :=
    (orderOf_ne_zero_iff.1 hg).finite_powers
  refine infinite_of_injective_forall_mem (f := fun N ↦ (g ^ k N) (p + u * V)) (fun M N h ↦ ?_)
    (fun N ↦ mem_image_of_mem (fun h : Perm ℂ ↦ h (p + u * V))
      (Submonoid.mem_powers_iff _ _ |>.2 ⟨k N, rfl⟩)) (hfin.image _)
  simp only [hk] at h
  have h' : (u + m M - n M * ρ : ℝ) = u + m N - n N * ρ := by
    exact_mod_cast mul_right_cancel₀ hV (add_left_cancel h)
  have hn : n M = n N := by
    by_contra hne
    have hd : ((n M : ℤ) - n N : ℝ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    apply hirr.ne_rational ((m M : ℤ) - m N) ((n M : ℤ) - n N)
    push_cast at hd ⊢
    rw [eq_div_iff hd]
    linarith
  have hm : m M = m N := by
    rw [hn] at h'
    exact_mod_cast (by linarith : (m M : ℝ) = m N)
  rw [← hN M, ← hN N, hm, hn]

end TDCSG

end
