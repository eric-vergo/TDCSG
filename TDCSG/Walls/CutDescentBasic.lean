/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DepthRounding
public import TDCSG.Walls.GoldenDescentGeometry
import all TDCSG.Walls.DeepShort

/-!
# Short contacts in the internal plane of the fivefold centre graph

Two active labels at internal distance at most one coincide or form a legal
edge whenever the mean of their disk radii is below the square root of six.
-/

@[expose] public section

open Complex Metric Relation TDCSG.Five TDCSG.Five.Label TDCSG.CriticalRadius
open scoped Real goldenRatio

namespace TDCSG.Walls.FiniteCut

/-- A label on one of the two active layers. The window centre is in halved coordinates. -/
def Site (r : ℝ) (x : ℂ) (a : Label) : Prop :=
  (weight a = 0 ∨ weight a = 1) ∧ InWindow r x a

variable {a b : Label} {r t : ℝ} {x : ℂ}

theorem Site.mono (h : Site t x a) (ht : t ≤ r) : Site r x a :=
  ⟨h.1, h.2.trans (by linarith)⟩

theorem site_of_adj (h : (centerGraph r x).Adj a b) : Site r x b := by
  rcases centerGraph_adj.mp h with ⟨hw, ⟨i, rfl⟩, -, hb⟩ | ⟨hw, -, hb, -⟩
  · exact ⟨.inr (by simp [hw]), hb⟩
  · exact ⟨.inl hw, hb⟩

theorem internal_dist_of_adj (h : (centerGraph r x).Adj a b) :
    ‖internal b - internal a‖ = 1 := by
  rcases centerGraph_adj.mp h with ⟨-, ⟨i, rfl⟩, -⟩ | ⟨-, ⟨i, rfl⟩, -⟩
  · simp [internal_add, internal_basis, norm_pow]
  · rw [norm_sub_rev]
    simp [internal_add, internal_basis, norm_pow]

private theorem one_lt_internal_root {i j : Fin 5} (h : i ≠ j) :
    1 < ‖internal (basis i - basis j)‖ := by
  have hd : i + i ≠ j + j :=
    (by decide : ∀ a b : Fin 5, a ≠ b → a + a ≠ b + b) i j h
  have hre : (dir (i + i - (j + j))).re < 1 / 2 := by
    rcases re_dir_of_ne_zero (sub_ne_zero.mpr hd) with h | h <;>
      linarith [Real.goldenRatio_lt_two, Real.one_lt_goldenRatio]
  rw [internal_sub, internal_basis, internal_basis, sq (dir i), sq (dir j), ← dir_add, ← dir_add]
  apply (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq,
    norm_dir, norm_dir, dir_mul_conj_dir]
  linarith

private theorem basis_of_small_sq (hw : weight a = 1) (hs : ∑ j, a j ^ 2 < 3) :
    ∃ i, a = basis i := by
  obtain ⟨i, hi⟩ := peel (show weight (-a) < 0 by simp [hw])
  simp only [Pi.neg_apply, neg_sq] at hi
  refine ⟨i, neg_add_eq_zero.mp ?_⟩
  by_contra he
  obtain ⟨j, k, hjk, he⟩ :=
    exists_basis_sub_basis_of_sq_lt_four (a := -a + basis i) (by simp [hw]) he (by omega)
  rw [he] at hi
  have hj := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({j, k} : Finset (Fin 5)))
    (fun l _ _ ↦ sq_nonneg ((basis j - basis k) l))
  rw [Finset.sum_pair hjk] at hj
  simp [basis_apply, hjk, Ne.symm hjk] at hj
  simp only [Pi.sub_apply, basis_apply] at hi
  omega

private theorem contact_sq (ha : Site r x a) (hb : Site t x b)
    (hr : ((r + t) / 2) ^ 2 < 6) (h : ‖internal a - internal b‖ ≤ 1) :
    ∑ j, (a - b) j ^ 2 < 3 := by
  have hp : ‖proj (a - b)‖ ≤ (r + t) / 2 := by
    rw [map_sub, ← sub_sub_sub_cancel_right (proj a) (proj b) x]
    exact (norm_sub_le ..).trans ((add_le_add ha.2 hb.2).trans_eq (add_div ..).symm)
  have hw : (weight (a - b) : ℝ) ^ 2 ≤ 1 := by
    rw [map_sub]
    rcases ha.1 with h₁ | h₁ <;> rcases hb.1 with h₂ | h₂ <;> rw [h₁, h₂] <;> norm_num
  have hsq : ∑ j, ((a - b) j : ℝ) ^ 2 < 3 := by
    rw [← internal_sub] at h
    linarith [parseval_five (a - b), pow_le_pow_left₀ (norm_nonneg _) hp 2,
      pow_le_pow_left₀ (norm_nonneg _) h 2]
  exact_mod_cast hsq

/-- Close internal points on the two layers belong to the same component at the larger
radius. One step suffices, including contact with a rim. -/
theorem eq_or_adj_of_internal_le_one (ha : Site r x a) (hb : Site t x b)
    (ht : t ≤ r) (hr : ((r + t) / 2) ^ 2 < 6) (h : ‖internal a - internal b‖ ≤ 1) :
    a = b ∨ (centerGraph r x).Adj a b := by
  have hs := contact_sq ha hb hr h
  by_cases hw : weight a = weight b
  · left
    by_contra hn
    obtain ⟨i, j, hij, he⟩ := exists_basis_sub_basis_of_sq_lt_four
      (show weight (a - b) = 0 by simp [hw]) (sub_ne_zero.mpr hn) (by omega)
    rw [← internal_sub, he] at h
    exact (one_lt_internal_root hij).not_ge h
  right
  have ha' := ha.1
  have hb' := hb.1
  rcases ha' with h₀ | h₁
  · have hs' : ∑ j, (b - a) j ^ 2 < 3 := by
      rw [← neg_sub]; simpa only [Pi.neg_apply, neg_sq]
    obtain ⟨i, hi⟩ := basis_of_small_sq (show weight (b - a) = 1 by rw [map_sub]; omega) hs'
    exact CenterEdge.adj ⟨h₀, ⟨i, by rw [← hi, add_sub_cancel]⟩, ha.2, (hb.mono ht).2⟩
  · obtain ⟨i, hi⟩ := basis_of_small_sq (show weight (a - b) = 1 by rw [map_sub]; omega) hs
    exact CenterEdge.adj (n := b) (m := a)
      ⟨by omega, ⟨i, by rw [← hi, add_sub_cancel]⟩, (hb.mono ht).2, ha.2⟩ |>.symm

end TDCSG.Walls.FiniteCut
