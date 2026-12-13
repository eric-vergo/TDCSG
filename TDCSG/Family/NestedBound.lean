/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

import Mathlib.RingTheory.RootsOfUnity.Complex
import TDCSG.CriticalRadius.FoldedWalk
public import TDCSG.Family.Return

/-!
# A rescaled bound for two-disk groups

The finite equal-radius group whose turns have order equal to the least even multiple of the
original order supplies uniformly bounded return sets in the original left disk.
-/

@[expose] public section

open Complex Equiv Metric Set
open scoped Real

namespace TDCSG.Family

/-- The two-disk group is finite for every right radius if the equal-radius group with turn
order `n.lcm 2` is finite at the left radius divided by the norm of one minus the rotation
factor. -/
theorem finite_GG_of_finite_rescaled {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (R : ℝ)
    (hf : Finite (GG (n.lcm 2) (n.lcm 2)
      (r / ‖1 - exp (-(2 * π * I / n))‖) (r / ‖1 - exp (-(2 * π * I / n))‖))) :
    Finite (GG n n r R) := by
  let q := exp (-(2 * π * I / n))
  let t := 1 - q
  let m := n.lcm 2
  let s := r / ‖t‖
  -- The chart preserves the left centre and sends the original left disk to the model disk.
  let F (z : ℂ) := (z + 1) / t - 1
  have hn₀ : n ≠ 0 := by omega
  have hm₀ : m ≠ 0 := Nat.lcm_ne_zero hn₀ two_ne_zero
  have : NeZero m := ⟨hm₀⟩
  have hq : IsPrimitiveRoot q n := by
    dsimp only [q]
    rw [exp_neg]
    exact (isPrimitiveRoot_exp n hn₀).inv
  have ht : t ≠ 0 := sub_ne_zero.2 (hq.ne_one (by omega)).symm
  have hqm : q ^ m = 1 := by
    obtain ⟨j, hj⟩ := Nat.dvd_lcm_left n 2
    rw [show m = n * j from hj, pow_mul, hq.pow_eq_one, one_pow]
  have hnegqm : (-q) ^ m = 1 := by
    have hm : Even m := even_iff_two_dvd.2 (Nat.dvd_lcm_right n 2)
    rwa [hm.neg_pow]
  have hprim : IsPrimitiveRoot (exp (-(2 * π * I / m))) m := by
    rw [exp_neg]
    exact (isPrimitiveRoot_exp m hm₀).inv
  have hperm {u z : ℂ} (hu : u ^ m = 1) (hz : z ∈ leftDisk s) :
      ∃ g ∈ GG m m s s, g z = u * (z + 1) - 1 := by
    obtain ⟨k, -, rfl⟩ := hprim.eq_pow_of_pow_eq_one hu
    refine ⟨permA m s ^ k, (GG m m s s).pow_mem (permA_mem_GG m m s s) k, ?_⟩
    rw [Perm.coe_pow]
    change (diskRotation m leftCenter s)^[k] z = _
    rw [iterate_diskRotation_of_mem hz, iterate_rotation, leftCenter, sub_neg_eq_add]
    ring
  have hchart (z : ℂ) : F z ∈ leftDisk s ↔ z ∈ leftDisk r := by
    simp only [F, s, leftDisk, leftCenter, mem_closedBall, dist_eq_norm, sub_neg_eq_add,
      sub_add_cancel, Complex.norm_div, div_le_div_iff_of_pos_right (norm_pos_iff.2 ht)]
  have hF : Function.Injective F := by
    intro z w h
    exact add_right_cancel ((div_left_inj₀ ht).1 (sub_left_inj.1 h))
  have hA (z : ℂ) : F (rotation n leftCenter z) = q * (F z + 1) - 1 := by
    change (-1 + q * (z - -1) + 1) / t - 1 = q * ((z + 1) / t - 1 + 1) - 1
    rw [show -1 + q * (z - -1) + 1 = q * (z + 1) by ring, mul_div_assoc, sub_add_cancel]
  -- A right turn in the chart is a left rotation by the factor `-q` followed by negation.
  have hB (z : ℂ) : F (rotation n rightCenter z) = -((-q) * (F z + 1) - 1) := by
    change (1 + q * (z - 1) + 1) / t - 1 = -((-q) * ((z + 1) / t - 1 + 1) - 1)
    rw [show 1 + q * (z - 1) + 1 = q * (z + 1) + 2 * t by simp only [t]; ring,
      add_div, mul_div_assoc, mul_div_cancel_right₀ _ ht, sub_add_cancel]
    ring
  have : Finite (GG m m s s) := hf
  let C := Nat.card (GG m m s s)
  refine finite_GG_of_left_traps hn₀ (4 * C) fun p hp ↦ ?_
  let O := CriticalRadius.FoldedWalk.symmetrizedOrbit m s (F p)
  let S := leftDisk r ∩ F ⁻¹' O
  have hmap {g : Perm ℂ} (hg : g ∈ GG m m s s) {z : ℂ} (hz : z ∈ O) : g z ∈ O := by
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨a, ha, apply_mem_orbit hg hza⟩
  have hneg {z : ℂ} (hz : z ∈ O) : -z ∈ O :=
    CriticalRadius.FoldedWalk.neg_mem_symmetrizedOrbit hm₀ hz
  have hcard : O.encard ≤ (4 * C : ℕ) := by
    have hunion {U V : Set ℂ} {a b : ℕ∞} (hu : U.encard ≤ a) (hv : V.encard ≤ b) :
        (U ∪ V).encard ≤ a + b :=
      (encard_union_le U V).trans (add_le_add hu hv)
    have hbound (z : ℂ) : (orbit m m s s z).encard ≤ (C : ℕ∞) :=
      encard_orbit_le_card m m s s z
    simp only [O, CriticalRadius.FoldedWalk.symmetrizedOrbit, biUnion_insert, biUnion_singleton]
    exact (hunion (hbound _) (hunion (hbound _) (hunion (hbound _) (hbound _)))).trans
      (by push_cast; ring_nf; rfl)
  have hsize : S.encard ≤ (4 * C : ℕ) :=
    (encard_le_encard_of_injOn (f := F) (s := S) (fun _ hz ↦ hz.2) hF.injOn).trans hcard
  refine ⟨S, ⟨hp, mem_iUnion₂.2 ⟨F p, by simp, mem_orbit_self m m s s (F p)⟩⟩,
    inter_subset_left, hsize, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, ?_⟩
    · simpa only [leftDisk, mem_closedBall, dist_rotation] using hz.1
    · obtain ⟨g, hg, he⟩ := hperm hqm ((hchart z).2 hz.1)
      change F (rotation n leftCenter z) ∈ O
      rw [hA, ← he]
      exact hmap hg hz.2
  · intro z hz hb
    obtain ⟨g, hg, he⟩ := hperm hnegqm ((hchart z).2 hz.1)
    refine ⟨hb, ?_⟩
    change F (rotation n rightCenter z) ∈ O
    rw [hB, ← he]
    exact hneg (hmap hg hz.2)
  · intro z hz w hw hwz
    obtain ⟨g, hg, he⟩ := hperm hnegqm ((hchart w).2 hw)
    have hgw : g (F w) = -F z := by
      rw [← hwz, hB, neg_neg]
      exact he
    refine ⟨hw, ?_⟩
    change F w ∈ O
    have hinv : g⁻¹ (g (F w)) = F w := g.symm_apply_apply _
    simpa only [← hgw, hinv] using hmap ((GG m m s s).inv_mem hg) (hneg hz.2)

end TDCSG.Family

end
