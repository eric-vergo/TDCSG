/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SpinCosetWalk
import TDCSG.CriticalRadius.Nonempty
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.CriticalRadius.SeedThreshold
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.FrameReturn

/-!
# Detecting the full stable space with two-generator subgroups

A normalized ray covered by finitely many cosets of a two-generator subgroup forces
both generators into the stable space. Conversely every nonzero element of the
rotation field belongs to such a pair supporting a ray at a sufficiently large radius.
This characterizes full stable space just above a given radius by the ability to
support every subgroup admitting a ray at the same order.
-/

@[expose] public section

open Complex Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {p c₀ x y : ℂ}

/-- A normalized ray covered by cosets of the integer span of two vectors forces the
first vector into the stable space. The same holds for the second by symmetry. -/
theorem mem_stableShiftSpace_of_hasCosetSwitchRay_pair (hn : n ≠ 0)
    (h : HasCosetSwitchRay n r p c₀ (AddSubgroup.closure ({x, y} : Set ℂ))) :
    x ∈ stableShiftSpace n r p := by
  obtain ⟨v, w, d, ht, hv, hw, hd, hvH, hwH, hdH, -⟩ :=
    exists_frameTile_mem_stableShiftSpace hn (h.exists_small_frameShift_mem hn)
  let W := stableShiftSpace n r p
  by_contra hx
  have hzero (i : ℤ) (hi : i • x ∈ W) : i = 0 := by
    by_contra hi₀
    apply hx
    exact (W.smul_mem_iff (show (i : ℚ) ≠ 0 by exact_mod_cast hi₀)).mp
      (by rwa [Int.cast_smul_eq_zsmul])
  -- Eliminate the second generator from the displacement and any nonzero side.
  have hmul {u : ℂ} (hu : u ∈ W) (huH : u ∈ AddSubgroup.closure ({x, y} : Set ℂ))
      (hu₀ : u ≠ 0) : ∃ m : ℕ, 0 < m ∧ ∃ l : ℤ, m • d = l • u := by
    obtain ⟨i, j, he⟩ := AddSubgroup.mem_closure_pair.mp huH
    obtain ⟨k, l, he'⟩ := AddSubgroup.mem_closure_pair.mp hdH
    have hj : j ≠ 0 := by
      rintro rfl
      simp only [zero_zsmul, add_zero] at he
      have hi := hzero i (he.symm ▸ hu)
      exact hu₀ (by rw [← he, hi, zero_zsmul])
    have helim : j • d - l • u = (j * k - l * i) • x := by
      rw [← he, ← he']
      simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_mul]
      ring
    have hdet := hzero (j * k - l * i) (helim ▸
      W.sub_mem (W.toAddSubgroup.zsmul_mem hd j) (W.toAddSubgroup.zsmul_mem hu l))
    rw [hdet, zero_zsmul, sub_eq_zero] at helim
    obtain ⟨m, rfl | rfl⟩ := j.eq_nat_or_neg
    · exact ⟨m, Nat.pos_of_ne_zero (by rintro rfl; exact hj rfl), l,
        by simpa only [natCast_zsmul] using helim⟩
    · refine ⟨m, Nat.pos_of_ne_zero (by rintro rfl; exact hj (by simp)), -l, ?_⟩
      simpa only [neg_zsmul, natCast_zsmul, neg_neg] using congrArg Neg.neg helim
  have hor : v ≠ 0 ∨ w ≠ 0 := by
    by_contra! he
    obtain ⟨a, b, -, -, hd'⟩ := ht.exists_smul_add_smul
    exact ht.nat_smul_ne 1 one_pos 0 0 (by simp [hd', he.1, he.2])
  rcases hor with hv₀ | hw₀
  · obtain ⟨m, hm, l, he⟩ := hmul hv hvH hv₀
    exact ht.nat_smul_ne m hm l 0 (by simpa using he)
  · obtain ⟨m, hm, l, he⟩ := hmul hw hwH hw₀
    exact ht.nat_smul_ne m hm 0 l (by simpa using he)

private theorem exists_full_stableShiftSpace (hn : (infiniteRadii n).Nonempty) :
    ∃ r > 0, stableShiftSpace n r leftCenter = (cyclotomicField n).toSubalgebra.toSubmodule := by
  obtain ⟨s, hs⟩ := exists_infinite_orbit_of_nonempty hn leftCenter
  have hn₀ := order_ne_zero_of_nonempty hn
  have hs₀ := zero_lt_one.trans_le (one_le_of_mem_infiniteRadii (infinite_GG_of_infinite_orbit hs))
  refine ⟨s + 1, by linarith, stableShiftSpace_eq_cyclotomicField_of_mem_closure_frameEndpoints
    hn₀ hs (isPrimitiveRoot_factor hn₀) (subset_closure ?_) (lt_add_one s)⟩
  apply (mem_frameEndpoints_iff_reachableFrame hn₀).mpr
  simpa only [pow_one] using reachableFrame_rotation_pow (n := n) (c := leftCenter)
    (show leftCenter ∈ ({leftCenter, rightCenter} : Set ℂ) by simp) (mem_closedBall_self hs₀.le) 1

private theorem exists_small_mem_closure_pair {α : ℝ} (hα : Irrational α) (hx : x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ AddSubgroup.closure ({x, α • x} : Set ℂ), z ≠ 0 ∧ ‖z‖ < ε := by
  have hd : Dense (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa only [div_one] using hα)
  have hx' := norm_pos_iff.mpr hx
  obtain ⟨β, hβ, hpos, hlt⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr (div_pos hε hx'))
  refine ⟨β • x, ?_, smul_ne_zero hpos.ne' hx, ?_⟩
  · obtain ⟨i, j, rfl⟩ := AddSubgroup.mem_closure_pair.mp hβ
    apply AddSubgroup.mem_closure_pair.mpr
    exact ⟨j, i, by rw [add_smul, smul_assoc, smul_assoc, one_smul, add_comm]⟩
  · rw [norm_smul, Real.norm_of_nonneg hpos.le]
    exact (lt_div_iff₀ hx').mp hlt

/-- Every nonzero element of the rotation field occurs as a generator of a two-generator
subgroup admitting a coset ray. The other generator is an irrational real multiple. -/
theorem exists_hasCosetSwitchRay_pair_of_mem_cyclotomicField
    (hn : (infiniteRadii n).Nonempty) (hx : x ∈ cyclotomicField n) (hx₀ : x ≠ 0) :
    ∃ (y : ℂ) (s : ℝ) (q c₀ : ℂ), HasCosetSwitchRay n s q c₀
      (AddSubgroup.closure ({x, y} : Set ℂ)) := by
  have hφ : 2 < n.totient := by
    rcases infiniteRadii_nonempty_iff.mp hn with rfl | hn'
    · decide
    by_cases h : 13 ≤ n
    · exact lt_trans (by decide : 2 < 4) (four_lt_totient_iff.mpr (by omega))
    interval_cases n <;> decide
  let α := 2 * (Letter.factor n .a).re
  have hα : (α : ℂ) ∈ cyclotomicField n := by
    have hz : Letter.factor n .a ∈ cyclotomicField n :=
      IntermediateField.subset_adjoin _ _ (mem_singleton _)
    unfold α
    rw [← Complex.add_conj, ← Complex.inv_eq_conj (Letter.norm_factor n .a)]
    exact add_mem hz (inv_mem hz)
  obtain ⟨r, hr, hfull⟩ := exists_full_stableShiftSpace hn
  have hx' : x ∈ stableShiftSpace n r leftCenter := by rw [hfull]; exact hx
  have hy : α • x ∈ stableShiftSpace n r leftCenter := by
    rw [hfull, real_smul]
    exact (cyclotomicField n).mul_mem hα hx
  let c : CosetWalk.DiskCenter := ⟨leftCenter, by simp⟩
  have hc : dist leftCenter (c : ℂ) ≤ r + 1 := by simp [c]; linarith
  refine ⟨α • x, r + 1, leftCenter, ↑c,
    hasCosetSwitchRay_of_mem_stableShiftSpace (order_ne_zero_of_nonempty hn) (lt_add_one r)
      hc hx' hy hy (AddSubgroup.subset_closure (by simp)) (AddSubgroup.subset_closure (by simp))
      (AddSubgroup.subset_closure (by simp)) fun ε hε ↦ ?_⟩
  simpa only [insert_eq_of_mem (mem_singleton (α • x))] using
    exists_small_mem_closure_pair (irrational_two_mul_re_factor hφ) hx₀ hε

/-- For any order admitting an infinite orbit, full stable space above a radius is
equivalent to supporting all subgroups that admit a ray somewhere at that order. -/
theorem forall_gt_stableShiftSpace_eq_cyclotomicField_iff (hn : (infiniteRadii n).Nonempty) :
    (∀ t > r, stableShiftSpace n t p = (cyclotomicField n).toSubalgebra.toSubmodule) ↔
      ∀ H : AddSubgroup ℂ, (∃ (u : ℝ) (q c₀ : ℂ), HasCosetSwitchRay n u q c₀ H) →
        ∀ s > r, ∃ c : ℂ, HasCosetSwitchRay n s p c H := by
  have hn₀ := order_ne_zero_of_nonempty hn
  constructor
  · rintro hfull H ⟨u, q, c₀, h⟩ s hs
    obtain ⟨t, hrt, hts⟩ := exists_between hs
    exact h.exists_of_stableShiftSpace_le hn₀ hts
      (by rw [hfull t hrt]; exact stableShiftSpace_le_cyclotomicField hn₀)
  · intro hall t ht
    refine le_antisymm (stableShiftSpace_le_cyclotomicField hn₀) fun x hx ↦ ?_
    by_cases hx₀ : x = 0
    · rw [hx₀]; exact Submodule.zero_mem _
    obtain ⟨y, u, q, c₀, h⟩ := exists_hasCosetSwitchRay_pair_of_mem_cyclotomicField hn hx hx₀
    obtain ⟨c, hc⟩ := hall _ ⟨u, q, c₀, h⟩ t ht
    exact mem_stableShiftSpace_of_hasCosetSwitchRay_pair hn₀ hc

end TDCSG.CriticalRadius

end
