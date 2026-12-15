/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarModelTransfer
public import TDCSG.Walls.Coset
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Singular and nonsingular fivefold samples

The radius-four chart from five contains two opposite extremal points.
For every radius above criticality there are also seeds avoiding threshold
contacts in all charts simultaneously.
-/

public section

open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.FiniteCut TDCSG.Walls.OrbitMeter
open scoped Topology

namespace TDCSG.Walls.StarModel

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r : ℝ} {x : ℂ} {i : Fin 5}

/-- A chart missing the threshold is repetitive. -/
theorem repetitive_of_no_contacts (hr : R < r) (hx : T x ≤ r)
    (h : ∀ a : Label, weight a = 0 → T (endpoint x i a) ≠ r) :
    IsRepetitive (sample x i r) := by
  apply (repetitive_iff_joint hr hx i).mpr
  exact fun ε hε ↦ ⟨0, by simpa, fun a ha he ↦ (h a ha he).elim⟩

/-- No level above the first radius contains a nonempty open set. -/
theorem dense_ne_threshold (hr : R < r) : Dense {z | T z ≠ r} := by
  change Dense {z | T z = r}ᶜ
  rw [← interior_eq_empty_iff_dense_compl]
  let U := interior {z | T z = r}
  have hf : U.Finite := by
    apply (finite_minima hr).subset
    intro x hx
    have he : T x = r := interior_subset hx
    refine ⟨he.ge, ?_⟩
    exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx)
      fun y hy ↦ (he.trans (show T y = r from hy).symm).le
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have ha := preperfect_iff_subset_derivedSet.mp
    (isOpen_interior (s := {z | T z = r})).preperfect hz
  exact Set.Infinite.of_accPt ha hf

/-- In arbitrarily small open seed regions, all five charts can avoid every
threshold equality at once, even if all integral labels are tested. -/
theorem dense_nonsingular (hr : R < r) : Dense {x | ∀ i a, T (endpoint x i a) ≠ r} := by
  let U (p : Fin 5 × Label) := {x | T (endpoint x p.1 p.2) ≠ r}
  have ho (p : Fin 5 × Label) : IsOpen (U p) := by
    apply isOpen_ne_fun (continuous_threshold.comp _) continuous_const
    unfold endpoint
    fun_prop
  have hd (p : Fin 5 × Label) : Dense (U p) := by
    have h : IsOpenMap (fun x ↦ endpoint x p.1 p.2) := by
      exact (isOpenMap_add_right _).comp ((isOpenMap_sub_right _).comp
        ((Homeomorph.mulLeft₀ _ (dir_ne_zero p.1)).isOpenMap.comp (isOpenMap_add_right _)))
    exact (dense_ne_threshold hr).preimage h
  exact (dense_iInter_of_isOpen ho hd).mono fun x hx i a ↦ mem_iInter.mp hx (i, a)

/-- At each radius above criticality a strict seed can have all charts repetitive. -/
theorem exists_repetitive (hr : R < r) :
    ∃ x, T x < r ∧ ∀ i, IsRepetitive (sample x i r) := by
  have h₀ : T 0 ≤ R := zero_mem_closedSublevel le_rfl
  obtain ⟨x, hx, he⟩ := (dense_nonsingular hr).inter_open_nonempty {x | T x < r}
    (isOpen_lt continuous_threshold continuous_const) ⟨0, h₀.trans_lt hr⟩
  exact ⟨x, hx, fun i ↦ repetitive_of_no_contacts hr (show T x < r from hx).le
    (fun a _ ↦ he i a)⟩

private theorem necklace_le_four : necklaceRadius 5 ≤ 4 := by
  rw [necklaceRadius_five]
  have h : Real.sqrt (4 - Real.sqrt 5) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · linarith [Real.sqrt_nonneg 5]
  linarith

theorem critical_lt_four : R < 4 :=
  criticalRadius_five_lt_necklaceRadius.trans_le necklace_le_four

/-- The right outer tip is an infinite seed exactly at radius four. -/
theorem threshold_five : T 5 = 4 := by
  apply le_antisymm
  · change (5 : ℂ) ∈ closedSublevel 4
    rw [(closedSublevel_eq_closedUnion_iff critical_lt_four.le).mpr necklace_le_four]
    right
    rw [rightDisk, mem_closedBall, dist_eq_norm, rightCenter, show (5 : ℂ) - 1 = 4 by norm_num]
    norm_num
  · have h := norm_le_add_one (y := 5) le_rfl
    norm_num at h
    linarith

/-- In any chart, this ordered internal pair at radius four identifies the two
physical tips. The starting point must be the right tip. -/
theorem tip_pair_iff (hx : T x ≤ 4) (i : Fin 5) {a : Label} (ha : weight a = 0) :
    internal a ∈ sample x i 4 ∧ internal a - internal cosetOffset ∈ sample x i 4 ↔
      endpoint x i a = 5 := by
  have hb : weight (a - cosetOffset) = 0 := by rw [map_sub, ha, weight_cosetOffset, sub_zero]
  have he : endpoint x i (a - cosetOffset) = endpoint x i a - 10 := by
    rw [endpoint, endpoint, map_sub, proj_cosetOffset]
    ring
  rw [← internal_sub, internal_mem_sample_iff critical_lt_four hx i ha,
    internal_mem_sample_iff critical_lt_four hx i hb, he]
  constructor
  · rintro ⟨hp, hm⟩
    let z := endpoint x i a
    have h₁ : ‖z‖ ≤ 5 := (norm_le_add_one hp).trans (by norm_num)
    have h₂ : ‖z - 5 - 5‖ ≤ 5 := by
      rw [show z - 5 - 5 = z - 10 by ring]
      exact (norm_le_add_one hm).trans (by norm_num)
    have h := parallelogram_law_with_norm ℝ (z - 5) 5
    norm_num at h
    by_contra hn
    have hn' : 0 < ‖z - 5‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    nlinarith [norm_nonneg z, norm_nonneg (z - 5 - 5)]
  · intro h
    rw [h, show (5 : ℂ) - 10 = -5 by norm_num, seedThreshold_neg]
    exact ⟨threshold_five.le, threshold_five.le⟩

/-- Even without any absence tests, the displayed pair occurs exactly once. -/
theorem unique_pair_four (t : ℂ) :
    t ∈ sample 5 0 4 ∧ t - internal cosetOffset ∈ sample 5 0 4 ↔ t = 0 := by
  have h₀ : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  constructor
  · rintro ⟨⟨a, ha, rfl, hm⟩, ht⟩
    have he := (tip_pair_iff threshold_five.le 0 ha).mp ⟨⟨a, ha, rfl, hm⟩, ht⟩
    rw [endpoint_zero_index, add_eq_left] at he
    exact (internal_eq_zero_iff_proj_eq_zero _).mpr ((mul_eq_zero.mp he).resolve_left (by norm_num))
  · rintro rfl
    simpa only [h₀] using
      (tip_pair_iff threshold_five.le 0 (a := 0) (map_zero _)).mpr (by simp)

/-- Any chart containing the right tip also contains the left tip, so no
joint strict perturbation is possible. -/
theorem not_joint_of_tip {a : Label} (ha : weight a = 0) (hp : endpoint x i a = 5) :
    ¬ Joint 4 x i := by
  intro hj
  obtain ⟨v, -, h⟩ := hj 1 zero_lt_one
  have hm : endpoint x i (a - cosetOffset) = -5 := by
    rw [endpoint, map_sub, proj_cosetOffset]
    unfold endpoint at hp
    linear_combination hp
  have h₁ := h a ha (by rw [hp, threshold_five])
  have h₂ := h (a - cosetOffset) (by rw [map_sub, ha, weight_cosetOffset, sub_zero])
    (by rw [hm, seedThreshold_neg, threshold_five])
  rw [hp] at h₁
  rw [hm] at h₂
  have ht := norm_sub_le (5 + v) (-5 + v)
  rw [show 5 + v - (-5 + v) = (10 : ℂ) by ring] at ht
  norm_num at ht
  linarith [norm_le_add_one (y := 5 + v) le_rfl, norm_le_add_one (y := -5 + v) le_rfl]

/-- The opposite-tip pair is forbidden in every repetitive chart at four. -/
theorem pair_forbidden_four (hx : T x ≤ 4) (hs : IsRepetitive (sample x i 4)) (t : ℂ) :
    ¬ (t ∈ sample x i 4 ∧ t - internal cosetOffset ∈ sample x i 4) := by
  rintro ⟨⟨a, ha, rfl, hm⟩, ht⟩
  exact not_joint_of_tip ha ((tip_pair_iff hx i ha).mp ⟨⟨a, ha, rfl, hm⟩, ht⟩)
    ((repetitive_iff_joint critical_lt_four hx i).mp hs)

theorem not_joint_four : ¬ Joint 4 5 0 :=
  not_joint_of_tip (a := 0) (map_zero _) (by simp)

/-- A concrete aperiodic Meyer chart that fails the exact repetition test. -/
theorem exceptional_four : T 5 ≤ 4 ∧ ¬ IsRepetitive (sample 5 0 4) :=
  ⟨threshold_five.le, fun h ↦
    not_joint_four ((repetitive_iff_joint critical_lt_four threshold_five.le 0).mp h)⟩

end TDCSG.Walls.StarModel
