/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenLatticeHeight
public import TDCSG.CriticalRadius.SwitchWalk

import TDCSG.CriticalRadius.DenseGenerators

/-!
# An order-seven two-coset walk at radius `2√2`

The closed lens meets every integer level. Its crossing endpoints can be joined
through consecutive levels, so infinitely many vertices are reachable. The
resulting infinite switch walk uses a distinct coset for each physical center.
-/

@[expose] public section

open Complex Metric Relation Set
open scoped Real

namespace TDCSG.Seven

open CriticalRadius

namespace LatticeWalk

private theorem Step.finite_targets {R : ℝ} (u : ℂ × Bool) : {v | Step R u v}.Finite := by
  let dirs : Set ℂ := {1, directionA, directionB, directionC}
  let target (z : ℂ) : ℂ × Bool := (if u.2 then u.1 - z else u.1 + z, !u.2)
  have hfin : dirs.Finite := (((finite_singleton directionC).insert directionB).insert
    directionA).insert 1
  refine (hfin.image target).subset ?_
  intro v hv
  cases hv with
  | forward _ _ hdir =>
    exact ⟨_, hdir, by simp [target]⟩
  | reverse _ _ hdir =>
    exact ⟨_, hdir, by simp [target]⟩

private theorem exists_injective_step_walk {H : AddSubgroup ℂ} {height : H →+ ℤ}
    (hD : levelStep ∈ H) (hlattice : lattice ≤ H) (hone : height ⟨levelStep, hD⟩ = 1)
    (hker : ∀ z : H, height z = 0 ↔ (z : ℂ) ∈ lattice) :
    ∃ v : ℕ → ℂ × Bool, (v 0).2 = false ∧ Function.Injective v ∧
      (∀ i, Step (Real.sqrt 2) (v i) (v (i + 1))) ∧ ∀ i, levelOffset (v i) ∈ H := by
  choose y hy using fun k : ℕ ↦ exists_lens_translate (k • levelStep)
  let left (k : ℕ) : ℂ × Bool := (y k, false)
  have hyH (k : ℕ) : y k ∈ H := by
    simpa only [sub_add_cancel] using H.add_mem (hlattice (hy k).1) (H.nsmul_mem hD k)
  have hyheight (k : ℕ) : height ⟨y k, hyH k⟩ = k := by
    have hzero : height (⟨y k, hyH k⟩ - k • (⟨levelStep, hD⟩ : H)) = 0 :=
      (hker _).2 (hy k).1
    simpa only [map_sub, map_nsmul, hone, nsmul_eq_mul, mul_one, sub_eq_zero] using hzero
  have hleft : Function.Injective left := by
    intro i j hij
    have he : (⟨y i, hyH i⟩ : H) = ⟨y j, hyH j⟩ := Subtype.ext (congrArg Prod.fst hij)
    have hh := congrArg height he
    exact_mod_cast (hyheight i).symm.trans (hh.trans (hyheight j))
  have hreach (k : ℕ) : ReflTransGen (Step (Real.sqrt 2)) (left 0) (left k) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      have hlevel : y k + 1 - y (k + 1) - directionA ∈ lattice := by
        convert lattice.sub_mem (hy k).1 (hy (k + 1)).1 using 1
        rw [succ_nsmul, levelStep]
        abel
      have hcross : Step (Real.sqrt 2) (left k) (y k + 1, true) :=
        .forward (hy k).2.1 (hy k).2.2 (by simp)
      have hback := connect_crossings (hy k).2.2
        (by simpa only [add_sub_cancel_right] using (hy k).2.1) (hy (k + 1)).2.1
        (hy (k + 1)).2.2 hlevel
      exact (ih.tail hcross).trans hback
  have hinfinite : {v | ReflTransGen (Step (Real.sqrt 2)) (left 0) v}.Infinite :=
    (infinite_range_of_injective hleft).mono (range_subset_iff.mpr hreach)
  obtain ⟨v, hv₀, hvinj, hv⟩ := SwitchWalk.exists_injective_walk Step.finite_targets hinfinite
  have hoff {u : ℂ × Bool} (hu : ReflTransGen (Step (Real.sqrt 2)) (left 0) u) :
      levelOffset u ∈ H := by
    induction hu with
    | refl => simpa [levelOffset, left] using hyH 0
    | tail _ hs ih =>
      simpa only [sub_add_cancel] using H.add_mem (hs.levelOffset_sub_mem hlattice hD) ih
  have hvreach (i : ℕ) : ReflTransGen (Step (Real.sqrt 2)) (left 0) (v i) := by
    induction i with
    | zero => rw [hv₀]
    | succ i ih => exact ih.tail (hv i)
  exact ⟨v, by rw [hv₀], hvinj, hv, fun i ↦ hoff (hvreach i)⟩

private theorem direction_pow {z : ℂ}
    (hz : z ∈ ({1, directionA, directionB, directionC} : Set ℂ)) :
    ∃ j : ℕ, j ≤ 7 ∧ z = clockwiseRoot ^ j := by
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, (pow_zero _).symm⟩
  · exact ⟨1, by decide, (pow_one _).symm⟩
  · refine ⟨6, by decide, ?_⟩
    have hq : clockwiseRoot ≠ 0 := exp_ne_zero _
    have hpow : clockwiseRoot ^ 7 = 1 := exp_rotationAngle_pow_self (by decide)
    apply mul_right_cancel₀ hq
    rw [directionB, inv_mul_cancel₀ hq, ← pow_succ, hpow]
  · exact ⟨3, by decide, rfl⟩

private theorem rotate_double_sub {x y : ℂ}
    (hdir : y - x ∈ ({1, directionA, directionB, directionC} : Set ℂ)) :
    ∃ k : ℕ, clockwiseRoot ^ k * (2 * y - 2 * x) = 2 := by
  obtain ⟨j, hj, he⟩ := direction_pow hdir
  have hpow : clockwiseRoot ^ 7 = 1 := exp_rotationAngle_pow_self (by decide)
  refine ⟨7 - j, ?_⟩
  rw [← mul_sub, he, mul_left_comm, ← pow_add, Nat.sub_add_cancel hj, hpow, mul_one]

private def physicalCenter (b : Bool) : ℂ :=
  if b then rightCenter else leftCenter

private theorem physicalCenter_injective : Function.Injective physicalCenter := by
  intro b b' he
  cases b <;> cases b' <;> first | rfl | norm_num [physicalCenter, leftCenter, rightCenter] at he

private theorem Step.switch_equation {R : ℝ} {u v : ℂ × Bool} (h : Step R u v) :
    ∃ k : ℕ, clockwiseRoot ^ k * (2 * v.1 - 2 * u.1) =
      physicalCenter v.2 - physicalCenter u.2 := by
  cases h with
  | forward _ _ hdir =>
    obtain ⟨k, hk⟩ := rotate_double_sub hdir
    exact ⟨k, hk.trans (by norm_num [physicalCenter, leftCenter, rightCenter])⟩
  | reverse _ _ hdir =>
    obtain ⟨k, hk⟩ := rotate_double_sub hdir
    refine ⟨k, ?_⟩
    simp only [physicalCenter, Bool.false_eq_true, ite_false, ite_true]
    rw [← neg_sub, mul_neg, hk]
    norm_num [leftCenter, rightCenter]

end LatticeWalk

open LatticeWalk

/-- At radius `2√2` and phase zero, there is an infinite order-seven switch walk
using a distinct coset of a dense subgroup with a proper integer height on each side. -/
theorem exists_two_coset_walk_at_two_mul_sqrt_two :
    ∃ (a c : ℕ → ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ),
      Dense (H : Set ℂ) ∧
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      (2 : ℂ) ∉ H ∧ c 0 = leftCenter ∧ Function.Injective (fun i ↦ (a i, c i)) ∧
      (range a).Infinite ∧
      (∀ i, (c i = leftCenter ∧ a i ∈ H) ∨ (c i = rightCenter ∧ a i - 2 ∈ H)) ∧
      (∀ i, dist 0 (a i) ≤ 2 * Real.sqrt 2) ∧
      (∀ i, c (i + 1) ≠ c i) ∧
      ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i := by
  obtain ⟨H, height, hD, hdense, hproper, hlattice, hone, hker⟩ := exists_dense_lattice_height
  obtain ⟨v, hv₀, hvinj, hv, hmem⟩ := exists_injective_step_walk hD hlattice hone hker
  have hdouble {x : ℂ} (hx : x ∈ H) : 2 * x ∈ H := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using H.nsmul_mem hx 2
  have hvertical : verticalStep ∈ H := hlattice (mem_lattice.mpr ⟨1, 0, by simp⟩)
  have hB : 1 - directionB ∈ H := by
    convert H.sub_mem hD hvertical using 1
    unfold levelStep verticalStep
    abel
  have htwo : (2 : ℂ) ∉ H :=
    two_notMem_of_rotation_differences (n := 7) (by decide) hdense hproper (hdouble hD) (hdouble hB)
  let a (i : ℕ) := 2 * (v i).1
  let c (i : ℕ) := physicalCenter (v i).2
  have hinj : Function.Injective (fun i ↦ (a i, c i)) := by
    intro i j hij
    obtain ⟨ha, hc⟩ := Prod.mk.inj hij
    exact hvinj (Prod.ext (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) ha)
      (physicalCenter_injective hc))
  have hcoset (i : ℕ) : (c i = leftCenter ∧ a i ∈ H) ∨ (c i = rightCenter ∧ a i - 2 ∈ H) := by
    cases hs : (v i).2 with
    | false =>
      exact .inl ⟨by simp [c, physicalCenter, hs],
        hdouble (by simpa [levelOffset, hs] using hmem i)⟩
    | true =>
      have hleft : (v i).1 - 1 ∈ H := by
        convert H.sub_mem (hmem i) hD using 1
        simp [levelOffset, hs, levelStep]
      refine .inr ⟨by simp [c, physicalCenter, hs], ?_⟩
      rw [show a i - 2 = 2 * ((v i).1 - 1) by dsimp only [a]; ring]
      exact hdouble hleft
  have hswitch {u w : ℂ × Bool} (he : Step (Real.sqrt 2) u w) :
      physicalCenter w.2 ≠ physicalCenter u.2 := by
    cases he <;> norm_num [physicalCenter, leftCenter, rightCenter]
  refine ⟨a, c, H, height, hdense, hproper, htwo, by simp [c, hv₀, physicalCenter], hinj, ?_,
    hcoset, ?_, fun i ↦ hswitch (hv i), fun i ↦ (hv i).switch_equation⟩
  · intro ha
    apply infinite_range_of_injective hinj
    refine (ha.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, (hcoset i).elim (fun hl ↦ .inl hl.1) (fun hr ↦ .inr hr.1)⟩
  · intro i
    simpa only [a, dist_zero_left, norm_mul, norm_ofNat] using
      mul_le_mul_of_nonneg_left (hv i).norm_source (by norm_num : (0 : ℝ) ≤ 2)

end TDCSG.Seven
