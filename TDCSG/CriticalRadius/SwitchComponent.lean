/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SwitchDisk
public import TDCSG.CriticalRadius.SwitchPredicates
import Mathlib.Algebra.AlgebraicCard
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.ForMathlib.RecurrentWalk

/-!
# Heights in the full switch component

One walk visits every reachable switch vertex in every tail. At the original
closed radius, a finite set of heights for that walk would give a finite set
of heights for all frame shifts. This excludes independent arbitrarily short shifts.
-/

public section

open Complex Metric Polynomial Relation Set TDCSG.Family
open scoped Real

namespace TDCSG.CriticalRadius

open CosetWalk (DiskCenter)
open SwitchWalk (restrictedAdj)

variable {n : ℕ} {r : ℝ} {p c V : ℂ}

/-- The component of an active physical centre consists of algebraic pairs. -/
theorem countable_switch_component (hn : n ≠ 0) (hc : c ∈ DiskCenter) (p : ℂ) (r : ℝ) :
    {v | ReflTransGen (restrictedAdj n r p univ) (c, c) v}.Countable := by
  have hA := Algebraic.countable ℚ ℂ
  refine (hA.prod hA).mono fun v hv ↦ ?_
  have hv' : v.2 ∈ DiskCenter ∧ ReachableFrame n r p (1, v.2 - v.1) := by
    change ReflTransGen _ _ _ at hv
    induction hv with
    | refl => exact ⟨hc, by simp only [sub_self]; exact .one⟩
    | tail _ he ih =>
      exact ⟨he.2.1.2.2, ih.2.switch hn ih.1 he.2.1.2.2 he.1.2.1 he.2.1.2.1 he.2.2⟩
  have hd := isAlgebraic_of_mem_centers hv'.1
  refine ⟨?_, hd⟩
  change IsAlgebraic ℚ v.1
  simpa only [sub_sub_cancel] using hd.sub (hv'.2.isAlgebraic_snd hn)

/-- One normalized walk visits every vertex of the full switch component in every tail. -/
theorem exists_switch_walk_covering_component (hn : n ≠ 0) (hc : c ∈ DiskCenter)
    (hp : dist p c ≤ r) :
    ∃ v : ℕ → ℂ × ℂ, v 0 = (c, c) ∧ (∀ i, restrictedAdj n r p univ (v i) (v (i + 1))) ∧
      ∀ m : ℕ, ∀ w, ReflTransGen (restrictedAdj n r p univ) (c, c) w → ∃ i ≥ m, v i = w := by
  have : Std.Symm (restrictedAdj n r p univ) := SwitchWalk.restrictedAdj_symm _ _ _ _
  have hloop : restrictedAdj n r p univ (c, c) (c, c) :=
    ⟨⟨mem_univ _, hp, hc⟩, ⟨mem_univ _, hp, hc⟩, 0, by simp⟩
  exact exists_recurrent_walk hloop (countable_switch_component hn hc p r) (fun _ hw ↦ hw)

/-- Independent arbitrarily short shifts have infinitely many transverse heights
in every nonzero direction. -/
theorem infinite_frameShift_heights_of_hasSmallFrameBasis (hb : HasSmallFrameBasis n r p)
    (hV : V ≠ 0) : ((fun z : ℂ ↦ (z / V).im) '' {z | FrameShift n r p z}).Infinite := by
  intro hfin
  let D := (fun z : ℂ ↦ (z / V).im) '' {z | FrameShift n r p z} \ {0}
  have hD : IsClosed D := hfin.sdiff.isClosed
  let W := ((fun z : ℂ ↦ (z / V).im) ⁻¹' D)ᶜ
  have hW : IsOpen W := (hD.preimage (continuous_im.comp (continuous_id.div_const V))).isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 (by simp [W, D])
  have hshort (z : ℂ) (hz : FrameShift n r p z) (hsmall : ‖z‖ < ε) : (z / V).im = 0 := by
    by_contra h
    exact hball (by simpa using hsmall : z ∈ ball 0 ε) ⟨⟨z, hz, rfl⟩, h⟩
  obtain ⟨u, v, hu, hv, hsmall, hdet⟩ := hb ε hε
  have hu' := hshort u hu ((le_add_of_nonneg_right (norm_nonneg v)).trans_lt hsmall)
  have hv' := hshort v hv ((le_add_of_nonneg_left (norm_nonneg u)).trans_lt hsmall)
  -- The two shifts span the quarter-turn of V, whose transverse height is one.
  have he := congrArg (fun z : ℂ ↦ (z / V).im)
    (eq_smul_add_smul_of_determinant_ne_zero (z := I * V) hdet)
  simp [mul_div_cancel_right₀ _ hV, add_div, real_smul, mul_div_assoc, hu', hv'] at he

/-- A finite height set on a walk covering the full component gives a finite
height set for all frame shifts. -/
theorem finite_frameShift_heights_of_finite_switch_component_heights
    (hn : n ≠ 0) (hc : c ∈ DiskCenter) (hp : dist p c ≤ r) {v : ℕ → ℂ × ℂ}
    (hcover : ∀ w, ReflTransGen (restrictedAdj n r p univ) (c, c) w → ∃ i, v i = w)
    (hfin : (range fun i ↦ (((v i).1 - p) / V).im).Finite) :
    ((fun z : ℂ ↦ (z / V).im) '' {z | FrameShift n r p z}).Finite := by
  let U := nthRootsFinset n (1 : ℂ)
  let H := range fun i ↦ (((v i).1 - p) / V).im
  let F (t : ℂ × ℂ × ℝ) := (t.1 / t.2.1 / V).im - t.2.2
  let X := F '' (DiskCenter ×ˢ (U : Set ℂ) ×ˢ H)
  have hX : X.Finite := ((toFinite DiskCenter).prod (U.finite_toSet.prod hfin)).image _
  have hroot {u b : ℂ} (hf : ReachableFrame n r p (u, b)) : u ∈ U :=
    (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).mpr (hf.pow_fst_eq_one hn)
  -- For a frame sending a to d, its endpoint in the input coordinates is d / u - (a - p).
  have hcoord {u b : ℂ} (hf : ReachableFrame n r p (u, b)) : ((p + b / u) / V).im ∈ X := by
    obtain ⟨_, a, d, _, ha, hv, hpath⟩ := hf.exists_switch_vertex hc hp le_rfl
      (mem_univ _) (subset_univ _)
    obtain ⟨i, hi⟩ := hcover _ hpath
    have hheight : ((a - p) / V).im ∈ H := ⟨i, by simp only [hi]⟩
    refine ⟨(d, u, ((a - p) / V).im), ⟨hv.2.2, hroot hf, hheight⟩, ?_⟩
    have hu := ne_zero_of_mem_nthRootsFinset one_ne_zero (hroot hf)
    change u * a + b = d at ha
    change (d / u / V).im - ((a - p) / V).im = _
    rw [← sub_im, ← sub_div, ← ha, add_div, mul_div_cancel_left₀ _ hu,
      show a + b / u - (a - p) = p + b / u by abel]
  refine ((hX.prod hX).image fun z ↦ z.1 - z.2).subset ?_
  rintro _ ⟨z, ⟨u, b, hf, hg⟩, rfl⟩
  refine ⟨(_, _), ⟨hcoord hg, hcoord hf⟩, ?_⟩
  have hu := ne_zero_of_mem_nthRootsFinset one_ne_zero (hroot hf)
  dsimp only
  rw [← sub_im, ← sub_div, add_div, mul_div_cancel_left₀ _ hu, ← add_assoc, add_sub_cancel_left]

/-- At the closed radius itself, a single walk from the chosen disk returns
arbitrarily late to each visited vertex and has infinitely many heights in every
direction whenever the seed admits independent arbitrarily short shifts. -/
theorem exists_recurrent_switch_walk_of_hasSmallFrameBasis (hn : n ≠ 0) (hc : c ∈ DiskCenter)
    (hp : dist p c ≤ r) (hb : HasSmallFrameBasis n r p) :
    ∃ a d : ℕ → ℂ, a 0 = c ∧ d 0 = c ∧
      (∀ i, d i ∈ DiskCenter) ∧ (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = d (i + 1) - d i) ∧
      (∀ i m : ℕ, ∃ j ≥ m, a j = a i ∧ d j = d i) ∧
      ∀ V : ℂ, ‖V‖ = 1 → (range fun i ↦ ((a i - p) / V).im).Infinite := by
  obtain ⟨v, hv, he, hcover⟩ := exists_switch_walk_covering_component hn hc hp
  have hreach (i : ℕ) : ReflTransGen (restrictedAdj n r p univ) (c, c) (v i) := by
    induction i with
    | zero => rw [hv]
    | succ i ih => exact ih.tail (he i)
  refine ⟨fun i ↦ (v i).1, fun i ↦ (v i).2, congrArg Prod.fst hv, congrArg Prod.snd hv,
    fun i ↦ (he i).1.2.2, fun i ↦ (he i).1.2.1, fun i ↦ (he i).2.2, ?_, ?_⟩
  · intro i m
    obtain ⟨j, hj, hji⟩ := hcover m _ (hreach i)
    exact ⟨j, hj, congrArg Prod.fst hji, congrArg Prod.snd hji⟩
  · intro V hV hfin
    refine infinite_frameShift_heights_of_hasSmallFrameBasis hb
      (norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero))
      (finite_frameShift_heights_of_finite_switch_component_heights hn hc hp (v := v) ?_ hfin)
    intro w hw
    obtain ⟨i, _, hi⟩ := hcover 0 w hw
    exact ⟨i, hi⟩

/-- Independent small shifts force infinitely many switch heights at the same radius. -/
theorem hasInfiniteSwitchHeights_of_hasSmallFrameBasis (hn : n ≠ 0) (hc : c ∈ DiskCenter)
    (hp : dist p c ≤ r) (hb : HasSmallFrameBasis n r p) : HasInfiniteSwitchHeights n r p := by
  obtain ⟨a, d, ha, hd, hcenter, hactive, hstep, _, hheight⟩ :=
    exists_recurrent_switch_walk_of_hasSmallFrameBasis hn hc hp hb
  exact ⟨a, d, ha.trans hd.symm, hcenter, hactive, hstep, hheight⟩

end TDCSG.CriticalRadius
