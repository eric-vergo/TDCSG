/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.GoldenPairOrbit
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real

/-!
# Counting sites in fivefold crops

Disk area compares the size of a crop with the covering and separation
radii. For a photograph, separation is needed only within each affine class.
-/

public section

open Metric Set MeasureTheory

namespace TDCSG.Five.GoldenPair

open Label

variable {X S : Set ℂ} {t d p c : ℂ} {B L a : ℝ}

private theorem closedBall_area (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r ^ 2 * Real.pi := by
  simp [Measure.real, ENNReal.toReal_ofReal hr]

private theorem ball_area (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r ^ 2 * Real.pi := by
  simp [Measure.real, ENNReal.toReal_ofReal hr]

/-- A disk covered by finitely many equal disks has no more area than their sum. -/
theorem sq_le_ncard_mul_sq_of_cover (hX : X.Finite) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (h : ∀ y ∈ closedBall c L, ∃ x ∈ X, dist y x ≤ a) :
    L ^ 2 ≤ (X.ncard : ℝ) * a ^ 2 := by
  have hs : closedBall c L ⊆ ⋃ x ∈ hX.toFinset, closedBall x a := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := h y hy
    exact mem_biUnion (hX.mem_toFinset.mpr hx) (mem_closedBall.mpr hxy)
  have hf : volume (⋃ x ∈ hX.toFinset, closedBall x a) ≠ ⊤ :=
    (measure_biUnion_lt_top hX.toFinset.finite_toSet fun _ _ ↦ measure_closedBall_lt_top).ne
  have he := (measureReal_mono hs hf).trans
    (measureReal_biUnion_finset_le hX.toFinset fun x ↦ closedBall x a)
  rw [closedBall_area _ hL] at he
  simp only [closedBall_area _ ha, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at he
  rw [ncard_eq_toFinset_card _ hX]
  exact le_of_mul_le_mul_right he Real.pi_pos

private theorem finite_of_separated (ha : 0 < a) (hX : X ⊆ closedBall c L)
    (hd : X.Pairwise fun x y ↦ 2 * a ≤ dist x y) : X.Finite := by
  have hb := (isCompact_closedBall c L).totallyBounded.subset hX
  obtain ⟨s, hs, hf, hc⟩ := finite_approx_of_totallyBounded hb (2 * a) (by positivity)
  apply hf.subset
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc hx)
  have he : x = y := by
    by_contra h
    exact (hd hx (hs hy) h).not_gt (mem_ball.mp hxy)
  exact he ▸ hy

private theorem packing (ha : 0 < a) (hL : 0 ≤ L) (hX : X ⊆ closedBall c L)
    (hd : X.Pairwise fun x y ↦ 2 * a ≤ dist x y) :
    (X.ncard : ℝ) ≤ (1 + L / a) ^ 2 := by
  have hf := finite_of_separated ha hX hd
  have hs : (⋃ y ∈ hf.toFinset, ball y a) ⊆ closedBall c (L + a) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact mem_closedBall.mpr (by
      linarith [dist_triangle x y c, mem_ball.mp hxy,
        mem_closedBall.mp (hX (hf.mem_toFinset.mp hy))])
  have hb : PairwiseDisjoint (↑hf.toFinset : Set ℂ) (fun y ↦ ball y a) := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hxz := mem_ball.mp hz
    rw [dist_comm] at hxz
    exact (hd (hf.mem_toFinset.mp hx) (hf.mem_toFinset.mp hy) hne).not_gt (by
      linarith [dist_triangle x z y, mem_ball.mp hz'])
  have he := measureReal_mono (μ := volume) hs measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hb (fun _ _ ↦ measurableSet_ball),
    closedBall_area _ (add_nonneg hL ha.le)] at he
  simp only [ball_area _ ha.le, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at he
  have hv := le_of_mul_le_mul_right he Real.pi_pos
  rw [ncard_eq_toFinset_card _ hf, show 1 + L / a = (L + a) / a by field_simp; ring,
    div_pow, le_div_iff₀ (by positivity)]
  exact hv

private theorem witnessClass_separated (hB : 1 ≤ B) (i : Fin 5) :
    ({x : ℂ | ∃ n : Label, x = proj (step true i) * p + proj n ∧ ‖internal n‖ ≤ B}).Pairwise
      (fun x y ↦ 1 / (2 * B) ≤ dist x y) := by
  rintro x ⟨m, rfl, hm⟩ y ⟨n, rfl, hn⟩ hne
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
  have hp : proj (m - n) ≠ 0 := by simpa [map_sub, sub_eq_zero] using hne
  have hi : ‖internal (m - n)‖ ≤ 2 * B := by
    rw [internal_sub, two_mul]
    exact norm_sub_le_of_le hm hn
  apply (div_le_iff₀ (show 0 < 2 * B by positivity)).mpr
  exact (norm_product hp).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))

/-- A crop has at most five packing counts, even when different classes approach
one another arbitrarily closely. -/
theorem Witnesses.crop_count (hw : Witnesses X p B) (hB : 1 ≤ B) (hL : 0 ≤ L) (c : ℂ) :
    (X ∩ closedBall c L).Finite ∧
      ((X ∩ closedBall c L).ncard : ℝ) ≤ 5 * (1 + 4 * B * L) ^ 2 := by
  let C (i : Fin 5) := {x : ℂ | ∃ n : Label,
    x = proj (step true i) * p + proj n ∧ ‖internal n‖ ≤ B} ∩ closedBall c L
  have hsub : X ∩ closedBall c L ⊆ ⋃ i, C i := by
    rintro x ⟨hx, hxc⟩
    obtain ⟨i, n, hn, hi⟩ := hw.outer x hx
    exact mem_iUnion.mpr ⟨i, ⟨⟨n, hn, hi⟩, hxc⟩⟩
  let a := 1 / (4 * B)
  have ha : 0 < a := by dsimp [a]; positivity
  have hsep (i : Fin 5) : (C i).Pairwise (fun x y ↦ 2 * a ≤ dist x y) := by
    intro x hx y hy hne
    convert witnessClass_separated (p := p) hB i hx.1 hy.1 hne using 1
    unfold a
    ring
  have hf := finite_iUnion fun i ↦ finite_of_separated ha (c := c) (L := L)
    (show C i ⊆ closedBall c L from inter_subset_right) (hsep i)
  refine ⟨hf.subset hsub, ?_⟩
  have hcount (i : Fin 5) : ((C i).ncard : ℝ) ≤ (1 + 4 * B * L) ^ 2 := by
    have h := packing ha hL (c := c) (show C i ⊆ closedBall c L from inter_subset_right) (hsep i)
    convert h using 2
    dsimp [a]
    field_simp
  calc
    _ ≤ ((⋃ i, C i).ncard : ℝ) := by exact_mod_cast ncard_le_ncard hsub hf
    _ ≤ ∑ i : Fin 5, ((C i).ncard : ℝ) := by exact_mod_cast Set.ncard_iUnion_le_of_fintype C
    _ ≤ _ := by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcount i

/-- Separation of distinct vertices in a similarity of a four-window set. -/
theorem similarity_separated (hc : CommonWindow S) :
    ((fun x ↦ t + d * x) '' S).Pairwise (fun x y ↦ ‖d‖ / 4 ≤ dist x y) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  obtain ⟨_, h⟩ := hc.differences hy
  obtain ⟨b, hb, hi, -⟩ := h _ hx
  have hp : proj b ≠ 0 := by
    intro hz
    have hxy : x = y := sub_eq_zero.mp (hb.symm.trans hz)
    exact hne (by rw [hxy])
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, ← hb, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg d)
  simpa only [one_div] using (div_le_iff₀ (show (0 : ℝ) < 4 by norm_num)).mpr
    ((norm_product hp).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _)))

/-- A similarity of a four-window set has finite crops, with a packing bound
in terms of its edge length. -/
theorem similarity_crop_upper (hc : CommonWindow S) (hd : d ≠ 0) (hL : 0 ≤ L) (c : ℂ) :
    (((fun x ↦ t + d * x) '' S) ∩ closedBall c L).Finite ∧
      ((((fun x ↦ t + d * x) '' S) ∩ closedBall c L).ncard : ℝ) ≤ (1 + 8 * L / ‖d‖) ^ 2 := by
  have ha : 0 < ‖d‖ / 8 := by positivity
  have hsep := (similarity_separated (t := t) (d := d) hc).mono
    (inter_subset_left (t := closedBall c L))
  have hh : 2 * (‖d‖ / 8) = ‖d‖ / 4 := by ring
  rw [← hh] at hsep
  refine ⟨finite_of_separated ha inter_subset_right hsep, ?_⟩
  convert packing ha hL inter_subset_right hsep using 2
  ring

theorem similarity_cover (ht : RhombTiling S) (hd : d ≠ 0) (x : ℂ) :
    ∃ y ∈ (fun z ↦ t + d * z) '' S, dist x y ≤ ‖d‖ := by
  obtain ⟨y, hy, h⟩ := ht.cover ((x - t) / d)
  refine ⟨t + d * y, ⟨y, hy, rfl⟩, ?_⟩
  rw [dist_eq_norm, show x - (t + d * y) = d * ((x - t) / d - y) by
    rw [mul_sub, mul_div_cancel₀ _ hd]; ring, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [Real.goldenRatio_lt_two])

/-- Rhomb coverage gives a lower bound on the crop, using only covering vertices
inside the crop. -/
theorem similarity_crop_lower (ht : RhombTiling S) (hc : CommonWindow S)
    (hd : d ≠ 0) (hL : ‖d‖ ≤ L) (c : ℂ) :
    (L - ‖d‖) ^ 2 ≤ ((((fun x ↦ t + d * x) '' S) ∩ closedBall c L).ncard : ℝ) * ‖d‖ ^ 2 := by
  refine sq_le_ncard_mul_sq_of_cover (c := c)
    (similarity_crop_upper (t := t) hc hd ((norm_nonneg d).trans hL) c).1
    (sub_nonneg.mpr hL) (norm_nonneg d) ?_
  intro x hx
  obtain ⟨y, hy, hxy⟩ := similarity_cover (t := t) ht hd x
  exact ⟨y, ⟨hy, mem_closedBall.mpr (by
    rw [dist_comm] at hxy
    linarith [dist_triangle y x c, mem_closedBall.mp hx])⟩, hxy⟩

/-- The size of a subset of a union of finitely many bounded-size crops. -/
theorem ncard_le_mul_of_subset_biUnion {U : Set ℂ} {f : ℂ → Set ℂ} {M : ℝ}
    (hU : U.Finite) (hf : ∀ x ∈ U, (f x).Finite)
    (hM : ∀ x ∈ U, ((f x).ncard : ℝ) ≤ M) (hX : X ⊆ ⋃ x ∈ U, f x) :
    (X.ncard : ℝ) ≤ (U.ncard : ℝ) * M := by
  have hS : (⋃ x ∈ U, f x).Finite := hU.biUnion hf
  rw [ncard_eq_toFinset_card _ hU]
  calc
    _ ≤ ((⋃ x ∈ U, f x).ncard : ℝ) := by exact_mod_cast ncard_le_ncard hX hS
    _ ≤ ∑ x ∈ hU.toFinset, ((f x).ncard : ℝ) := by
      exact_mod_cast (by simpa only [Finite.mem_toFinset] using
        hU.toFinset.set_ncard_biUnion_le f)
    _ ≤ _ := by simpa using Finset.sum_le_sum fun x hx ↦ hM x (hU.mem_toFinset.mp hx)

end TDCSG.Five.GoldenPair

end
