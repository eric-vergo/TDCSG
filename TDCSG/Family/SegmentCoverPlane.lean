/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SegmentCover
import TDCSG.Family.SegmentCoverScale

/-!
# Thin split cubes in a neighborhood of a segment

Inside a neighborhood where translation endpoints are dense, choose a short
difference whose multiple approximates the segment vector. Choose a second
short difference off that line, and a third one inside the resulting cone.
The arithmetic bound on algebraic integers excludes torsion. Repeated covers
stay inside a common closed neighborhood of the segment.
-/

@[expose] public section

open Complex Metric Set
open TDCSG.CriticalRadius
open scoped Pointwise

namespace TDCSG.Family

variable {E D U : Set ℂ} {p q v w d h : ℂ} {δ ε ρ : ℝ}

private theorem sub_mem_closure_sub (hp : p ∈ closure E) (hq : q ∈ closure E) :
    q - p ∈ closure (E - E) := by
  let f (z : ℂ × ℂ) := z.1 - z.2
  have hf : Continuous f := continuous_fst.sub continuous_snd
  have hsub : f '' (E ×ˢ E) ⊆ E - E := by
    rintro _ ⟨z, hz, rfl⟩
    exact sub_mem_sub hz.1 hz.2
  apply closure_mono hsub
  apply image_closure_subset_closure_image hf
  exact ⟨(q, p), by rw [closure_prod_eq]; exact ⟨hq, hp⟩, rfl⟩

/-- The difference set contains short steps whose multiples approximate the
segment vector to any prescribed accuracy. -/
private theorem exists_step_near_segment (hseg : segment ℝ p q ⊆ closure E)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ (N : ℕ) (h : ℂ), 0 < N ∧ h ∈ E - E ∧ ‖h‖ < ρ ∧ ‖N • h - (q - p)‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖q - p‖ / ρ)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN0 : 0 < N := Nat.cast_pos.mp hNpos
  let u := (1 / (N : ℝ)) • (q - p)
  have hu : p + u ∈ segment ℝ p q := by
    rw [segment_eq_image']
    exact ⟨1 / (N : ℝ), ⟨by positivity, (div_le_one hNpos).2 (Nat.one_le_cast.2 hN0)⟩, rfl⟩
  have huD : u ∈ closure (E - E) := by
    simpa only [add_sub_cancel_left] using sub_mem_closure_sub
      (hseg (left_mem_segment ℝ _ _)) (hseg hu)
  let V := {z : ℂ | ‖z‖ < ρ} ∩ {z : ℂ | ‖N • z - (q - p)‖ < ε}
  have hV : IsOpen V := by
    apply IsOpen.inter (isOpen_lt continuous_norm continuous_const)
    exact isOpen_lt (f := fun z : ℂ ↦ ‖N • z - (q - p)‖) (by fun_prop) continuous_const
  have huV : u ∈ V := by
    change ‖u‖ < ρ ∧ ‖N • u - (q - p)‖ < ε
    constructor
    · dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div,
        inv_mul_eq_div]
      exact (div_lt_iff₀ hNpos).2 (by rw [mul_comm]; exact (div_lt_iff₀ hρ).1 hN)
    · have he : N • u = q - p := by
        dsimp only [u]
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          mul_one_div_cancel hNpos.ne', one_smul]
      simpa only [he, sub_self, norm_zero] using hε
  obtain ⟨h, hh, hhD⟩ := mem_closure_iff_nhds.mp huD V (hV.mem_nhds huV)
  exact ⟨N, h, hN0, hhD, hh⟩

/-- Density near zero meets any open set containing a ray at arbitrarily short lengths. -/
private theorem exists_short_mem_of_ray (hD : ball (0 : ℂ) δ ⊆ closure D)
    (hδ : 0 < δ) (hε : 0 < ε) (hU : IsOpen U) (z : ℂ) (hz : ∀ t : ℝ, 0 < t → t • z ∈ U) :
    ∃ y ∈ D, ‖y‖ < ε ∧ y ∈ U := by
  let t := min δ ε / (‖z‖ + 1)
  have ht : 0 < t := by unfold t; positivity
  have hlt : ‖t • z‖ < min δ ε := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    calc
      t * ‖z‖ < t * (‖z‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) ht
      _ = min δ ε := div_mul_cancel₀ _ (by positivity)
  have hd := hD (mem_ball_zero_iff.2 (hlt.trans_le (min_le_left _ _)))
  have hmem := mem_ball_zero_iff.2 (hlt.trans_le (min_le_right _ _))
  obtain ⟨y, ⟨hy, hyU⟩, hyD⟩ := mem_closure_iff_nhds.1 hd _
    ((isOpen_ball.inter hU).mem_nhds ⟨hmem, hz t ht⟩)
  exact ⟨y, hyD, mem_ball_zero_iff.1 hy, hyU⟩

private theorem exists_short_nonparallel (hD : ball (0 : ℂ) δ ⊆ closure D)
    (hδ : 0 < δ) (hε : 0 < ε) (hv : v ≠ 0) :
    ∃ w ∈ D, ‖w‖ < ε ∧ determinant v w ≠ 0 := by
  have hU : IsOpen {z : ℂ | determinant v z ≠ 0} :=
    isOpen_ne_fun (by unfold determinant; fun_prop) continuous_const
  refine exists_short_mem_of_ray hD hδ hε hU (I * v) fun t ht ↦ ?_
  have hdet : determinant v (I * v) ≠ 0 := by
    rw [determinant_I_mul]
    exact mul_ne_zero (by norm_num) (fun h ↦ hv (normSq_eq_zero.1 h))
  change determinant v (t • (I * v)) ≠ 0
  have he := (determinant_smul_add_smul v (I * v) 0 t).2
  rw [zero_smul, zero_add] at he
  rw [he]
  exact mul_ne_zero ht.ne' hdet

private theorem exists_short_displacement (hD : ball (0 : ℂ) δ ⊆ closure D)
    (hi : ∀ z ∈ D, IsIntegral ℤ z) (hδ : 0 < δ) (hε : 0 < ε)
    (hv : IsIntegral ℤ v) (hw : IsIntegral ℤ w) (hdet : determinant v w ≠ 0) :
    ∃ d ∈ D, ‖d‖ < ε ∧
      (∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ d = a • v + b • w) ∧
      ∀ k : ℕ, 0 < k → ∀ i j : ℤ, k • d ≠ i • v + j • w := by
  obtain ⟨ρ, hρ, hbound⟩ := exists_integral_displacement_bound hv hw hdet
  let V := {z : ℂ | 0 < determinant z w / determinant v w} ∩
    {z : ℂ | 0 < determinant v z / determinant v w}
  have hV : IsOpen V := by
    apply IsOpen.inter
    · exact isOpen_lt (g := fun z : ℂ ↦ determinant z w / determinant v w)
        continuous_const (by unfold determinant; fun_prop)
    · exact isOpen_lt (g := fun z : ℂ ↦ determinant v z / determinant v w)
        continuous_const (by unfold determinant; fun_prop)
  have hray (t : ℝ) (ht : 0 < t) : t • (v + w) ∈ V := by
    obtain ⟨ha, hb⟩ := determinant_smul_add_smul v w t t
    simp only [V, mem_inter_iff, mem_ofPred_eq, smul_add, ha, hb,
      mul_div_cancel_right₀ _ hdet, ht, and_self]
  obtain ⟨d, hd, hlt, ha, hb⟩ :=
    exists_short_mem_of_ray hD hδ (lt_min hε hρ) hV _ hray
  change 0 < determinant d w / determinant v w at ha
  change 0 < determinant v d / determinant v w at hb
  have hd0 : d ≠ 0 := by
    intro he
    simp [he, determinant] at ha
  obtain ⟨a, b, ha', hb', he, -, hne⟩ := hbound d (hi d hd) hd0 (hlt.trans_le (min_le_right _ _))
  obtain ⟨hva, hvb⟩ := determinant_smul_add_smul v w a b
  rw [he, hva, mul_div_cancel_right₀ _ hdet] at ha
  rw [he, hvb, mul_div_cancel_right₀ _ hdet] at hb
  exact ⟨d, hd, hlt.trans_le (min_le_left _ _), ⟨a, b, ⟨ha.le, (abs_lt.1 ha').2.le⟩,
    ⟨hb.le, (abs_lt.1 hb').2.le⟩, he⟩, hne⟩

private theorem mem_cthickening_segment
    (hbound : ‖v - (q - p)‖ + ‖w‖ + ‖d‖ ≤ δ)
    (a b c : ℝ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) :
    p + a • v + b • w + c • d ∈ cthickening δ (segment ℝ p q) := by
  have hseg : p + a • (q - p) ∈ segment ℝ p q := by
    rw [segment_eq_image']
    exact ⟨a, ha, rfl⟩
  apply mem_cthickening_of_dist_le _ _ _ _ hseg
  rw [dist_eq_norm, show p + a • v + b • w + c • d - (p + a • (q - p)) =
    a • (v - (q - p)) + b • w + c • d by simp only [smul_sub]; abel]
  exact norm_add₃_le.trans ((add_le_add (add_le_add (norm_smul_le_of_unit_interval ha _)
    (norm_smul_le_of_unit_interval hb _)) (norm_smul_le_of_unit_interval hc _)).trans hbound)

/-- A segment in the interior of the closure of translation endpoints gives split
cubes of uniform length with both transverse displacements arbitrarily short. -/
theorem exists_thin_splitCube_of_segment_subset_interior_frameEndpoints
    {n : ℕ} {S r η : ℝ} {p q x : ℂ} (hn : n ≠ 0) (hr : S < r) (hpq : p ≠ q)
    (hsub : segment ℝ p q ⊆ interior (closure (frameEndpoints n S x 1))) (hη : 0 < η) :
    ∃ (M : ℕ) (a v w d : ℂ), dist p q / 4 ≤ ‖v‖ ∧ ‖w‖ + ‖d‖ < η ∧
      SplitCube n r M a v w d := by
  let E := frameEndpoints n S x 1
  have hseg : segment ℝ p q ⊆ closure E := hsub.trans interior_subset
  have hc : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hK⟩ := hc.exists_cthickening_subset_open isOpen_interior hsub
  let K := cthickening δ (segment ℝ p q)
  have hKE : K ⊆ closure E := hK.trans interior_subset
  have hD : ball (0 : ℂ) δ ⊆ closure (E - E) := by
    intro z hz
    have hp := left_mem_segment ℝ p q
    have hzK : p + z ∈ K := by
      apply mem_cthickening_of_dist_le _ _ _ _ hp
      rw [dist_eq_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.1 hz).le
    simpa only [add_sub_cancel_left] using sub_mem_closure_sub (hseg hp) (hKE hzK)
  have hi : ∀ z ∈ E - E, IsIntegral ℤ z := by
    intro z hz
    obtain ⟨c, hc, b, hb, rfl⟩ := Set.mem_sub.1 hz
    exact isIntegral_sub_of_mem_frameEndpoints hn hb hc
  have hcov : ∀ z ∈ E - E, ‖z‖ < r - S → ∃ M, HasWordCover n r M K z := by
    intro z hz hlt
    obtain ⟨c, hc', b, hb, rfl⟩ := Set.mem_sub.1 hz
    exact exists_hasWordCover_sub_of_mem_frameEndpoints norm_one hb hc' hlt hc.cthickening hKE
  have hL := dist_pos.mpr hpq
  have hgap := sub_pos.mpr hr
  let ε := min (min (δ / 4) (dist p q / 4)) (min (η / 2) (r - S))
  have hε : 0 < ε := by unfold ε; positivity
  have hεδ : ε ≤ δ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hεL : ε ≤ dist p q / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hεη : ε ≤ η / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεr : ε ≤ r - S := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨N, h, hN, hh, hhr, hv⟩ := exists_step_near_segment hseg hgap hε
  have hlong : dist p q / 4 ≤ ‖N • h‖ := by
    have hle := norm_sub_norm_le (q - p) (N • h)
    rw [norm_sub_rev (q - p), ← dist_eq_norm, dist_comm q p] at hle
    linarith only [hle, hv, hεL, hL]
  have hv0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity : 0 < dist p q / 4) hlong)
  obtain ⟨w, hw, hwε, hdet⟩ := exists_short_nonparallel hD hδ hε hv0
  obtain ⟨d, hd, hdε, hspan, hne⟩ := exists_short_displacement hD hi hδ hε
    ((hi h hh).nsmul N) (hi w hw) hdet
  obtain ⟨A, hA⟩ := hcov h hh hhr
  obtain ⟨B, hB⟩ := hcov w hw (hwε.trans_le hεr)
  obtain ⟨C, hC⟩ := hcov d hd (hdε.trans_le hεr)
  refine ⟨_, p, N • h, w, d, hlong, by linarith only [hwε, hdε, hεη],
    splitCube_of_repeated_cover hN hA hB hC ?_ hspan hne⟩
  exact mem_cthickening_segment (by linarith only [hv, hwε, hdε, hεδ, hδ])

/-- A segment surrounded by dense translation endpoints gives a split cube at
every larger radius with width at least a quarter of the segment length. -/
theorem exists_hasSplitCube_of_segment_subset_interior_frameEndpoints
    {n : ℕ} {S r : ℝ} {p q x : ℂ} (hn : n ≠ 0) (hr : S < r) (hpq : p ≠ q)
    (hsub : segment ℝ p q ⊆ interior (closure (frameEndpoints n S x 1))) :
    ∃ M, HasSplitCube n r M (dist p q / 4) := by
  obtain ⟨M, a, v, w, d, hv, -, hcube⟩ :=
    exists_thin_splitCube_of_segment_subset_interior_frameEndpoints hn hr hpq hsub one_pos
  exact ⟨M, a, v, w, d, hv.trans (le_add_of_nonneg_right (norm_nonneg _)), hcube⟩

end TDCSG.Family

end
