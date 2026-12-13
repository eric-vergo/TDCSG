/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MinimalDichotomy
import TDCSG.Family.SegmentCrossing
import TDCSG.Family.SegmentLine
import TDCSG.Family.StrictInterior

/-!
# Approaching a contact from inside its disk

A finite strict orbit with a unique algebraic contact is approached by a dense strict
orbit inside the contact disk. At an infinite strict orbit in a line-covered minimal
set, a segment extends in both directions. At a transcendental critical radius this
segment cannot be tangent to a circle with algebraic center.
-/

public section

open Complex Filter Metric Set TDCSG.Family
open scoped Real Topology

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r : ℝ} {K : Set ℂ} {z c : ℂ}

/-- Near a finite strict orbit, uniqueness of the algebraic contact forces a dense
strict orbit into the open disk, apart from a finite set on its boundary. -/
theorem IsMinimalStrictSet.mem_closure_inter_ball_of_finite_strictOrbit
    (hK : IsMinimalStrictSet n r K) (hz : z ∈ K) (hfin : (strictOrbit n r z).Finite)
    (hc : IsAlgebraic ℚ c) (he : dist z c = r)
    (huniq : {a : ℂ | IsAlgebraic ℚ a ∧ dist z a = r}.Subsingleton) :
    z ∈ closure (K ∩ ball c r) := by
  obtain ⟨x, hx, hinf⟩ := hK.exists_infinite
  obtain ⟨ε, hε, hnear⟩ := exists_pos_algebraic_contact_of_finite_strictOrbit hK.order_ne_zero hfin
  let B := strictOrbit n r x ∩ sphere c r
  have hB : B.Finite := (finite_orbit_inter_sphere n r x c r).subset
    (fun _ hy ↦ ⟨strictOrbit_subset_orbit n r x hy.1, hy.2⟩)
  have hzB : z ∉ B := fun h ↦ hinf ((strictOrbit_eq_of_mem h.1) ▸ hfin)
  have hopen : IsOpen (ball z ε ∩ Bᶜ) := isOpen_ball.inter hB.isClosed.isOpen_compl
  have hz' : z ∈ closure (strictOrbit n r x) := (hK.dense x hx hinf).symm ▸ hz
  refine closure_mono ?_ (hopen.inter_closure ⟨⟨mem_ball_self hε, hzB⟩, hz'⟩)
  rintro y ⟨⟨hy, hyB⟩, hyx⟩
  have hyK := hK.invariant _ hx hyx
  obtain ⟨a, ha, hza, hya⟩ := hnear y hy (hK.infinite _ hyK)
  obtain rfl : a = c := huniq ⟨ha, hza⟩ ⟨hc, he⟩
  exact ⟨hyK, mem_ball.mpr (hya.lt_of_ne fun h ↦ hyB ⟨hyx, mem_sphere.mpr h⟩)⟩

private theorem exists_direction_of_mem_openSegment {x y V : ℂ}
    (hV : ‖V‖ = 1) (hV' : IsAlgebraic ℚ V) (hxy : x ≠ y)
    (hpar : ((y - x) / V).im = 0) (hz : z ∈ openSegment ℝ x y) (hseg : segment ℝ x y ⊆ K) :
    ∃ U : ℂ, ‖U‖ = 1 ∧ IsAlgebraic ℚ U ∧ ∀ᶠ t : ℝ in 𝓝 0, z + t • U ∈ K := by
  let d := ((y - x) / V).re
  have hd : d • V = y - x := by
    have he : (d : ℂ) = (y - x) / V := by simpa [hpar] using re_add_im ((y - x) / V)
    rw [real_smul, he, div_mul_cancel₀ _ (norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero))]
  have hd₀ : d ≠ 0 := fun h ↦ hxy.symm (sub_eq_zero.mp (by rw [← hd, h, zero_smul]))
  rw [openSegment_eq_image'] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  have ht : Tendsto (fun t : ℝ ↦ s + t / d) (𝓝 0) (𝓝 s) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ⟨V, hV, hV', ?_⟩
  filter_upwards [ht.eventually (isOpen_Ioo.eventually_mem hs)] with t h
  apply hseg
  rw [segment_eq_image']
  refine ⟨s + t / d, Ioo_subset_Icc_self h, ?_⟩
  dsimp only
  rw [← hd, add_smul, smul_smul (t / d), div_mul_cancel₀ _ hd₀, add_assoc]

/-- Every infinite strict orbit on a finite line cover lies locally on a segment
through the orbit point in an algebraic unit direction. -/
theorem IsMinimalStrictSet.exists_algebraic_direction_of_infinite_strictOrbit
    (hK : IsMinimalStrictSet n (criticalRadius n) K) (hline : CoveredByLines K)
    (hz : z ∈ K) (hinf : (strictOrbit n (criticalRadius n) z).Infinite) :
    ∃ U : ℂ, ‖U‖ = 1 ∧ IsAlgebraic ℚ U ∧ ∀ᶠ t : ℝ in 𝓝 0, z + t • U ∈ K := by
  have hn := hK.order_ne_zero
  obtain ⟨T, hT⟩ := hK.exists_segmentUnion_of_coveredByLines hline
  obtain ⟨y, hy, hne⟩ := hinf.exists_notMem_finite
    ((T.finite_toSet.image Prod.fst).union (T.finite_toSet.image Prod.snd))
  obtain ⟨e, he, hye⟩ := mem_iUnion₂.mp (hT.subset (hK.invariant z hz hy))
  have hleft : e.1 ≠ y := fun h ↦ hne (.inl ⟨e, he, h⟩)
  have hright : e.2 ≠ y := fun h ↦ hne (.inr ⟨e, he, h⟩)
  have he' : e.1 ≠ e.2 := by
    intro h
    rw [← h, segment_same] at hye
    exact hleft (mem_singleton_iff.mp hye).symm
  have hseg : segment ℝ e.1 e.2 ⊆ K := fun _ h ↦ hT.symm.subset (mem_iUnion₂.mpr ⟨e, he, h⟩)
  obtain ⟨p, hp, -, hbase⟩ := hK.exists_not_hasSmallFrameBasis_of_coveredByLines hline
  obtain ⟨V, δ, hV, hδ, hdir⟩ :=
    exists_direction_of_not_hasSmallFrameBasis hn (hK.infinite _ hp) hbase
  have hVa := (isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height
    (hK.infinite _ hp) hV hδ hdir).1
  obtain ⟨α, hα, -, hpar⟩ := exists_frame_direction_of_segment hn hδ hdir
    (hseg.trans (hK.subset_closure_orbit hp))
  let L := {w : ℂ | ∃ U : ℂ, ‖U‖ = 1 ∧ IsAlgebraic ℚ U ∧ ∀ᶠ t : ℝ in 𝓝 0, w + t • U ∈ K}
  have hyL : y ∈ L := exists_direction_of_mem_openSegment
    (by rw [norm_mul, norm_eq_one_of_pow_eq_one hα hn, hV, one_mul])
    ((isAlgebraic_of_pow_eq_one hn hα).mul hVa) he' hpar
    (mem_openSegment_of_ne_left_right hleft hright hye) hseg
  refine strictOrbit_subset_of_rotation hn ?_ hyL (mem_strictOrbit_comm.mp hy)
  rintro w ⟨U, hU, hUa, hnear⟩ c hc hw
  let β := exp (-(2 * π * I / n))
  refine ⟨β * U, by rw [norm_mul, hU, mul_one]; exact norm_exp_rotationAngle n,
    (isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)).mul hUa, ?_⟩
  have ht : Tendsto (fun t : ℝ ↦ w + t • U) (𝓝 0) (𝓝 w) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hnear, ht.eventually (isOpen_ball.eventually_mem hw)] with t hK' ht'
  rw [show rotation n c w + t • (β * U) = rotation n c (w + t • U) by
    simp only [rotation, real_smul, β]; ring]
  exact hK.invariant _ hK' (rotation_mem_strictOrbit_of_mem_ball hc ht')

/-- At a transcendental critical radius, every contact with an algebraic center
at a point of infinite strict orbit is approached within the disk. -/
theorem IsMinimalStrictSet.mem_closure_inter_ball_of_infinite_strictOrbit
    (hK : IsMinimalStrictSet n (criticalRadius n) K) (hline : CoveredByLines K)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (hz : z ∈ K)
    (hinf : (strictOrbit n (criticalRadius n) z).Infinite)
    (hc : IsAlgebraic ℚ c) (he : dist z c = criticalRadius n) :
    z ∈ closure (K ∩ ball c (criticalRadius n)) := by
  obtain ⟨U, hU, hUa, hnear⟩ := hK.exists_algebraic_direction_of_infinite_strictOrbit hline hz hinf
  let w := (z - c) / U
  have he' : ‖z - c‖ = criticalRadius n := (dist_eq_norm _ _).symm.trans he
  have hw : ‖w‖ = criticalRadius n := by simp only [w, norm_div, hU, div_one, he']
  have hcoord : ((w.re : ℂ) + (w.im : ℂ) * I) * U = z - c := by
    rw [re_add_im]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mp (hU.trans_ne one_ne_zero))
  have htrans : |w.im| < criticalRadius n := by
    refine ((abs_im_le_norm w).trans_eq hw).lt_of_ne fun h ↦ ?_
    have hre := abs_im_eq_norm.mp (h.trans hw.symm)
    rw [hre, ofReal_zero, zero_add] at hcoord
    have hIa := (isAlgebraic_of_pow_eq_one (n := 4) (by decide) I_pow_four).mul hUa
    rcases (abs_eq (he ▸ dist_nonneg)).mp h with hpos | hneg
    · rw [hpos] at hcoord
      exact htr (hK.isAlgebraic_criticalRadius_of_coveredByLines_of_affine_point hline hz hIa
        (by rw [show z - (criticalRadius n : ℂ) * (I * U) = c by linear_combination -hcoord]
            exact hc))
    · rw [hneg, ofReal_neg] at hcoord
      exact htr (hK.isAlgebraic_criticalRadius_of_coveredByLines_of_affine_point hline hz hIa.neg
        (by rw [show z - (criticalRadius n : ℂ) * -(I * U) = c by linear_combination -hcoord]
            exact hc))
  let y := (w.im : ℂ) * I * U
  have hy : ‖y‖ < criticalRadius n := by
    simpa only [y, norm_mul, hU, norm_I, mul_one, norm_real, Real.norm_eq_abs] using htrans
  have hne : z - c ≠ y := fun h ↦ hy.ne ((congrArg norm h).symm.trans he')
  have ht : Tendsto (fun t : ℝ ↦ t * -w.re) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have hcont : Tendsto (fun s : ℝ ↦ z + s • U) (𝓝 0) (𝓝 z) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine mem_closure_of_tendsto (hcont.comp ht) ?_
  filter_upwards [ht.eventually hnear, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t hmem h
  refine ⟨hmem, mem_ball.mpr ?_⟩
  change dist (z + (t * -w.re) • U) c < _
  rw [dist_eq_norm, show z + (t * -w.re) • U - c = (1 - t) • (z - c) + t • y by
    simp only [real_smul, ofReal_mul, ofReal_neg, ofReal_sub, ofReal_one, y]
    linear_combination -(t : ℂ) * hcoord]
  exact norm_combo_lt_of_ne he'.le hy.le hne (sub_pos.mpr h.2) h.1 (sub_add_cancel _ _)

/-- A unique algebraic contact on a line-covered minimal strict set at a transcendental
critical radius can be approached in the set from inside the contact disk. -/
theorem IsMinimalStrictSet.mem_closure_inter_ball_of_unique_contact
    (hK : IsMinimalStrictSet n (criticalRadius n) K) (hline : CoveredByLines K)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (hz : z ∈ K) (hc : IsAlgebraic ℚ c)
    (he : dist z c = criticalRadius n)
    (huniq : {a : ℂ | IsAlgebraic ℚ a ∧ dist z a = criticalRadius n}.Subsingleton) :
    z ∈ closure (K ∩ ball c (criticalRadius n)) := by
  rcases (strictOrbit n (criticalRadius n) z).finite_or_infinite with hfin | hinf
  · exact hK.mem_closure_inter_ball_of_finite_strictOrbit hz hfin hc he huniq
  · exact hK.mem_closure_inter_ball_of_infinite_strictOrbit hline htr hz hinf hc he

end TDCSG.CriticalRadius

end
