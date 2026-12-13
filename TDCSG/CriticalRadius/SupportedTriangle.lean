/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SplitTriangle
public import TDCSG.CriticalRadius.PrunedSlices
import TDCSG.CriticalRadius.SliceWidthField

/-!
# Split triangles on the normalized width support

Split contacts of a parallel slice ray occur at its limiting boundary heights.
When a strict contact triangle is supported on two slices, both endpoints
of the wider slice are split contacts.
-/

public section

open Complex Filter Metric Set
open scoped Real Topology

namespace TDCSG.CriticalRadius

/-- A split contact of a ray on finitely many parallel slices lies at a boundary
height of that ray. -/
theorem sliceHeight_mem_boundarySliceHeights_of_mem_raySplitContacts
    {n : ℕ} {r : ℝ} {p V z : ℂ} {a c : ℕ → ℂ}
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (hz : z ∈ raySplitContacts n r p a c) :
    (-z / V).im ∈ boundarySliceHeights r p V a := by
  obtain ⟨hnorm, d, htail, _⟩ := hz
  intro ε hε
  rw [frequently_atTop]
  intro j
  let U : Set (ℂ × ℂ) := {w | r - ε < ‖w.1‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst.norm
  have hzU : (z, d) ∈ U := by simpa only [U, mem_ofPred_eq, hnorm, sub_lt_self_iff]
  have hmem := hU.closure_inter ⟨tail_mem_closure_slice_of_finite_range hf (htail j), hzU⟩
  obtain ⟨_, ⟨⟨i, hi, rfl⟩, hd⟩⟩ := closure_nonempty_iff.mp ⟨_, hmem⟩
  exact ⟨i, hi.1, hi.2, by simpa only [U, mem_ofPred_eq, dist_eq_norm] using hd⟩

/-- An injective real-linear map sends a strict contact triangle to one in the image. -/
theorem HasStrictContactTriangle.image {E : Set ℂ} (h : HasStrictContactTriangle E)
    (L : ℂ →ₗ[ℝ] ℂ) (hL : Function.Injective L) : HasStrictContactTriangle (L '' E) := by
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw, σ, τ, μ, hσ, hτ, hμ, hsum, hzero⟩ := h
  refine ⟨L u, mem_image_of_mem _ hu, L v, mem_image_of_mem _ hv, L w, mem_image_of_mem _ hw,
    hL.ne huv, hL.ne huw, hL.ne hvw, σ, τ, μ, hσ, hτ, hμ, hsum, ?_⟩
  simpa only [map_add, map_smul, map_zero] using congrArg L hzero

/-- For a strict triangle of circle points on two parallel slices, the points on
the wider slice include both its endpoints. -/
theorem endpoints_mem_of_strictContactTriangle_on_two_slices {r y t : ℝ} {E : Set ℂ}
    (hE : E ⊆ sphere 0 r) (hheight : ∀ z ∈ E, z.im = y ∨ z.im = t)
    (hyt : y * t < 0) (hlt : y ^ 2 < t ^ 2) (ht : t ^ 2 < r ^ 2)
    (htriangle : HasStrictContactTriangle E) :
    (⟨√(r ^ 2 - y ^ 2), y⟩ : ℂ) ∈ E ∧ (⟨-√(r ^ 2 - y ^ 2), y⟩ : ℂ) ∈ E := by
  let A := √(r ^ 2 - y ^ 2)
  let B := √(r ^ 2 - t ^ 2)
  have hA : 0 < A := Real.sqrt_pos.mpr (sub_pos.mpr (hlt.trans ht))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hA₂ : A ^ 2 = r ^ 2 - y ^ 2 := Real.sq_sqrt (sub_nonneg.mpr (hlt.trans ht).le)
  have hB₂ : B ^ 2 = r ^ 2 - t ^ 2 := Real.sq_sqrt (sub_nonneg.mpr ht.le)
  have hBA : B < A := (sq_lt_sq₀ hB hA.le).mp (by linarith)
  have hy₀ : y ≠ 0 := left_ne_zero_of_mul (ne_of_lt hyt)
  have hy₂ : 0 < y ^ 2 := sq_pos_of_ne_zero hy₀
  have hyt' : y ^ 2 < -(y * t) := by
    apply (sq_lt_sq₀ hy₂.le (neg_pos.mpr hyt).le).mp
    nlinarith only [mul_lt_mul_of_pos_left hlt hy₂]
  have hsep : y ^ 2 * B < A * -(y * t) := by
    calc
      y ^ 2 * B < y ^ 2 * A := mul_lt_mul_of_pos_left hBA hy₂
      _ = A * y ^ 2 := mul_comm _ _
      _ < A * -(y * t) := mul_lt_mul_of_pos_left hyt' hA
  have hend (s : ℝ) (hs : |s| = 1) : (⟨-s * A, y⟩ : ℂ) ∈ E := by
    by_contra hmiss
    have hss : s * s = 1 := by nlinarith only [congrArg (· ^ 2) hs, sq_abs s]
    let L : ℂ →ₗ[ℝ] ℝ := (s * y ^ 2) • reLm - (y * A) • imLm
    have hL (z : ℂ) : L z = y ^ 2 * (s * z.re) - y * A * z.im := by
      simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, reLm_coe, imLm_coe]
      ring
    have hbound {z : ℂ} (hz : z ∈ E) :
        0 ≤ L z ∧ (L z = 0 → z = (⟨s * A, y⟩ : ℂ)) := by
      have hn : ‖z‖ = r := by simpa only [mem_sphere, dist_zero_right] using hE hz
      have hz₂ : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
        rw [← hn, Complex.sq_norm, normSq_apply, sq, sq]
      rw [hL]
      rcases hheight z hz with hy | ht'
      · rw [hy] at hz₂ ⊢
        have habs : |s * z.re| = A := by
          rw [abs_mul, hs, one_mul]
          exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by linarith) |>.trans (abs_of_pos hA)
        have hre := ((abs_eq hA.le).mp habs).resolve_right fun he ↦ by
          apply hmiss
          have h := congrArg (s * ·) he
          rw [← mul_assoc, hss, one_mul] at h
          have heq : z = (⟨-s * A, y⟩ : ℂ) :=
            Complex.ext (by simpa only [mul_neg, neg_mul] using h) hy
          exact heq ▸ hz
        refine ⟨by rw [hre]; linarith, fun _ ↦ Complex.ext ?_ hy⟩
        have h := congrArg (s * ·) hre
        rwa [← mul_assoc, hss, one_mul] at h
      · rw [ht'] at hz₂ ⊢
        have habs : |s * z.re| = B := by
          rw [abs_mul, hs, one_mul]
          exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by linarith) |>.trans (abs_of_nonneg hB)
        have hre : -B ≤ s * z.re := by
          rw [← habs]
          exact neg_abs_le _
        have hpos : 0 < y ^ 2 * (s * z.re) - y * A * t := by
          nlinarith only [hsep, mul_le_mul_of_nonneg_left hre hy₂.le]
        exact ⟨hpos.le, fun he ↦ (hpos.ne' he).elim⟩
    obtain ⟨u, hu, v, hv, w, hw, huv, _, _, α, β, γ, hα, hβ, hγ, _, hzero⟩ := htriangle
    obtain ⟨hu₀, hu'⟩ := hbound hu
    obtain ⟨hv₀, hv'⟩ := hbound hv
    have hw₀ := (hbound hw).1
    have he := congrArg L hzero
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at he
    have huL : α * L u = 0 := by
      linarith only [he, mul_nonneg hα.le hu₀, mul_nonneg hβ.le hv₀, mul_nonneg hγ.le hw₀]
    have hvL : β * L v = 0 := by
      linarith only [he, mul_nonneg hα.le hu₀, mul_nonneg hβ.le hv₀, mul_nonneg hγ.le hw₀]
    exact huv ((hu' (mul_eq_zero.mp huL |>.resolve_left hα.ne')).trans
      (hv' (mul_eq_zero.mp hvL |>.resolve_left hβ.ne')).symm)
  exact ⟨by simpa only [neg_neg, one_mul] using hend (-1) (by simp),
    by simpa only [neg_mul, one_mul] using hend 1 (by simp)⟩

variable {n : ℕ} (hn : n ≠ 0) {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ}
  (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
  (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
  (hstep : ∀ i, ∃ k : ℕ,
    exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
  (hf : (range fun i ↦ ((a i - p) / V).im).Finite)

include hn hV hinf hcenter hactive hstep hf

/-- An infinite critical parallel slice walk at a transcendental radius gives a ray
with a strict split-contact triangle supported on the normalized width support. -/
theorem IsNormalizedWidthSupport.exists_strictContactTriangle_of_parallel_slices
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : Transcendental ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) :
    ∃ a' c' : ℕ → ℂ, IsSwitchRay n (criticalRadius n) p a' c' ∧
      (range fun i ↦ ((a' i - p) / V).im) ⊆ (range fun i ↦ ((a i - p) / V).im) ∧
      boundarySliceHeights (criticalRadius n) p V a' = ↑S ∧
      HasStrictContactTriangle
        {z ∈ raySplitContacts n (criticalRadius n) p a' c' | (-z / V).im ∈ S} := by
  obtain ⟨a', c', hray, _, hsub, hb⟩ :=
    IsNormalizedWidthSupport.exists_pruned_switch_ray_of_parallel_slices
      hn hV hinf hcenter hactive hstep hf hs htr j hY
  have hfinite := hf.subset hsub
  have hmem (z : ℂ) (hz : z ∈ raySplitContacts n (criticalRadius n) p a' c') :
      z ∈ {z ∈ raySplitContacts n (criticalRadius n) p a' c' | (-z / V).im ∈ S} := by
    refine ⟨hz, ?_⟩
    exact (Finset.mem_coe.mp (hb ▸
      sliceHeight_mem_boundarySliceHeights_of_mem_raySplitContacts hfinite hz))
  obtain ⟨u, hu, v, hv, w, hw, htriangle⟩ :=
    hray.exists_strictContactTriangle_of_parallel_slices hn hV hfinite htr
  exact ⟨a', c', hray, hsub, hb, u, hmem u hu, v, hmem v hv, w, hmem w hw, htriangle⟩

/-- If the normalized width support has exactly two heights, a pruned ray has both
split contacts at the wider slice. -/
theorem IsNormalizedWidthSupport.exists_splitEndpoints_of_card_eq_two_of_parallel_slices
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : Transcendental ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) (hcard : S.card = 2) :
    ∃ a' c' : ℕ → ℂ, IsSwitchRay n (criticalRadius n) p a' c' ∧
      (range fun i ↦ ((a' i - p) / V).im) ⊆ (range fun i ↦ ((a i - p) / V).im) ∧
      boundarySliceHeights (criticalRadius n) p V a' = ↑S ∧
      ∃ y t : ℝ, S = {y, t} ∧ y * t < 0 ∧ y ^ 2 < t ^ 2 ∧
        -(⟨√(criticalRadius n ^ 2 - y ^ 2), y⟩ : ℂ) * V ∈
          raySplitContacts n (criticalRadius n) p a' c' ∧
        -(⟨-√(criticalRadius n ^ 2 - y ^ 2), y⟩ : ℂ) * V ∈
          raySplitContacts n (criticalRadius n) p a' c' := by
  obtain ⟨⟨u, hu, hu₀⟩, ⟨v, hv, hv₀⟩⟩ :=
    IsNormalizedWidthSupport.both_signs_of_parallel_slices
      hn hV hinf hcenter hactive hstep hf hs htr j hY
  have huv : u ≠ v := (hv₀.trans hu₀).ne'
  have hS : S = {u, v} := by
    refine (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)) ?_).symm
    rw [hcard, Finset.card_pair huv]
  have hmul : u * v < 0 := mul_neg_of_pos_of_neg hu₀ hv₀
  have hsq : u ^ 2 ≠ v ^ 2 := by
    intro he
    have huv' := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left huv
    have hdiff : IsAlgebraic ℚ (v - u) := by
      simpa only [sub_sub_sub_cancel_right] using (hs.height v hv).sub (hs.height u hu)
    have heq : u = ((-1 / 2 : ℚ) : ℝ) * (v - u) := by
      push_cast
      linarith
    have huAlg : IsAlgebraic ℚ u := heq ▸
      (isAlgebraic_ratCast ℚ (-1 / 2 : ℚ)).mul hdiff
    have huDiff : IsAlgebraic ℚ (u - ((a j - p) / V).im) := by
      simpa only [sub_sub_sub_cancel_right] using (hs.height u hu).sub hY
    exact transcendental_of_isAlgebraic_sub_slice_height
      hn hV hinf hcenter hactive hstep hf j huDiff htr huAlg
  obtain ⟨y, t, he, hyt, hlt⟩ :
      ∃ y t : ℝ, S = {y, t} ∧ y * t < 0 ∧ y ^ 2 < t ^ 2 := by
    rcases hsq.lt_or_gt with h | h
    · exact ⟨u, v, hS, hmul, h⟩
    · exact ⟨v, u, hS.trans (Finset.pair_comm _ _), by rwa [mul_comm], h⟩
  obtain ⟨a', c', hray, hsub, hb, htriangle⟩ :=
    IsNormalizedWidthSupport.exists_strictContactTriangle_of_parallel_slices
      hn hV hinf hcenter hactive hstep hf hs htr j hY
  refine ⟨a', c', hray, hsub, hb, y, t, he, hyt, hlt, ?_⟩
  let E := {z ∈ raySplitContacts n (criticalRadius n) p a' c' | (-z / V).im ∈ S}
  let L : ℂ →ₗ[ℝ] ℂ := LinearMap.mulRight ℝ (-V⁻¹)
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hL (z : ℂ) : L z = -z / V := by
    simp only [L, LinearMap.mulRight_apply, mul_neg, neg_mul, div_eq_mul_inv]
  have hinj : Function.Injective L := fun z w h ↦
    neg_injective ((div_left_inj₀ hV₀).mp (by simpa only [hL] using h))
  have hE : L '' E ⊆ sphere 0 (criticalRadius n) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_sphere, dist_zero_right, hL, norm_div, norm_neg, hV, div_one]
    exact hz.1.1
  have hheight (z : ℂ) (hz : z ∈ L '' E) : z.im = y ∨ z.im = t := by
    obtain ⟨w, hw, rfl⟩ := hz
    simpa only [hL, he, Finset.mem_insert, Finset.mem_singleton] using hw.2
  have hendpoints := endpoints_mem_of_strictContactTriangle_on_two_slices hE hheight
    hyt hlt (hs.pos t (by simp [he])) (htriangle.image L hinj)
  have hpre {w : ℂ} (hw : w ∈ L '' E) :
      -w * V ∈ raySplitContacts n (criticalRadius n) p a' c' := by
    obtain ⟨z, hz, rfl⟩ := hw
    rw [hL, neg_div, neg_neg, div_mul_cancel₀ _ hV₀]
    exact hz.1
  exact ⟨hpre hendpoints.1, hpre hendpoints.2⟩

end TDCSG.CriticalRadius
