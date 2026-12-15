/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks of chart registration and occupied-anchor frequencies -/

open Filter Metric Set MeasureTheory
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel TDCSG.Walls.StarMeter
open TDCSG.Walls.ChartMargin TDCSG.Walls.PatchFrequency

namespace TDCSG.ChartPatchReview

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

/-- Two noisy observations of the opposite tips determine the signed shift. -/
theorem tip_registration (u : ℂ) {ε : ℝ} (hε : 20 * ε < Real.sqrt 5) :
    (∀ p ∈ ({0, -internal cosetOffset} : Set ℂ), ∃ q ∈ sample (-5) 0 4,
      dist p (q + u) ≤ ε) ↔ dist (-internal cosetOffset) u ≤ ε := by
  let A : Set ℂ := {0, -internal cosetOffset}
  have hy : T (-5) ≤ 4 := by rw [seedThreshold_neg, threshold_five]
  have h₀ : (0 : ℂ) ∈ A := mem_insert ..
  have hd : -internal cosetOffset ∈ A := mem_insert_of_mem _ (mem_singleton _)
  have hsrc : A ⊆ sample 5 0 4 := by
    obtain ⟨h, h'⟩ := (unique_pair_four 0).mpr rfl
    exact insert_subset h (singleton_subset_iff.mpr (by simpa using h'))
  have hrow := sample_eq_row critical_lt_four hy 0
  constructor
  · intro h
    rw [sample_eq_row critical_lt_four threshold_five.le] at hsrc
    rw [hrow] at h
    obtain ⟨l, ⟨-, hl, hsub⟩, -⟩ := unique_shift (by norm_num; exact hε) hsrc ⟨0, h₀⟩ h
    rw [← hrow] at hsub
    obtain ⟨q, hq, he⟩ := hsub h₀
    obtain ⟨w, hw, he'⟩ := hsub hd
    change q + internal l = 0 at he
    change w + internal l = -internal cosetOffset at he'
    have hw' : q - internal cosetOffset ∈ sample (-5) 0 4 := by
      rwa [show q - internal cosetOffset = w by linear_combination he - he']
    obtain ⟨a, ha, rfl, hm⟩ := hq
    have ht := (tip_pair_iff hy 0 ha).mp ⟨⟨a, ha, rfl, hm⟩, hw'⟩
    rw [endpoint_zero_index] at ht
    have heq : a = cosetOffset := by
      apply eq_of_weight_proj (ha.trans weight_cosetOffset.symm)
      rw [proj_cosetOffset]
      linear_combination ht / 2
    rw [heq] at he
    rwa [show internal l = -internal cosetOffset by linear_combination he] at hl
  · intro h p hp
    have ht := (tip_pair_iff hy 0 weight_cosetOffset).mpr (by
      rw [endpoint_zero_index, proj_cosetOffset]
      norm_num)
    rcases mem_insert_iff.mp hp with rfl | hp
    · refine ⟨_, ht.1, ?_⟩
      rwa [dist_eq_norm, zero_sub,
        show -(internal cosetOffset + u) = -internal cosetOffset - u by abel, ← dist_eq_norm]
    · rw [mem_singleton_iff.mp hp]
      exact ⟨_, ht.2, by simpa using h⟩

/-- A radius gap alone can force a missed site for every proposed shift. -/
theorem noisy_exclusion (a b : ℝ) (ha : R < a) :
    ∃ C ≥ (1 : ℝ), ∀ N ≥ C, ∀ r s : ℝ, s ∈ Icc a b → r ∈ Icc s b → C / N < r - s →
      ∀ x y : ℂ, T x ≤ r → T y ≤ s → ∀ (i : Fin 5) (z u : ℂ) (ε : ℝ),
        2 * (r + s + 2) * ε < Real.sqrt 5 →
        ∃ p ∈ sample x i r ∩ closedBall z N, ∀ q ∈ sample y 0 s, ε < dist p (q + u) := by
  obtain ⟨C, hC, h⟩ := noisy_chart_bound a b ha
  refine ⟨C, hC, fun N hN r s hs hr hgap x y hx hy i z u ε hε ↦ ?_⟩
  by_contra! hm
  obtain ⟨l, -, -, -, hl⟩ := h N hN r s hs hr x y hx hy i u z ε hε hm
  exact hgap.not_ge ((le_add_of_nonneg_right dist_nonneg).trans hl)

/-- The disk selects the anchor alone. Clipping both sites would destroy this hit. -/
theorem tip_crop :
    rate (sample 5 0 4) marker 0 0 = 1 ∧
      labelOccurrences marker (sample 5 0 4 ∩ closedBall 0 0) = ∅ ∧
      frequency 4 marker = 0 := by
  have h₀ := ((unique_pair_four 0).mpr rfl).1
  have he : sample 5 0 4 ∩ closedBall 0 0 = {0} := by
    rw [closedBall_zero, inter_singleton_of_mem h₀]
  refine ⟨?_, ?_, marker_frequency_four⟩
  · rw [rate, he, marker_occurrences_four, closedBall_zero, inter_self, ncard_singleton]
    norm_num
  · rw [he]
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hu, hv⟩ := mem_marker_occurrences.mp hu
    have hz : internal cosetOffset = 0 := by
      simpa [mem_singleton_iff.mp hu] using hv
    have hp := (internal_eq_zero_iff_proj_eq_zero _).mp hz
    norm_num [proj_cosetOffset] at hp

/-- Every sufficiently large crop has a positive denominator and singleton rate one. -/
theorem anchor_normalization (a : ℝ) (ha : R < a) :
    ∀ᶠ H : ℝ in atTop, ∀ r ≥ a, ∀ x, T x ≤ r → ∀ i z,
      0 < (sample x i r ∩ closedBall z H).ncard ∧ rate (sample x i r) {0} z H = 1 := by
  obtain ⟨C, -, h⟩ := occupied a ha
  filter_upwards [eventually_ge_atTop C] with H hH r hr x hx i z
  have hn := h H hH r hr (-endpoint x i 0) z
  rw [← sample_eq_row (ha.trans_le hr) hx i] at hn
  have hp := (ncard_pos (crop_finite hx i z H)).mpr hn
  refine ⟨hp, ?_⟩
  have hzero : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  have hs : labelOccurrences {0} (sample x i r) = sample x i r := by
    ext p
    simp [labelOccurrences, hzero]
  rw [rate, hs]
  exact div_self (Nat.cast_ne_zero.mpr hp.ne')

/-- Complementary tests in different charts have limiting fractions summing to one. -/
theorem vacancy_partition {r : ℝ} (hr : R < r) {b : Label} (hb : weight b = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ x y, T x ≤ r → T y ≤ r → ∀ i j z w,
      |rate (sample x i r) {0, b} z H +
        ((exactOccurrences {0} {b} (sample y j r) ∩ closedBall w H).ncard : ℝ) /
          (sample y j r ∩ closedBall w H).ncard - 1| < ε := by
  have hf : ({0, b} : Set Label).Finite := (finite_singleton _).insert _
  have h₀ : (0 : Label) ∈ ({0, b} : Set Label) := mem_insert ..
  have hw : ∀ a ∈ ({0, b} : Set Label), weight a = 0 := by simp [hb]
  have he : rejectedBody r {0} {b} = body r {0, b} := by
    simp [rejectedBody, Set.pair_comm]
  have hp := TDCSG.Physics.DiffuseWindow.area_pos hr
  have hm : volume.real (body r {0} \ rejectedBody r {0} {b}) /
      volume.real (closedSublevel r) = 1 - frequency r {0, b} := by
    rw [body_zero, he, measureReal_sdiff (body_subset_window h₀) isClosed_body.measurableSet
      (isCompact_closedSublevel r).measure_lt_top.ne, sub_div, div_self hp.ne', frequency]
  filter_upwards [uniform_patch_frequency hr hf h₀ hw (half_pos hε),
    uniform_exact_patch_frequency hr (finite_singleton 0) (finite_singleton b)
      (mem_singleton _) (by simp) (by simp [hb]) (half_pos hε)] with H h₁ h₂ x y hx hy i j z w
  obtain ⟨h₃, h₄⟩ := abs_lt.mp (h₁ x hx i z)
  have h := h₂ y hy j w
  rw [hm, abs_lt] at h
  exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A calibrated pair separates empirical rates for any fixed two distinct radii. -/
theorem support_gap {r s : ℝ} (hr : R < r) (hrs : r < s) :
    ∃ a : Label, weight a = 0 ∧ internal a ≠ 0 ∧ ∃ δ > (0 : ℝ),
      ∀ᶠ H : ℝ in atTop, ∀ x y, T x ≤ r → T y ≤ s → ∀ i j z w,
        rate (sample x i r) {0, a} z H + δ < rate (sample y j s) {0, a} w H := by
  obtain ⟨a, ha, hn, hz, hp⟩ := pair_frequency_separates hr hrs
  have hf : ({0, a} : Set Label).Finite := (finite_singleton _).insert _
  have h₀ : (0 : Label) ∈ ({0, a} : Set Label) := mem_insert ..
  have hw : ∀ b ∈ ({0, a} : Set Label), weight b = 0 := by simp [ha]
  have hδ : 0 < frequency s {0, a} / 3 := by positivity
  refine ⟨a, ha, mt (internal_eq_zero_iff_proj_eq_zero _).mp hn, _, hδ, ?_⟩
  filter_upwards [uniform_patch_frequency hr hf h₀ hw hδ,
    uniform_patch_frequency (hr.trans hrs) hf h₀ hw hδ] with H h₁ h₂ x y hx hy i j z w
  linarith [(abs_lt.mp (h₁ x hx i z)).2, (abs_lt.mp (h₂ y hy j w)).1]

/-- Even five identical registered crops need not determine marker support. -/
theorem hidden_support {N : ℝ} (hN : 1 ≤ N) :
    let s := 4 + 1 / (1000 * N ^ 2)
    T 0 ≤ s ∧ (∀ i, sample 0 i s ∩ closedBall 0 N = sample 0 i 4 ∩ closedBall 0 N) ∧
      frequency 4 marker = 0 ∧ 0 < frequency s marker := by
  let δ := 1 / (1000 * N ^ 2)
  have hN' := zero_lt_one.trans_le hN
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : 4 + δ ∈ Icc (4 + δ) (4 + 2 * δ) := ⟨le_rfl, by linarith⟩
  obtain ⟨ht, hs⟩ := five_crops hN 0 (by rw [norm_zero]; exact hd.le) _ hδ
  exact ⟨ht, hs, marker_frequency_four, marker_frequency_pos (lt_add_of_pos_right _ hd)⟩

/-- The paired readings admit a combined error of one sixteenth in the given units. -/
theorem calibrated_tips (u : ℂ) :
    (∀ p ∈ ({0, -5} : Set ℂ), ∃ q ∈ sample (-5) 0 4, dist p (q + u) ≤ 1 / 16) ↔
      dist (-5) u ≤ 1 / 16 := by
  have hi : internal cosetOffset = 5 := by
    have h := (internal_eq_zero_iff_proj_eq_zero (cosetOffset - (5 : ℕ) • basis 0)).mpr
      (by rw [map_sub, proj_cosetOffset, map_nsmul, proj_basis, dir_zero]; norm_num)
    rw [internal_sub, sub_eq_zero, internal_nsmul, internal_basis, dir_zero] at h
    simpa using h
  have he : 20 * (1 / 16) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  simpa only [hi] using tip_registration u he

/-- A strictly smaller placement gives an explicit lower bound on the limiting fraction. -/
theorem placement_lower_bound {r s : ℝ} (hr : R < r) {A : Set Label} (h₀ : 0 ∈ A)
    (hs : s ∈ placementRadii A) (hsr : s < r) :
    ((r - s) / (r + 1)) ^ 2 ≤ frequency r A := by
  obtain ⟨p, hp⟩ := hs
  have hsub : closedBall p (r - s) ⊆ body r A := by
    intro q hq a ha
    have h := (lipschitzWith_seedThreshold five_radii).dist_le_mul
      (q + 2 * proj a) (p + 2 * proj a)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_add_right] at h
    linarith only [(abs_le.mp h).2, hp a ha, mem_closedBall.mp hq]
  have hwin : closedSublevel r ⊆ closedBall 0 (r + 1) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    exact norm_le_add_one hz
  have hr₀ : 0 ≤ r := zero_le_one.trans ((one_le_criticalRadius five_radii).trans hr.le)
  have h₁ := measureReal_mono (μ := volume) hsub (isCompact_body h₀).measure_lt_top.ne
  have h₂ := measureReal_mono (μ := volume) hwin measure_closedBall_lt_top.ne
  rw [volumeReal_closedBall _ (sub_nonneg.mpr hsr.le)] at h₁
  rw [volumeReal_closedBall _ (by positivity)] at h₂
  rw [frequency, div_pow, ← mul_div_mul_right _ _ Real.pi_ne_zero]
  exact div_le_div₀ measureReal_nonneg h₁ (TDCSG.Physics.DiffuseWindow.area_pos hr) h₂

end TDCSG.ChartPatchReview

#print axioms TDCSG.ChartPatchReview.tip_registration
#print axioms TDCSG.ChartPatchReview.noisy_exclusion
#print axioms TDCSG.ChartPatchReview.tip_crop
#print axioms TDCSG.ChartPatchReview.anchor_normalization
#print axioms TDCSG.ChartPatchReview.vacancy_partition
#print axioms TDCSG.ChartPatchReview.support_gap
#print axioms TDCSG.ChartPatchReview.hidden_support
#print axioms TDCSG.ChartPatchReview.calibrated_tips
#print axioms TDCSG.ChartPatchReview.placement_lower_bound

#print axioms TDCSG.Walls.ChartMargin.finite_distances
#print axioms TDCSG.Walls.ChartMargin.exists_patch
#print axioms TDCSG.Walls.ChartMargin.exists_margin
#print axioms TDCSG.Walls.ChartMargin.exists_label
#print axioms TDCSG.Walls.ChartMargin.row_bound
#print axioms TDCSG.Walls.ChartMargin.occupied
#print axioms TDCSG.Walls.ChartMargin.chart_bound
#print axioms TDCSG.Walls.ChartMargin.alignment_iff
#print axioms TDCSG.Walls.ChartMargin.unique_shift
#print axioms TDCSG.Walls.ChartMargin.noisy_chart_bound
#print axioms TDCSG.Walls.ChartMargin.five_crops
#print axioms TDCSG.Walls.PatchFrequency.uniform_patch_frequency
#print axioms TDCSG.Walls.PatchFrequency.uniform_exact_patch_frequency
#print axioms TDCSG.Walls.PatchFrequency.frequency_pos_iff
#print axioms TDCSG.Walls.PatchFrequency.pair_frequency_separates
