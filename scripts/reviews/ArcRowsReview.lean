/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Independent controls for fivefold rows and summable mixtures
-/

open Filter Set Metric TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel TDCSG.Walls.ArcTomography
open scoped Real Topology

namespace TDCSG.Walls.ArcRowsReview

universe v

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

/-- Erasing just the mismatch can hide a larger radius even when the common
observations have bounded gaps. -/
theorem hidden_radius {s q : ℝ} (hs : R < s) (hsq : s < q) :
    ∃ E : Set ℂ, RelativelyDense E ∧ RelativelyDense (row s 0 \ E) ∧
      row s 0 \ E = row q 0 \ E := by
  have hsub : row s 0 ⊆ row q 0 := by
    rintro _ ⟨a, ha, rfl, ht⟩
    exact ⟨a, ha, rfl, (show T _ ≤ s from ht).trans hsq.le⟩
  have hd : RelativelyDense (row s 0) := by
    have h₀ : T 0 ≤ R := OrbitMeter.zero_mem_closedSublevel le_rfl
    simpa [sample_eq_row hs (h₀.trans hs.le)] using
      relativelyDense_sample hs (h₀.trans hs.le) 0
  refine ⟨row q 0 \ row s 0, relativelyDense_sdiff hs hsq.le
    (fun h ↦ hsq.ne' (Prod.mk.inj h).1), hd.mono ?_, ?_⟩
  · exact fun _ h ↦ ⟨h, fun h' ↦ h'.2 h⟩
  · ext z
    constructor
    · exact fun h ↦ ⟨hsub h.1, h.2⟩
    · exact fun h ↦ ⟨by_contra fun hn ↦ h.2 ⟨h.1, hn⟩, h.2⟩

/-- Any open set of physical positions is hit by a surviving label on every
translated internal module. -/
theorem dense_survivors {E : Set ℂ} (hE : ¬ RelativelyDense E) (v : ℂ) :
    Dense {p : ℂ | ∃ a : Label, weight a = 0 ∧ internal a + v ∉ E ∧ p = 2 * proj a} := by
  intro p
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra hn
  apply hE
  obtain ⟨B, hB, h⟩ := relativelyDense_internal isOpen_ball ⟨p, mem_ball_self hε⟩
  refine ⟨B, hB, fun z ↦ ?_⟩
  obtain ⟨_, ⟨a, ha, rfl, hp⟩, hb⟩ := h (z - v)
  exact ⟨internal a + v, by_contra fun he ↦ hn ⟨_, ⟨a, ha, he, rfl⟩,
    by rw [dist_comm]; exact hp⟩, by rwa [add_comm, ← sub_sub]⟩

/-- The tolerance can be chosen before the mixture and the common erasure set. -/
theorem uniform_survivors {t d : ℝ} (ht : R < t) (M : ℝ) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (ι : Type v) (S : ι → Set ℂ) (r : ι → ℝ) (x u c : ι → ℂ) (j : ι → Fin 5),
        Function.Injective S → (∀ i, R < r i) → (∀ i, T (x i) ≤ r i) →
        (∀ i, S i = (fun z ↦ z + u i) '' sample (x i) (j i) (r i)) →
        Summable c → (∑' i, ‖c i‖) ≤ M → ∀ E : Set ℂ, ¬ RelativelyDense E →
        (∀ p ∉ E, ‖∑' i, (S i).indicator (fun _ ↦ c i) p‖ ≤ ε) →
        ∀ i, t ≤ r i → ‖c i‖ < d := by
  obtain ⟨ε, hε, h⟩ := MaskSpectrum.uniform_slice.{v} ht M hd
  refine ⟨ε, hε, ?_⟩
  intro ι S r x u c j hi hr hx hS hc hm E hE hfit i ht'
  obtain ⟨G, hiG, δ, hp, hG⟩ := exists_aligned_group hi hr hx hS i
  have hmG := (hc.norm.tsum_subtype_le _ G (fun _ ↦ norm_nonneg _)).trans hm
  have hb := h G (fun i ↦ r i) δ (fun i ↦ c i) (fun i ↦ hr i) (hc.subtype _) hmG
    _ (dense_survivors hE (u i)) (fun _ ↦ 0) continuous_const (by
      rintro _ ⟨a, ha, he, rfl⟩
      rw [sub_zero, hG c a ha]
      exact hfit _ he) (r i) ht' (δ ⟨i, hiG⟩)
  rwa [slice_eq hp _ ⟨i, hiG⟩] at hb

/-- Exact identification needs no global lower cutoff beyond the strict inequality
for each radius separately. -/
theorem exact_survivors {ι : Type v} {S : ι → Set ℂ} {r : ι → ℝ} {x u c : ι → ℂ}
    {j : ι → Fin 5} (hi : Function.Injective S) (hr : ∀ i, R < r i)
    (hx : ∀ i, T (x i) ≤ r i)
    (hS : ∀ i, S i = (fun z ↦ z + u i) '' sample (x i) (j i) (r i)) (hc : Summable c)
    {E : Set ℂ} (hE : ¬ RelativelyDense E)
    (hz : ∀ p ∉ E, ∑' i, (S i).indicator (fun _ ↦ c i) p = 0) (i : ι) : c i = 0 := by
  by_contra hn
  obtain ⟨_, hε, h⟩ := uniform_survivors.{v} (hr i) (∑' k, ‖c k‖) (norm_pos_iff.mpr hn)
  exact (h ι S r x u c j hi hr hx hS hc le_rfl E hE
    (fun p hp ↦ by rw [hz p hp, norm_zero]; exact hε.le) i le_rfl).false

/-- A common occupied row can carry two nonzero weights invisible at every point. -/
theorem repeated_row {s : ℝ} (hs : R < s) :
    (0 : ℂ) ∈ OrbitMeter.closedSublevel s ∧
      ∃ c : Bool → ℂ, Summable c ∧ (∀ b, c b ≠ 0) ∧
        ∀ p : ℂ, reading (fun _ ↦ s) (fun _ ↦ 0) c p = 0 := by
  classical
  refine ⟨OrbitMeter.zero_mem_closedSublevel hs.le, fun b ↦ if b then 1 else -1,
    (hasSum_fintype _).summable, by intro b; cases b <;> simp, fun p ↦ ?_⟩
  simp only [reading, measurement, tsum_fintype, Fintype.sum_bool, indicator_apply]
  split <;> simp

/-- Without a mass budget the two-point mask has no uniform inverse, even
on finitely supported inputs. Alternate signs on a long tapered segment. -/
theorem small_mask {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, (Function.support f).Finite ∧ f 0 = 1 ∧
      ∀ z, ‖∑ a ∈ ({0, 1} : Finset ℂ), f (z - a)‖ ≤ ε := by
  classical
  let Z := range (fun k : ℤ ↦ (k : ℂ))
  let w (z : ℂ) := max (1 - ε * ‖z‖) 0
  let f (z : ℂ) : ℂ := ↑(w z * Real.cos (π * z.re))
  refine ⟨Z.indicator f, ?_, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_int_gt (1 / ε)
    apply ((finite_Icc (-N) N).image (fun k : ℤ ↦ (k : ℂ))).subset
    intro z hz
    have hZ : z ∈ Z := by_contra fun hn ↦ hz (indicator_of_notMem hn _)
    have hb : ‖z‖ < 1 / ε := by
      by_contra! h
      have h' := (div_le_iff₀' hε).mp h
      apply hz
      simp [indicator_of_mem hZ, f, w, max_eq_right (sub_nonpos.mpr h')]
    obtain ⟨k, rfl⟩ := hZ
    rw [Complex.norm_intCast] at hb
    have hh := abs_lt.mp (hb.trans hN)
    exact ⟨k, ⟨by exact_mod_cast hh.1.le, by exact_mod_cast hh.2.le⟩, rfl⟩
  · have hZ : (0 : ℂ) ∈ Z := ⟨0, by simp⟩
    simp [indicator_of_mem hZ, f, w]
  intro z
  rw [Finset.sum_pair zero_ne_one, sub_zero]
  by_cases hz : z ∈ Z
  · have hZ : z - 1 ∈ Z := by
      obtain ⟨k, rfl⟩ := hz
      exact ⟨k - 1, by simp⟩
    have hw : |w z - w (z - 1)| ≤ ε := by
      apply (abs_max_sub_max_le_abs _ _ _).trans
      rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le
        ((abs_norm_sub_norm_le _ _).trans (by simp))
    rw [indicator_of_mem hz, indicator_of_mem hZ]
    simp only [f, Complex.sub_re, Complex.one_re, mul_sub, mul_one, Real.cos_sub_pi,
      mul_neg, Complex.ofReal_neg, ← sub_eq_add_neg, ← Complex.ofReal_sub, ← sub_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hw
  · have hZ : z - 1 ∉ Z := by
      rintro ⟨k, hk⟩
      exact hz ⟨k + 1, by simp [hk]⟩
    simpa [indicator_of_notMem hz, indicator_of_notMem hZ] using hε.le

/-- Even fixing the target row, a bounded internal crop and any finite set
of raw physical probes can miss a difference with target coefficient one. -/
theorem blind_crop {s : ℝ} (hs : R < s) (N : ℝ) (F : Finset ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ q ∈ Ioo s (s + η), RelativelyDense (sample 0 0 q \ sample 0 0 s) ∧
      sample 0 0 q ∩ closedBall 0 N = sample 0 0 s ∩ closedBall 0 N ∧
      ∀ p ∈ F, reading (fun b : Bool ↦ if b then s else q) (fun _ ↦ 0)
        (fun b ↦ if b then 1 else -1) p = 0 := by
  have h₀ : T 0 ≤ s := OrbitMeter.zero_mem_closedSublevel hs.le
  obtain ⟨v, hv, hcrop⟩ := StarMeter.crop_constant_right hs h₀ 0 0 N
  have hF : ∀ᶠ q in 𝓝[>] s, ∀ p ∈ F, s < T p → q < T p := by
    refine (eventually_all_finset _).mpr fun p _ ↦ ?_
    by_cases hp : s < T p
    · filter_upwards [Ioo_mem_nhdsGT hp] with q hq
      exact fun _ ↦ hq.2
    exact Eventually.of_forall fun _ h ↦ (hp h).elim
  obtain ⟨q, hq, ⟨hsq, hqv⟩, hqη⟩ := (hF.and ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hv)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_add_of_pos_right s hη))))).exists
  refine ⟨q, hqη, ?_, hcrop q ⟨hsq.le, hqv.le⟩, ?_⟩
  · rw [sample_eq_row (hs.trans hsq) (h₀.trans hsq.le), sample_eq_row hs h₀]
    exact relativelyDense_sdiff hs hsq.le (fun h ↦ hsq.ne' (Prod.mk.inj h).1)
  · intro p hp
    have he : p ∈ OrbitMeter.closedSublevel q ↔ p ∈ OrbitMeter.closedSublevel s :=
      ⟨fun ht ↦ le_of_not_gt fun h ↦ (hq p hp h).not_ge ht,
        fun ht ↦ (show T p ≤ s from ht).trans hsq.le⟩
    by_cases ht : p ∈ OrbitMeter.closedSublevel s <;>
      simp [reading, measurement, tsum_fintype, he, ht]

#print axioms hidden_radius
#print axioms dense_survivors
#print axioms uniform_survivors
#print axioms exact_survivors
#print axioms repeated_row
#print axioms small_mask
#print axioms blind_crop
#print axioms OrbitRow.orbit_eq_iff
#print axioms OrbitRow.exists_strict_menu_outside
#print axioms ArcTomography.exists_mask_limit
#print axioms ArcTomography.norm_le_of_finite_charts
#print axioms MaskSpectrum.cancel
#print axioms MaskSpectrum.finite_tests
#print axioms MaskSpectrum.eq_zero_of_chart
#print axioms MaskSpectrum.uniform_chart

end TDCSG.Walls.ArcRowsReview
