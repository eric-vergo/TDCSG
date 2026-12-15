/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ArcTomographyJump

/-!
# Occupation mixtures of the fivefold charts

A single-site reading records an absolutely summable combination of translated
closed seed windows. Each radius has a fixed nonempty mask. Its convolution with
the radius slice is detected by the jump between two sequences of physical labels.
-/

@[expose] public section

open Filter Metric Set TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel
open scoped Topology

namespace TDCSG.Walls.ArcTomography

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {ι : Type*} {r : ι → ℝ} {δ c : ι → ℂ} {s : ℝ}

/-- A physical sample of a mixture of translated fivefold seed windows. -/
noncomputable def reading (r : ι → ℝ) (δ c : ι → ℂ) (p : ℂ) : ℂ :=
  measurement closedSublevel r δ c p

theorem dense_labels : Dense {p : ℂ | ∃ a : Label, weight a = 0 ∧ p = 2 * proj a} := by
  intro p
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, -, h⟩ := depth_rounding_pair (half_pos hε)
  obtain ⟨a, ha, hp, -⟩ := h p 0
  exact ⟨_, ⟨a, ha, rfl⟩, by rw [dist_eq_norm]; exact hp.trans_lt (half_lt_self hε)⟩

/-- The mask can be taken from any given family of test centres. If a
continuous background fits the readings with uniform error `ε`, the masked sums
are bounded by `2 * ε`. This concerns the sums before deconvolution. -/
theorem exists_mask_bound_of_diskCut (hs : R < s) {U : Finset ℂ}
    (hU : DiskCut (closedSublevel s) s U) :
    ∃ A : Finset ℂ, A.Nonempty ∧ A ⊆ U ∧ ∀ (r : ι → ℝ) (δ c : ι → ℂ),
      (∀ i, R < r i) → Summable c → ∀ D : Set ℂ, Dense D →
      ∀ g : ℂ → ℂ, Continuous g → ∀ ε : ℝ,
        (∀ p ∈ D, ‖reading r δ c p - g p‖ ≤ ε) →
          ∀ z, ‖∑ a ∈ A, slice r δ c s (z - a)‖ ≤ 2 * ε := by
  have hf (t : ℝ) : ∃ C, (t = s → C = U) ∧ (R < t → DiskCut (closedSublevel t) t C) := by
    by_cases ht : t = s
    · subst t
      exact ⟨U, fun _ ↦ rfl, fun _ ↦ hU⟩
    by_cases h : R < t
    · obtain ⟨C, hh⟩ := exists_diskCut h
      exact ⟨C, fun he ↦ (ht he).elim, fun _ ↦ hh⟩
    exact ⟨U, fun _ ↦ rfl, fun hh ↦ (h hh).elim⟩
  choose C heq hC using hf
  have hs₀ := (zero_lt_one.trans_le (one_le_criticalRadius five_radii)).trans hs
  have hi : (interior (closedSublevel s)).Nonempty := by
    have h : {z : ℂ | T z < s} ⊆ closedSublevel s := fun _ hz ↦ (show T _ < s from hz).le
    exact ⟨0, interior_maximal h (isOpen_lt continuous_threshold continuous_const)
      ((show T 0 ≤ R from zero_mem_closedSublevel le_rfl).trans_lt hs)⟩
  have ho : (closedSublevel s)ᶜ.Nonempty := by
    refine ⟨((s + 2 : ℝ) : ℂ), fun hm ↦ ?_⟩
    have hn := norm_le_add_one hm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hn
    linarith
  obtain ⟨A, ha, hsub, h⟩ := exists_mask_limit (ι := ι) closedSublevel C hs₀ (hC s hs) hi ho
  refine ⟨A, ha, heq s rfl ▸ hsub, ?_⟩
  intro r δ c hr hc D hd g hg ε he z
  obtain ⟨v, -, p, q, hD, hp, hq, -, ht⟩ := h r δ c (fun i ↦ hC _ (hr i)) hc D hd z
  have hlim := ht.sub (((hg.tendsto _).comp hp).sub ((hg.tendsto _).comp hq))
  simp only [Function.comp_apply, sub_self, sub_zero] at hlim
  apply le_of_tendsto hlim.norm
  refine Eventually.of_forall fun n ↦ ?_
  rw [two_mul, sub_sub_sub_comm]
  exact (norm_sub_le ..).trans (add_le_add (he _ (hD n).1) (he _ (hD n).2))

/-- The mask is independent of the mixture and the dense observation set. If a
continuous background fits the readings with uniform error `ε`, the masked sums
are bounded by `2 * ε`. This concerns the sums before deconvolution. -/
theorem exists_mask_bound (hs : R < s) :
    ∃ A : Finset ℂ, A.Nonempty ∧ ∀ (r : ι → ℝ) (δ c : ι → ℂ),
      (∀ i, R < r i) → Summable c → ∀ D : Set ℂ, Dense D →
      ∀ g : ℂ → ℂ, Continuous g → ∀ ε : ℝ,
        (∀ p ∈ D, ‖reading r δ c p - g p‖ ≤ ε) →
          ∀ z, ‖∑ a ∈ A, slice r δ c s (z - a)‖ ≤ 2 * ε := by
  obtain ⟨C, hC⟩ := exists_diskCut hs
  obtain ⟨A, ha, -, h⟩ := exists_mask_bound_of_diskCut (ι := ι) hs hC
  exact ⟨A, ha, h⟩

/-- At a radius supporting just one nonzero coefficient, the jump directly
bounds that coefficient. No restriction is needed on the other radii. -/
theorem norm_le_of_unique_radius (hr : ∀ j, R < r j) (hc : Summable c)
    {D : Set ℂ} (hd : Dense D) {g : ℂ → ℂ} (hg : Continuous g) {ε : ℝ}
    (hfit : ∀ p ∈ D, ‖reading r δ c p - g p‖ ≤ ε)
    (i : ι) (hi : ∀ j, c j ≠ 0 → r j = r i → j = i) : ‖c i‖ ≤ 2 * ε := by
  obtain ⟨A, ⟨a, ha⟩, h⟩ := exists_mask_bound (ι := ι) (hr i)
  have he := h r δ c hr hc D hd g hg ε hfit (a + δ i)
  rw [sum_slice_eq r δ hc, tsum_eq_single i] at he
  · simpa only [add_sub_cancel_right, ha, and_self, ite_true] using he
  · intro j hji
    split
    · next hmem => exact by_contra fun hn ↦ hji (hi j hn hmem.1)
    · rfl

/-- Zero readings at every weight-zero label force a convolution equation
at each radius separately, even in the presence of repeated rows. -/
theorem exists_mask (hs : R < s) :
    ∃ A : Finset ℂ, A.Nonempty ∧ ∀ (r : ι → ℝ) (δ c : ι → ℂ),
      (∀ i, R < r i) → Summable c →
      (∀ a : Label, weight a = 0 → reading r δ c (2 * proj a) = 0) →
        ∀ z, ∑ a ∈ A, slice r δ c s (z - a) = 0 := by
  obtain ⟨A, ha, h⟩ := exists_mask_bound (ι := ι) hs
  refine ⟨A, ha, fun r δ c hr hc hz z ↦ ?_⟩
  have he := h r δ c hr hc _ dense_labels (fun _ ↦ 0) continuous_const 0 (by
    rintro _ ⟨a, hwa, rfl⟩
    simp [hz a hwa]) z
  rwa [mul_zero, norm_le_zero_iff] at he

/-- With finite-mask cancellation, the occupation column determines every
coefficient of distinct radius-offset pairs. -/
theorem eq_zero_of_reading
    (cancel : ∀ A : Finset ℂ, A.Nonempty → ∀ d : ℂ → ℂ, Summable d →
      (∀ z, ∑ a ∈ A, d (z - a) = 0) → ∀ z, d z = 0)
    (hr : ∀ i, R < r i) (hinj : Function.Injective (fun i ↦ (r i, δ i)))
    (hc : Summable c) (hzero : ∀ a : Label, weight a = 0 → reading r δ c (2 * proj a) = 0) :
    ∀ i, c i = 0 := by
  intro i
  obtain ⟨A, ha, h⟩ := exists_mask (ι := ι) (hr i)
  rw [← slice_eq hinj c i]
  exact cancel A ha _ (summable_slice r δ hc _) (h r δ c hr hc hzero) _

/-- A continuous background can be discarded even when the observations are only
given on a dense subset. With cancellation, each total at a fixed pair vanishes. -/
theorem slice_zero_of_continuous
    (cancel : ∀ A : Finset ℂ, A.Nonempty → ∀ d : ℂ → ℂ, Summable d →
      (∀ z, ∑ a ∈ A, d (z - a) = 0) → ∀ z, d z = 0)
    (hr : ∀ i, R < r i) (hc : Summable c) {D : Set ℂ} (hd : Dense D)
    {g : ℂ → ℂ} (hg : Continuous g) (hfit : EqOn (reading r δ c) g D)
    (hs : R < s) : ∀ z, slice r δ c s z = 0 := by
  obtain ⟨A, ha, h⟩ := exists_mask_bound (ι := ι) hs
  apply cancel A ha _ (summable_slice r δ hc _)
  intro z
  have he := h r δ c hr hc D hd g hg 0 (fun p hp ↦ by simp [hfit hp]) z
  rwa [mul_zero, norm_le_zero_iff] at he

private def aligned (u : ℂ) (s : ℝ) (y : ℂ) : Set ℂ :=
  {p | ∃ a : Label, weight a = 0 ∧ p = internal a + u ∧ 2 * proj a - y ∈ closedSublevel s}

private theorem image_eq_aligned {x : ℂ} (hs : R < s) (hx : T x ≤ s) (j : Fin 5)
    (u : ℂ) {b : Label} (hb : weight b = 0) :
    (fun z ↦ z + u) '' sample x j s = aligned (internal b + u) s (-endpoint x j b) := by
  ext p
  constructor
  · rintro ⟨_, ⟨a, ha, rfl, hm⟩, rfl⟩
    refine ⟨a - b, by rw [map_sub, ha, hb, sub_zero], by
      rw [internal_sub, ← add_assoc, sub_add_cancel], ?_⟩
    rw [sub_neg_eq_add, add_comm, ← endpoint_add, add_sub_cancel]
    exact (endpoint_mem_orbit_iff hs hx j ha).mp hm
  · rintro ⟨a, ha, rfl, hm⟩
    refine ⟨internal (b + a), (internal_mem_sample_iff hs hx j (by
      rw [map_add, hb, ha, zero_add])).mpr ?_, by
      simp only [internal_add, add_comm (internal b), add_assoc]⟩
    rw [sub_neg_eq_add, add_comm, ← endpoint_add] at hm
    exact hm

private theorem mem_aligned {a : Label} (ha : weight a = 0) (u y : ℂ) :
    internal a + u ∈ aligned u s y ↔ 2 * proj a - y ∈ closedSublevel s := by
  constructor
  · rintro ⟨b, hb, he, hm⟩
    rwa [eq_of_weight_internal (ha.trans hb.symm) (add_right_cancel he)]
  exact fun hm ↦ ⟨a, ha, rfl, hm⟩

/-- Align the translated charts supported on the same internal coset as the
selected one. The physical offsets are independent of the mixture weights. -/
theorem exists_aligned_group {S : ι → Set ℂ} {x u : ι → ℂ} {j : ι → Fin 5}
    (hinj : Function.Injective S) (hr : ∀ i, R < r i) (hx : ∀ i, T (x i) ≤ r i)
    (hS : ∀ i, S i = (fun z ↦ z + u i) '' sample (x i) (j i) (r i)) (i₀ : ι) :
    ∃ G : Set ι, i₀ ∈ G ∧ ∃ δ : G → ℂ, Function.Injective (fun i : G ↦ (r i, δ i)) ∧
      ∀ (c : ι → ℂ) (a : Label), weight a = 0 →
        reading (fun i : G ↦ r i) δ (fun i ↦ c i) (2 * proj a) =
          ∑' i, (S i).indicator (fun _ ↦ c i) (internal a + u i₀) := by
  classical
  let G := {i | ∃ b : Label, weight b = 0 ∧ internal b + u i = u i₀}
  have h₀ : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  have hi₀ : i₀ ∈ G := ⟨0, map_zero _, by rw [h₀, zero_add]⟩
  have hG (i : G) : ∃ b : Label, weight b = 0 ∧ internal b + u i = u i₀ := i.property
  choose b hb he using hG
  let δ (i : G) := -endpoint (x i) (j i) (b i)
  have hs (i : G) : S i = aligned (u i₀) (r i) (δ i) := by
    rw [hS, image_eq_aligned (hr i) (hx i) (j i) (u i) (hb i), he i]
  have hpair : Function.Injective (fun i : G ↦ (r i, δ i)) := by
    intro i k h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    apply Subtype.ext
    apply hinj
    rw [hs i, hs k, h₁, h₂]
  refine ⟨G, hi₀, δ, hpair, ?_⟩
  intro c a ha
  let f (i : ι) := (S i).indicator (fun _ ↦ c i) (internal a + u i₀)
  have hf : Function.support f ⊆ G := by
    intro i hi
    have hm : internal a + u i₀ ∈ S i := by
      by_contra hn
      exact hi (indicator_of_notMem hn _)
    rw [hS] at hm
    obtain ⟨_, ⟨d, hd, rfl, -⟩, he'⟩ := hm
    refine ⟨d - a, by rw [map_sub, hd, ha, sub_zero], ?_⟩
    change internal d + u i = internal a + u i₀ at he'
    rw [internal_sub, sub_add_eq_add_sub, he', add_sub_cancel_left]
  calc
    _ = ∑' i : G, f i := by
      refine tsum_congr fun i ↦ ?_
      simp only [f, hs i, indicator_apply, mem_aligned ha]
    _ = ∑' i, f i := tsum_subtype_eq_of_support_subset hf

/-- Distinct translated internal samples of infinite fivefold orbits have
independent single-site readings, subject only to finite-mask cancellation.
Their radii, seeds, chart indices and translations may all vary. -/
theorem eq_zero_of_chart
    (cancel : ∀ A : Finset ℂ, A.Nonempty → ∀ d : ℂ → ℂ, Summable d →
      (∀ z, ∑ a ∈ A, d (z - a) = 0) → ∀ z, d z = 0)
    {S : ι → Set ℂ} (hinj : Function.Injective S)
    (hchart : ∀ i, ∃ (s : ℝ) (x : ℂ) (j : Fin 5) (u : ℂ), R < s ∧ T x ≤ s ∧
      S i = (fun z ↦ z + u) '' sample x j s)
    (hc : Summable c) (hzero : ∀ p : ℂ, ∑' i, (S i).indicator (fun _ ↦ c i) p = 0) :
    ∀ i, c i = 0 := by
  choose r x j u hr hx hS using hchart
  intro i₀
  obtain ⟨G, hi₀, δ, hpair, h⟩ := exists_aligned_group hinj hr hx hS i₀
  refine eq_zero_of_reading cancel (fun i : G ↦ hr i) hpair (hc.subtype (· ∈ G)) ?_ ⟨i₀, hi₀⟩
  intro a ha
  exact (h c a ha).trans (hzero _)

end TDCSG.Walls.ArcTomography
