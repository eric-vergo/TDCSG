/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

open Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarMeter TDCSG.Walls.StarModel
open TDCSG.Walls.StarModel.StarTriangle
open scoped Pointwise

namespace TDCSG.StarInverseReview

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r s N ε : ℝ} {x y w z : ℂ} {i j : Fin 5} {D : Set ℝ}

/-- At the first radius a minimizing singleton occurs infinitely often. The
witnesses are contacts whose physical endpoints actually belong to the orbit. -/
theorem critical_contacts :
    IsLeast (placementRadii {0}) R ∧ ∃ i : Fin 5,
      {a : Label | weight a = 0 ∧ endpoint 0 i a ∈ orbit 5 5 R R 0 ∧
        T (endpoint 0 i a) = R}.Infinite ∧
      (labelOccurrences {0} (sample 0 i R)).Infinite := by
  have hx : T 0 ≤ R := zero_mem_closedSublevel le_rfl
  have hmin := (isLeast_seedThreshold five_radii).2
  constructor
  · refine ⟨⟨0, by simpa using hx⟩, ?_⟩
    rintro s ⟨p, hp⟩
    exact (hmin (mem_range_self _)).trans (hp 0 (mem_singleton _))
  let C (i : Fin 5) := {a : Label | weight a = 0 ∧ endpoint 0 i a ∈ orbit 5 5 R R 0 ∧
    T (endpoint 0 i a) = R}
  have hi : ∃ i, (C i).Infinite := by
    by_contra! h
    have hf : (⋃ i, endpoint 0 i '' C i).Finite := finite_iUnion fun i ↦ (h i).image _
    have hinf := (infinite_orbit_iff_seedThreshold_le five_radii).mpr hx
    apply hinf
    apply hf.subset
    intro z hz
    have hz' : T z ≤ R := closure_orbit_subset_closedSublevel hinf (subset_closure hz)
    obtain ⟨_, ⟨w, rfl, -⟩, he⟩ := (Continuation.mem_orbit_iff_active (by decide)).mp hz
    obtain ⟨i, a, ha, hw⟩ := globalWord_endpoint w
    have hpos := (hw 0).symm.trans he
    refine mem_iUnion.mpr ⟨i, a, ⟨ha, ?_⟩, hpos⟩
    rw [hpos]
    exact ⟨hz, hz'.antisymm (hmin (mem_range_self z))⟩
  obtain ⟨i, hi⟩ := hi
  have hinj : InjOn internal (C i) :=
    fun _ ha _ hb ↦ eq_of_weight_internal (ha.1.trans hb.1.symm)
  refine ⟨i, hi, (hi.image hinj).mono ?_⟩
  rintro _ ⟨a, ha, rfl⟩ b (rfl : b = 0)
  rw [(internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _), zero_add]
  exact ⟨a, ha.1, rfl, ha.2.1⟩

/-- All squared distances at the smaller radius persist at the larger one,
which also has a new persistent distance. The smaller radius may be critical. -/
theorem strict_separation (hrs : r < s) (hx : T x ≤ r) (hy : T y ≤ s) :
    lengths (sample x i r) ⊂ persistent (sample y j s) := by
  rw [Set.ssubset_def]
  exact ⟨lengths_subset_persistent hrs hx hy i j,
    fun h ↦ hrs.not_ge (radius_le_of_subset hy hx h)⟩

/-- A finite orbit can give identical nonempty records at radii four and five. -/
theorem exterior_chart (hr : r ≤ 5) : sample 7 0 r = {0} := by
  have hout : (7 : ℂ) ∉ diskUnion r r := by
    intro h
    have hle := norm_le_of_mem_diskUnion h
    norm_num at hle
    linarith
  ext u
  constructor
  · rintro ⟨a, -, rfl, g, hg, he⟩
    rw [apply_eq_of_notMem_diskUnion hg hout, endpoint_zero_index, eq_comm, add_eq_left] at he
    exact (internal_eq_zero_iff_proj_eq_zero _).mpr
      ((mul_eq_zero.mp he).resolve_left (by norm_num))
  · rintro (rfl : u = 0)
    refine ⟨0, map_zero _, ((internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)).symm, ?_⟩
    simpa using mem_orbit_self 5 5 r r 7

/-- Real Hausdorff distance treats infinite extended distance as zero. Each excluded
input below thus fits the entire ray, even with a nonempty crop and no allowed error. -/
theorem invalid_record (hd : D = ∅ ∨ ¬ Bornology.IsBounded D) (hN : 1 ≤ N) :
    Fits N 0 D r ↔ R ≤ r := by
  constructor
  · rintro ⟨-, x, _, _, hx, -⟩
    exact ((isLeast_seedThreshold five_radii).2 (mem_range_self x)).trans hx
  intro hr
  have hx : T 0 ≤ r := zero_mem_closedSublevel hr
  refine ⟨by norm_num, 0, 0, 0, hx, ⟨0, ?_, mem_closedBall_self (by linarith)⟩, ?_⟩
  · refine ⟨0, map_zero _, ((internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)).symm, ?_⟩
    simpa using mem_orbit_self 5 5 r r 0
  rcases hd with rfl | hd
  · simp
  let A := lengths (sample 0 0 r ∩ closedBall 0 N)
  have he : hausdorffEDist D A = ⊤ := by
    by_contra hn
    obtain ⟨B, hB⟩ := (lengths_finite (crop_finite hx 0 0 N)).isBounded.exists_norm_le
    apply hd
    refine isBounded_iff_forall_norm_le.mpr ⟨hausdorffDist D A + 1 + B, fun d hm ↦ ?_⟩
    obtain ⟨a, ha, ha'⟩ := exists_dist_lt_of_hausdorffDist_lt hm (lt_add_one _) hn
    rw [dist_eq_norm] at ha'
    linarith [norm_sub_norm_le d a, hB a ha]
  change hausdorffDist D A ≤ 0
  rw [hausdorffDist, he, ENNReal.toReal_top]

/-- At the three-site minimum, the entire set of directed differences agrees
with that of a repetitive chart in which the triangle never occurs. -/
theorem directed_pairs :
    ∃ x : ℂ, T x < radius ∧ ∀ i : Fin 5,
      IsRepetitive (sample x i radius) ∧
      sample x i radius - sample x i radius = sample seed 0 radius - sample seed 0 radius ∧
      labelOccurrences triangle (sample x i radius) = ∅ ∧
      labelOccurrences triangle (sample seed 0 radius) = {0} := by
  have transfer {x y : ℂ} (hx : T x ≤ radius) (hy : T y ≤ radius) (i j : Fin 5) :
      sample x i radius - sample x i radius ⊆ sample y j radius - sample y j radius := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨_, -, h⟩ := pair_recurrence necklace_lt_radius not_integral_sq hx hy j hu hv
    obtain ⟨t, ⟨hu', hv'⟩, -⟩ := h 0
    exact ⟨_, hu', _, hv', add_sub_add_right_eq_sub ..⟩
  obtain ⟨x, hx, hrep⟩ := exists_repetitive critical_lt_radius
  refine ⟨x, hx, fun i ↦ ⟨hrep i, Subset.antisymm (transfer hx.le threshold_seed.le i 0)
    (transfer threshold_seed.le hx.le 0 i), ?_, unique_occurrence⟩⟩
  apply not_nonempty_iff_eq_empty.mp
  intro h
  exact not_repetitive_of_finite_labelOccurrences triangle_finite h
    (finite_labelOccurrences critical_lt_radius hx.le i triangle_finite
      ⟨0, by simp [triangle]⟩ triangle_weights triangle_minimum) (hrep i)

/-- Even arbitrarily large exact crops in all five charts, containing all three
exceptional sites in chart zero, can agree after a change of repetition status. -/
theorem simultaneous_crops :
    ∃ B ≥ (1 : ℝ), ∀ N ≥ B,
      internal '' triangle ⊆ sample seed 0 radius ∩ closedBall 0 N ∧
      ¬ IsRepetitive (sample seed 0 radius) ∧ ∃ s > radius,
        (∀ i, sample seed i s ∩ closedBall 0 N = sample seed i radius ∩ closedBall 0 N) ∧
        (∀ i, IsRepetitive (sample seed i s)) ∧
        persistent (sample seed 0 radius) ⊂ persistent (sample seed 0 s) := by
  obtain ⟨B, hB⟩ := (triangle_finite.image internal).isBounded.exists_norm_le
  refine ⟨max 1 B, le_max_left .., fun N hN ↦ ⟨?_, pair_gap.1, ?_⟩⟩
  · rintro _ ⟨a, ha, rfl⟩
    have ho : 0 ∈ labelOccurrences triangle (sample seed 0 radius) := by simp [unique_occurrence]
    refine ⟨by simpa using ho a ha, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact (hB _ ⟨a, ha, rfl⟩).trans ((le_max_right ..).trans hN)
  choose t ht hc using fun i ↦ crop_constant_right critical_lt_radius threshold_seed.le i 0 N
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_min_image t Finset.univ_nonempty
  obtain ⟨s, ⟨hs, hst⟩, hn⟩ := (countable_exceptional.dense_compl ℝ).inter_open_nonempty
    (Ioo radius (t k)) isOpen_Ioo (nonempty_Ioo.mpr (ht k))
  have hx := threshold_seed.le.trans hs.le
  have hr := critical_lt_radius.trans hs
  exact ⟨s, hs, fun i ↦ hc i s ⟨hs.le, hst.le.trans (hk i (Finset.mem_univ _))⟩,
    fun i ↦ by by_contra h; exact hn ⟨hr, seed, hx, i, h⟩,
    (persistent_ssubset_iff critical_lt_radius hr threshold_seed.le hx 0 0).mpr hs⟩

private theorem agree_nearby (hx : T x ≤ r) (hy : T y ≤ s)
    (he : 2 * ε * (1 + max r s) ^ 2 < 5) {d l : ℝ}
    (hd : d ∈ lengths (sample x i r)) (hl : l ∈ lengths (sample y j s))
    (h : |d - l| ≤ 2 * ε) : d = l := by
  obtain ⟨a, ha, rfl, p, hp, hq⟩ := placement hx hd
  obtain ⟨b, hb, rfl, u, hu, hv⟩ := placement hy hl
  have h₁ : ‖proj a‖ ≤ 1 + max r s :=
    (chord_bound hp hq).trans (add_le_add_right (le_max_left ..) _)
  have h₂ : ‖proj b‖ ≤ 1 + max r s :=
    (chord_bound hu hv).trans (add_le_add_right (le_max_right ..) _)
  by_cases hn : ‖proj a‖ = ‖proj b‖
  · by_contra hne
    obtain ⟨c, -, hc, hc'⟩ := exchange a
    obtain ⟨e, -, he, he'⟩ := exchange b
    have hg := one_gap c e (by rw [hc, he]; exact fun h ↦ hne (congrArg (· ^ 2) h))
    rw [hc', he', Complex.norm_conj, Complex.norm_conj, hn, sub_self, abs_zero, mul_zero] at hg
    norm_num at hg
  let m := (‖internal a‖ ^ 2 + ‖internal b‖ ^ 2) / 2
  obtain ⟨h₃, h₄⟩ := abs_le.mp h
  have hm : |m - ‖internal a‖ ^ 2| ≤ ε := by
    dsimp [m]
    rw [abs_le]
    constructor <;> linarith
  apply False.elim
  apply (distinguish a b ha hb hn _ _ m h₁ h₂ he hm).not_ge
  dsimp [m]
  rw [abs_le]
  constructor <;> linarith

/-- Two compatible noisy observations have identical underlying squared-distance
sets, even if the crop centres, seeds and chart indices are all unknown. -/
theorem same_exact_record (hx : T x ≤ r) (hy : T y ≤ s)
    (hn : D.Nonempty) (hb : Bornology.IsBounded D)
    (he : 2 * ε * (1 + max r s) ^ 2 < 5)
    (ha : hausdorffDist D (lengths (sample x i r ∩ closedBall w N)) ≤ ε)
    (hc : hausdorffDist D (lengths (sample y j s ∩ closedBall z N)) ≤ ε)
    (hw : (sample x i r ∩ closedBall w N).Nonempty)
    (hz : (sample y j s ∩ closedBall z N).Nonempty) :
    lengths (sample x i r ∩ closedBall w N) = lengths (sample y j s ∩ closedBall z N) := by
  have nearby {A B : Set ℝ} (hA : A.Finite) (hB : B.Finite) (h₁ : A.Nonempty) (h₂ : B.Nonempty)
      (h₃ : hausdorffDist D A ≤ ε) (h₄ : hausdorffDist D B ≤ ε) :
      ∀ d ∈ A, ∃ l ∈ B, |d - l| ≤ 2 * ε := by
    have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded h₁ h₂ hA.isBounded hB.isBounded
    have hg := hausdorffEDist_ne_top_of_nonempty_of_bounded h₁ hn hA.isBounded hb
    intro d hd
    obtain ⟨l, hl, heq⟩ := hB.isCompact.exists_infDist_eq_dist h₂ d
    refine ⟨l, hl, ?_⟩
    rw [← Real.dist_eq, ← heq, two_mul]
    apply (infDist_le_hausdorffDist_of_mem hd hf).trans
    exact (hausdorffDist_triangle hg).trans (add_le_add ((hausdorffDist_comm).le.trans h₃) h₄)
  have hf := lengths_finite (crop_finite hx i w N)
  have hg := lengths_finite (crop_finite hy j z N)
  apply Subset.antisymm
  · intro d hd
    obtain ⟨l, hl, h⟩ := nearby hf hg (lengths_nonempty hw) (lengths_nonempty hz) ha hc d hd
    have hdl := agree_nearby hx hy he (lengths_mono inter_subset_left hd)
      (lengths_mono inter_subset_left hl) h
    rwa [hdl]
  · intro d hd
    obtain ⟨l, hl, h⟩ := nearby hg hf (lengths_nonempty hz) (lengths_nonempty hw) hc ha d hd
    have hld := agree_nearby hx hy he (lengths_mono inter_subset_left hl)
      (lengths_mono inter_subset_left hd) (by rwa [abs_sub_comm])
    rwa [← hld]

#print axioms critical_contacts
#print axioms strict_separation
#print axioms exterior_chart
#print axioms invalid_record
#print axioms directed_pairs
#print axioms simultaneous_crops
#print axioms same_exact_record

end TDCSG.StarInverseReview
