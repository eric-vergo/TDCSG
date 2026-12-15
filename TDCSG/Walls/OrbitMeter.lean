/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.OrbitMeterWindow

/-!
# Recovering the common radius of an infinite fivefold orbit

A diameter or one unit directional width determines the radius from an unlabelled
infinite orbit, including at the critical radius. The two seed sublevels give
extremal formulas for the inverse. Hausdorff distance and covering error give
quantitative observation bounds.
-/

public section

open Metric Set
open TDCSG.CriticalRadius TDCSG.Supercritical

namespace TDCSG.Walls.OrbitMeter

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5
local notation "O" => orbit 5 5
local notation "K" => closedSublevel
local notation "H" => strictSublevelClosure

private theorem two_mul_abs_sub_le_abs_sub {r s a b : ℝ}
    (hab : r < s → a + 2 * (s - r) ≤ b)
    (hba : s < r → b + 2 * (r - s) ≤ a) : 2 * |s - r| ≤ |a - b| := by
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · rw [abs_of_nonneg (sub_nonneg.mpr hrs.le), abs_of_nonpos (by linarith [hab hrs] : a - b ≤ 0)]
    linarith [hab hrs]
  · simp
  · rw [abs_of_nonpos (sub_nonpos.mpr hsr.le), abs_of_nonneg (by linarith [hba hsr] : 0 ≤ a - b)]
    linarith [hba hsr]

/-- Inverse diameter stability for independently chosen infinite orbit seeds. -/
theorem radius_dist_le_of_orbit_diam {r s : ℝ} {x y : ℂ} (hx : (O r r x).Infinite)
    (hy : (O s s y).Infinite) : 2 * |s - r| ≤ |diam (O r r x) - diam (O s s y)| :=
  two_mul_abs_sub_le_abs_sub (diam_orbit_add_le hx hy) (diam_orbit_add_le hy hx)

/-- Inverse width stability holds in every one fixed, unit direction. -/
theorem radius_dist_le_of_orbit_width {r s : ℝ} {x y : ℂ} (hx : (O r r x).Infinite)
    (hy : (O s s y).Infinite) {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    2 * |s - r| ≤ |width L (O r r x) - width L (O s s y)| :=
  two_mul_abs_sub_le_abs_sub (fun h ↦ width_orbit_add_le hx hy h hL)
    (fun h ↦ width_orbit_add_le hy hx h hL)

theorem radius_eq_of_orbit_diam_eq {r s : ℝ} {x y : ℂ} (hx : (O r r x).Infinite)
    (hy : (O s s y).Infinite) (he : diam (O r r x) = diam (O s s y)) : r = s := by
  have h := radius_dist_le_of_orbit_diam hx hy
  rw [he, sub_self, abs_zero] at h
  exact (sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (s - r)]))).symm

theorem radius_eq_of_orbit_width_eq {r s : ℝ} {x y : ℂ} (hx : (O r r x).Infinite)
    (hy : (O s s y).Infinite) {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1)
    (he : width L (O r r x) = width L (O s s y)) : r = s := by
  have h := radius_dist_le_of_orbit_width hx hy hL
  rw [he, sub_self, abs_zero] at h
  exact (sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (s - r)]))).symm

theorem radius_dist_le_of_closedSublevel_diam {r s : ℝ} (hr : R ≤ r) (hs : R ≤ s) :
    2 * |s - r| ≤ |diam (K r) - diam (K s)| :=
  two_mul_abs_sub_le_abs_sub (diam_closedSublevel_add_le hr) (diam_closedSublevel_add_le hs)

theorem radius_dist_le_of_closedSublevel_width {r s : ℝ} (hr : R ≤ r) (hs : R ≤ s)
    {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    2 * |s - r| ≤ |width L (K r) - width L (K s)| :=
  two_mul_abs_sub_le_abs_sub (fun h ↦ width_closedSublevel_add_le hr h hL)
    (fun h ↦ width_closedSublevel_add_le hs h hL)

theorem radius_dist_le_of_strictSublevelClosure_diam {r s : ℝ} (hr : R < r) (hs : R < s) :
    2 * |s - r| ≤ |diam (H r) - diam (H s)| :=
  two_mul_abs_sub_le_abs_sub (diam_strictSublevelClosure_add_le hr)
    (diam_strictSublevelClosure_add_le hs)

theorem radius_dist_le_of_strictSublevelClosure_width {r s : ℝ} (hr : R < r) (hs : R < s)
    {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    2 * |s - r| ≤ |width L (H r) - width L (H s)| :=
  two_mul_abs_sub_le_abs_sub (fun h ↦ width_strictSublevelClosure_add_le hr h hL)
    (fun h ↦ width_strictSublevelClosure_add_le hs h hL)

private theorem isLeast_isGreatest_of_measure {m : Set ℂ → ℝ}
    (hmono : ∀ {A B}, A ⊆ B → Bornology.IsBounded B → m A ≤ m B)
    (hgrowth : ∀ {A B}, A.Nonempty → Bornology.IsBounded B → ∀ {d : ℝ}, 0 ≤ d →
      (∀ z ∈ A, closedBall z d ⊆ B) → m A + 2 * d ≤ m B)
    {r : ℝ} (hr : R ≤ r) {A : Set ℂ} (hA : A.Nonempty)
    (hHA : H r ⊆ A) (hAK : A ⊆ K r) :
    IsLeast {s | R ≤ s ∧ m A ≤ m (K s)} r ∧
      IsGreatest {s | R ≤ s ∧ m (H s) ≤ m A} r := by
  have hb := (isBounded_closedSublevel r).subset hAK
  constructor
  · refine ⟨⟨hr, hmono hAK (isBounded_closedSublevel r)⟩, ?_⟩
    intro s hs
    obtain ⟨hsR, hsm⟩ := hs
    apply le_of_not_gt
    intro hsr
    have h := hgrowth ⟨0, zero_mem_closedSublevel hsR⟩ hb (sub_nonneg.mpr hsr.le)
      fun _ hz ↦ (closedBall_subset_strictSublevelClosure hsr hz).trans hHA
    linarith
  · refine ⟨⟨hr, hmono hHA hb⟩, ?_⟩
    intro s hs
    obtain ⟨_, hsm⟩ := hs
    apply le_of_not_gt
    intro hrs
    have h := hgrowth hA (isBounded_strictSublevelClosure s) (sub_nonneg.mpr hrs.le)
      fun _ hz ↦ closedBall_subset_strictSublevelClosure hrs (hAK hz)
    linarith

private theorem isLeast_isGreatest_of_diam {r : ℝ} (hr : R ≤ r)
    {A : Set ℂ} (hA : A.Nonempty) (hHA : H r ⊆ A) (hAK : A ⊆ K r) :
    IsLeast {s | R ≤ s ∧ diam A ≤ diam (K s)} r ∧
      IsGreatest {s | R ≤ s ∧ diam (H s) ≤ diam A} r :=
  isLeast_isGreatest_of_measure Metric.diam_mono diam_add_le_of_closedBall_subset hr hA hHA hAK

private theorem isLeast_isGreatest_of_width {r : ℝ} (hr : R ≤ r)
    {A : Set ℂ} (hA : A.Nonempty) (hHA : H r ⊆ A) (hAK : A ⊆ K r)
    {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    IsLeast {s | R ≤ s ∧ width L A ≤ width L (K s)} r ∧
      IsGreatest {s | R ≤ s ∧ width L (H s) ≤ width L A} r :=
  isLeast_isGreatest_of_measure (fun h hb ↦ width_mono L h hb)
    (fun {_ _} ha hb {_} hd h ↦ width_add_le_of_closedBall_subset ha hb hd h hL) hr hA hHA hAK

/-- The observed diameter lies between the strict and closed sublevel diameters,
and the two comparisons give the same unique radius. -/
theorem radius_bounds_of_orbit_diam {r : ℝ} {x : ℂ} (hx : (O r r x).Infinite) :
    IsLeast {s | R ≤ s ∧ diam (O r r x) ≤ diam (K s)} r ∧
      IsGreatest {s | R ≤ s ∧ diam {z | T z < s} ≤ diam (O r r x)} r := by
  simpa only [strictSublevelClosure, diam_closure] using
    isLeast_isGreatest_of_diam (criticalRadius_le_of_infinite hx) hx.nonempty.closure
      (strictSublevelClosure_subset_closure_orbit hx) (closure_orbit_subset_closedSublevel hx)

/-- The two sublevel formulas also recover the radius from a single directional width. -/
theorem radius_bounds_of_orbit_width {r : ℝ} {x : ℂ} (hx : (O r r x).Infinite)
    {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    IsLeast {s | R ≤ s ∧ width L (O r r x) ≤ width L (K s)} r ∧
      IsGreatest {s | R ≤ s ∧ width L {z | T z < s} ≤ width L (O r r x)} r := by
  simpa only [strictSublevelClosure, width_closure] using
    isLeast_isGreatest_of_width (criticalRadius_le_of_infinite hx) hx.nonempty.closure
      (strictSublevelClosure_subset_closure_orbit hx) (closure_orbit_subset_closedSublevel hx) hL

theorem radius_bounds_of_closedSublevel_diam {r : ℝ} (hr : R ≤ r) :
    IsLeast {s | R ≤ s ∧ diam (K r) ≤ diam (K s)} r ∧
      IsGreatest {s | R ≤ s ∧ diam (H s) ≤ diam (K r)} r :=
  isLeast_isGreatest_of_diam hr ⟨0, zero_mem_closedSublevel hr⟩
    (strictSublevelClosure_subset_closedSublevel r) Subset.rfl

theorem radius_bounds_of_closedSublevel_width {r : ℝ} (hr : R ≤ r)
    {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    IsLeast {s | R ≤ s ∧ width L (K r) ≤ width L (K s)} r ∧
      IsGreatest {s | R ≤ s ∧ width L (H s) ≤ width L (K r)} r :=
  isLeast_isGreatest_of_width hr ⟨0, zero_mem_closedSublevel hr⟩
    (strictSublevelClosure_subset_closedSublevel r) Subset.rfl hL

theorem radius_bounds_of_strictSublevelClosure_diam {r : ℝ} (hr : R < r) :
    IsLeast {s | R ≤ s ∧ diam (H r) ≤ diam (K s)} r ∧
      IsGreatest {s | R ≤ s ∧ diam (H s) ≤ diam (H r)} r :=
  isLeast_isGreatest_of_diam hr.le ⟨0, zero_mem_strictSublevelClosure hr⟩ Subset.rfl
    (strictSublevelClosure_subset_closedSublevel r)

theorem radius_bounds_of_strictSublevelClosure_width {r : ℝ} (hr : R < r)
    {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    IsLeast {s | R ≤ s ∧ width L (H r) ≤ width L (K s)} r ∧
      IsGreatest {s | R ≤ s ∧ width L (H s) ≤ width L (H r)} r :=
  isLeast_isGreatest_of_width hr.le ⟨0, zero_mem_strictSublevelClosure hr⟩ Subset.rfl
    (strictSublevelClosure_subset_closedSublevel r) hL

/-- The least admissible radius with closed sublevel diameter at least the reading. -/
noncomputable def radiusOfDiameter (d : ℝ) : ℝ :=
  sInf {s | R ≤ s ∧ d ≤ diam (K s)}

/-- The least admissible radius with closed sublevel width at least the reading. -/
noncomputable def radiusOfWidth (L : ℂ →L[ℝ] ℝ) (w : ℝ) : ℝ :=
  sInf {s | R ≤ s ∧ w ≤ width L (K s)}

theorem radiusOfDiameter_orbit {r : ℝ} {x : ℂ} (hx : (O r r x).Infinite) :
    radiusOfDiameter (diam (O r r x)) = r :=
  (radius_bounds_of_orbit_diam hx).1.csInf_eq

theorem radiusOfWidth_orbit {r : ℝ} {x : ℂ} (hx : (O r r x).Infinite)
    {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) : radiusOfWidth L (width L (O r r x)) = r :=
  (radius_bounds_of_orbit_width hx hL).1.csInf_eq

theorem radiusOfDiameter_closedSublevel {r : ℝ} (hr : R ≤ r) :
    radiusOfDiameter (diam (K r)) = r :=
  (radius_bounds_of_closedSublevel_diam hr).1.csInf_eq

theorem radiusOfDiameter_strictSublevelClosure {r : ℝ} (hr : R < r) :
    radiusOfDiameter (diam (H r)) = r :=
  (radius_bounds_of_strictSublevelClosure_diam hr).1.csInf_eq

private theorem diam_le_diam_add_two_mul_hausdorffDist {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : Bornology.IsBounded B)
    (hfin : hausdorffEDist A B ≠ ⊤) :
    diam A ≤ diam B + 2 * hausdorffDist A B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ diam_le_of_forall_dist_le_of_nonempty hA ?_
  intro x hx y hy
  have hδ : hausdorffDist A B < hausdorffDist A B + ε / 2 := by linarith
  obtain ⟨u, hu, hxu⟩ := exists_dist_lt_of_hausdorffDist_lt hx hδ hfin
  obtain ⟨v, hv, hyv⟩ := exists_dist_lt_of_hausdorffDist_lt hy hδ hfin
  linarith [dist_triangle4 x u v y, dist_le_diam_of_mem hB hu hv, dist_comm v y]

/-- A Hausdorff error of `ε` can change the diameter by at most `2 * ε`. -/
theorem abs_sub_diam_le_two_mul_hausdorffDist {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) (hbA : Bornology.IsBounded A)
    (hbB : Bornology.IsBounded B) : |diam A - diam B| ≤ 2 * hausdorffDist A B := by
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  rw [abs_sub_le_iff]
  constructor
  · linarith [diam_le_diam_add_two_mul_hausdorffDist hA hbB hfin]
  · rw [hausdorffEDist_comm] at hfin
    have h := diam_le_diam_add_two_mul_hausdorffDist hB hbA hfin
    rw [hausdorffDist_comm] at h
    linarith

theorem radius_dist_le_hausdorffDist_orbit {r s : ℝ} {x y : ℂ} (hx : (O r r x).Infinite)
    (hy : (O s s y).Infinite) : |s - r| ≤ hausdorffDist (O r r x) (O s s y) := by
  linarith [(radius_dist_le_of_orbit_diam hx hy).trans
    (abs_sub_diam_le_two_mul_hausdorffDist hx.nonempty hy.nonempty
      (isBounded_orbit hx) (isBounded_orbit hy))]

theorem radius_dist_le_hausdorffDist_closedSublevel {r s : ℝ} (hr : R ≤ r) (hs : R ≤ s) :
    |s - r| ≤ hausdorffDist (K r) (K s) := by
  linarith [(radius_dist_le_of_closedSublevel_diam hr hs).trans
    (abs_sub_diam_le_two_mul_hausdorffDist ⟨0, zero_mem_closedSublevel hr⟩
      ⟨0, zero_mem_closedSublevel hs⟩ (isBounded_closedSublevel r)
      (isBounded_closedSublevel s))]

theorem radius_dist_le_hausdorffDist_strictSublevelClosure {r s : ℝ} (hr : R < r) (hs : R < s) :
    |s - r| ≤ hausdorffDist (H r) (H s) := by
  linarith [(radius_dist_le_of_strictSublevelClosure_diam hr hs).trans
    (abs_sub_diam_le_two_mul_hausdorffDist ⟨0, zero_mem_strictSublevelClosure hr⟩
      ⟨0, zero_mem_strictSublevelClosure hs⟩ (isBounded_strictSublevelClosure r)
      (isBounded_strictSublevelClosure s))]

/-- Above the necklace radius, the Hausdorff lower bound is attained. -/
theorem hausdorffDist_orbit_eq_of_necklaceRadius_le {r s : ℝ} {x y : ℂ}
    (hr : necklaceRadius 5 ≤ r) (hrs : r ≤ s)
    (hx : (O r r x).Infinite) (hy : (O s s y).Infinite) :
    hausdorffDist (O r r x) (O s s y) = s - r := by
  have hnonneg : 0 ≤ r :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (two_lt_necklaceRadius_five.le.trans hr)
  refine le_antisymm ?_ ?_
  · rw [← hausdorffDist_closure, closure_orbit_eq_closedUnion hr hx,
      closure_orbit_eq_closedUnion (hr.trans hrs) hy]
    exact hausdorffDist_closedUnion_le hnonneg hrs
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hrs)] using radius_dist_le_hausdorffDist_orbit hx hy

/-- A nonempty subcloud gives a lower diameter, with a quantitative upper error
when the subcloud is a Hausdorff approximation. -/
theorem diam_sample_bounds {r : ℝ} {x : ℂ} (hx : (O r r x).Infinite)
    {C : Set ℂ} (hC : C.Nonempty) (hsub : C ⊆ O r r x)
    {ε : ℝ} (hε : hausdorffDist C (O r r x) ≤ ε) :
    diam (O r r x) - 2 * ε ≤ diam C ∧ diam C ≤ diam (O r r x) := by
  have hb := isBounded_orbit hx
  have h := abs_sub_diam_le_two_mul_hausdorffDist hC hx.nonempty (hb.subset hsub) hb
  exact ⟨by linarith [(abs_sub_le_iff.mp h).2], diam_mono hsub hb⟩

/-- A subcloud alone yields a lower radius bound. -/
theorem radiusOfDiameter_le_of_subset_orbit {r : ℝ} {x : ℂ} (hx : (O r r x).Infinite)
    {C : Set ℂ} (hsub : C ⊆ O r r x) : radiusOfDiameter (diam C) ≤ r :=
  csInf_le ⟨R, fun _ h ↦ h.1⟩
    ⟨criticalRadius_le_of_infinite hx, (diam_mono hsub (isBounded_orbit hx)).trans
      (radius_bounds_of_orbit_diam hx).1.1.2⟩

/-- A covered subcloud yields a radius estimate from below with error at most
its Hausdorff distance to the orbit. -/
theorem radiusOfDiameter_sample_bounds {r : ℝ} {x : ℂ} (hx : (O r r x).Infinite)
    {C : Set ℂ} (hC : C.Nonempty) (hsub : C ⊆ O r r x) {ε : ℝ}
    (hε : hausdorffDist C (O r r x) ≤ ε) : r - ε ≤ radiusOfDiameter (diam C) ∧
      radiusOfDiameter (diam C) ≤ r := by
  have hr := criticalRadius_le_of_infinite hx
  have h := diam_sample_bounds hx hC hsub hε
  refine ⟨le_csInf ⟨r, hr, h.2.trans (radius_bounds_of_orbit_diam hx).1.1.2⟩ ?_,
    radiusOfDiameter_le_of_subset_orbit hx hsub⟩
  rintro s ⟨hs, hd⟩
  by_contra! hsr
  have hpos : 0 ≤ ε := hausdorffDist_nonneg.trans hε
  have hlt : s < r := by linarith
  have hcomp := diam_add_le_of_closedBall_subset ⟨0, zero_mem_closedSublevel hs⟩
    (isCompact_closure_orbit hx).isBounded (sub_nonneg.mpr hlt.le) fun _ hz ↦
      (closedBall_subset_strictSublevelClosure hlt hz).trans
        (strictSublevelClosure_subset_closure_orbit hx)
  rw [diam_closure] at hcomp
  linarith [h.1]

/-- Two candidate readings in the same subcloud interval have radii at distance
at most the covering error of that interval. -/
theorem radius_dist_le_of_diam_interval {r s d ε : ℝ} {x y : ℂ}
    (hx : (O r r x).Infinite) (hy : (O s s y).Infinite)
    (hx' : diam (O r r x) ∈ Icc d (d + 2 * ε))
    (hy' : diam (O s s y) ∈ Icc d (d + 2 * ε)) : |s - r| ≤ ε := by
  suffices |diam (O r r x) - diam (O s s y)| ≤ 2 * ε by
    linarith [(radius_dist_le_of_orbit_diam hx hy).trans this]
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hx'.2, hy'.1], by linarith [hy'.2, hx'.1]⟩

/-- A common noisy diameter reading confines compatible radii within half
the sum of the two diameter error bounds. -/
theorem radius_dist_le_of_noisy_diam {r s d ε η : ℝ} {x y : ℂ}
    (hx : (O r r x).Infinite) (hy : (O s s y).Infinite)
    (hx' : |diam (O r r x) - d| ≤ ε) (hy' : |diam (O s s y) - d| ≤ η) :
    |s - r| ≤ (ε + η) / 2 := by
  have h := abs_sub_le (diam (O r r x)) d (diam (O s s y))
  rw [abs_sub_comm d] at h
  exact (le_div_iff₀ (by norm_num)).mpr (by
    rw [mul_comm]
    exact (radius_dist_le_of_orbit_diam hx hy).trans (h.trans (add_le_add hx' hy')))

/-- Arbitrarily large unlabelled finite subclouds without a covering promise
can occur at two distinct radii. -/
theorem exists_common_finset_of_orbit {r s : ℝ} {x : ℂ} (hx : (O r r x).Infinite)
    (hrs : r ≤ s) (n : ℕ) : ∃ C : Finset ℂ, (C : Set ℂ) ⊆ O r r x ∧
      (C : Set ℂ) ⊆ O s s x ∧ C.card = n := by
  obtain ⟨C, hC, hc⟩ := hx.exists_subset_card_eq n
  exact ⟨C, hC, hC.trans (orbit_mono 5 5 hrs hrs x), hc⟩

end TDCSG.Walls.OrbitMeter
