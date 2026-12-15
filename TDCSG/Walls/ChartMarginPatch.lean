/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ArcTomographyCut
import TDCSG.Smoothing.Circle
import TDCSG.CriticalRadius.SturmianPlacement

/-!
# A circular patch facing a prescribed direction

Above a cutoff the seed threshold selects one of finitely many distances.
At a single contact it agrees locally with that distance as a function.
-/

public section

open Filter Metric Set TDCSG.CriticalRadius
open TDCSG.Walls.ArcTomography TDCSG.Walls.FiniteCut
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel
open scoped Topology RealInnerProductSpace

namespace TDCSG.Walls.ChartMargin

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {t r : ℝ} {v : ℂ}

/-- The same finite set of possible centres works at every level above the cutoff. -/
theorem finite_distances (ht : R < t) :
    ∃ C : Set ℂ, C.Finite ∧ ∀ z, t < T z → ∃ c ∈ C, T z = dist z c := by
  obtain ⟨F, hf, -, hw, test⟩ := exists_finite_word_test_five ht
  let D (W : Set (List Letter)) := ⋃ w ∈ W, Sturmian.prefixTests 5 w
  have hd (W) (hW : W ∈ F) : (D W).Finite :=
    (hw W hW).1.biUnion fun w _ ↦ Sturmian.finite_prefixTests 5 w
  refine ⟨⋃ W ∈ F, D W, hf.biUnion hd, fun z hz ↦ ?_⟩
  have ht₀ := (zero_le_one.trans (one_le_criticalRadius five_radii)).trans ht.le
  obtain ⟨W, hW, hcost⟩ := (test _ hz.le z).mp le_rfl
  let A := insert t (dist z '' D W)
  have hA : A.Finite := ((hd W hW).image _).insert _
  obtain ⟨s, hs, hmax⟩ := hA.isCompact.exists_isGreatest ⟨t, mem_insert ..⟩
  have hts := hmax (show t ∈ A from mem_insert ..)
  have hzs : T z ≤ s := by
    refine (test s hts z).mpr ⟨W, hW, fun w h ↦ ?_⟩
    rw [Sturmian.wordCost_le_iff_prefixTests (ht₀.trans hts)]
    intro c hc
    rw [mem_closedBall, dist_comm]
    exact hmax (mem_insert_of_mem _ (mem_image_of_mem _ (mem_iUnion₂.mpr ⟨w, h, hc⟩)))
  rcases hs with rfl | ⟨c, hc, rfl⟩
  · exact (hz.not_ge hzs).elim
  refine ⟨c, mem_iUnion₂.mpr ⟨W, hW, hc⟩, le_antisymm hzs ?_⟩
  obtain ⟨w, h, hc⟩ := mem_iUnion₂.mp hc
  rw [dist_comm]
  exact mem_closedBall.mp ((Sturmian.wordCost_le_iff_prefixTests
    (ht₀.trans hz.le) w z).mp (hcost w h) hc)

private theorem many_points (hr : R < r) : ¬ {p | T p = r}.Countable := by
  have hi : (interior (closedSublevel r)).Nonempty := by
    have h : {z | T z < r} ⊆ closedSublevel r := fun _ hz ↦ (show T _ < r from hz).le
    exact ⟨0, interior_maximal h (isOpen_lt continuous_threshold continuous_const)
      ((show T 0 ≤ R from zero_mem_closedSublevel le_rfl).trans_lt hr)⟩
  have ho : (closedSublevel r)ᶜ.Nonempty := by
    refine ⟨((r + 2 : ℝ) : ℂ), fun hm ↦ ?_⟩
    have hn := norm_le_add_one hm
    rw [Complex.norm_real, Real.norm_eq_abs] at hn
    linarith [le_abs_self (r + 2)]
  intro h
  apply uncountable_frontier (isClosed_closedSublevel r) hi ho
  apply h.mono
  intro p hp
  refine le_antisymm ((isClosed_closedSublevel r).frontier_subset hp) (not_lt.mp fun hh ↦ ?_)
  exact hp.2 (interior_maximal (show {z | T z < r} ⊆ closedSublevel r from
    fun _ hz ↦ (show T _ < r from hz).le) (isOpen_lt continuous_threshold continuous_const) hh)

private theorem avoid (hr : R < r) (hv : ‖v‖ = 1) {C : Set ℂ} (hc : C.Finite) :
    ∃ p, T p = r ∧ ∀ c ∈ C, dist p c = r →
      ⟪p - c, v⟫ ≠ 0 ∧ ∀ d ∈ C, dist p d = r → d = c := by
  let bad (c : ℂ) := (sphere c r ∩ sphere (c + v) (Real.sqrt (r ^ 2 + 1))) ∪
    ⋃ d ∈ C \ {c}, sphere c r ∩ sphere d r
  have hf (c : ℂ) : (bad c).Finite := by
    have hn : c ≠ c + v := by simpa using (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))
    exact (Smoothing.sphere_inter_sphere_finite hn _ _).union
      (hc.sdiff.biUnion fun d hd ↦ Smoothing.sphere_inter_sphere_finite
        (Ne.symm (show d ≠ c from hd.2)) r r)
  obtain ⟨p, hp, hn⟩ := not_subset.mp (fun h ↦
    many_points hr ((hc.biUnion fun c _ ↦ hf c).countable.mono h))
  refine ⟨p, hp, fun c hC hpc ↦ ?_⟩
  have hn' : p ∉ bad c := fun h ↦ hn (mem_iUnion₂.mpr ⟨c, hC, h⟩)
  constructor
  · intro h
    apply hn'
    refine Or.inl ⟨hpc, ?_⟩
    rw [mem_sphere, dist_eq_norm, ← sub_sub, ← Real.sqrt_sq (norm_nonneg (p - c - v)),
      norm_sub_sq_real, h, hv, ← dist_eq_norm, hpc]
    ring_nf
  · intro d hd he
    by_contra h
    exact hn' (.inr (mem_iUnion₂.mpr ⟨d, ⟨hd, h⟩, hpc, he⟩))

/-- Near a point of level `r`, the threshold is a single distance with
strictly positive outward component along any specified unit direction. -/
theorem exists_patch (hr : R < r) (hv : ‖v‖ = 1) :
    ∃ p c : ℂ, T p = r ∧ 0 < ⟪p - c, v⟫ ∧ ∀ᶠ z in 𝓝 p, T z = dist z c := by
  obtain ⟨t, ht, htr⟩ := exists_between hr
  obtain ⟨C, hc, hsel⟩ := finite_distances ht
  obtain ⟨p, hp, h⟩ := avoid hr hv hc
  have htp := htr.trans_eq hp.symm
  obtain ⟨c, hC, he⟩ := hsel p htp
  obtain ⟨hne, hu⟩ := h c hC (he.symm.trans hp)
  have hnear : ∀ᶠ z in 𝓝 p, ∀ d ∈ C \ {c}, T z ≠ dist z d := by
    rw [eventually_all_finite hc.sdiff]
    intro d hd
    have hf : Continuous (fun z ↦ T z - dist z d) :=
      continuous_threshold.sub (continuous_id.dist continuous_const)
    have hn : T p - dist p d ≠ 0 :=
      sub_ne_zero.mpr fun h' ↦ hd.2 (hu d hd.1 (h'.symm.trans hp))
    exact (hf.continuousAt.eventually_ne hn).mono fun _ h' ↦ sub_ne_zero.mp h'
  have hlocal : ∀ᶠ z in 𝓝 p, T z = dist z c := by
    filter_upwards [hnear, (isOpen_lt continuous_const continuous_threshold).eventually_mem htp]
      with z hz hz'
    obtain ⟨d, hd, he'⟩ := hsel z hz'
    have : d = c := by_contra fun hn ↦ hz d ⟨hd, hn⟩ he'
    rwa [this] at he'
  rcases hne.lt_or_gt with hn | hn
  · refine ⟨-p, -c, by rwa [seedThreshold_neg], ?_, ?_⟩
    · rw [show -p - -c = -(p - c) by abel, inner_neg_left]
      exact neg_pos.mpr hn
    have htend : Tendsto (fun z : ℂ ↦ -z) (𝓝 (-p)) (𝓝 p) := by
      simpa using continuous_neg.tendsto (-p)
    filter_upwards [htend.eventually hlocal] with z hz
    rw [← dist_neg_neg z (-c), neg_neg]
    simpa only [seedThreshold_neg] using hz
  · exact ⟨p, c, hp, hn, hlocal⟩

end TDCSG.Walls.ChartMargin
