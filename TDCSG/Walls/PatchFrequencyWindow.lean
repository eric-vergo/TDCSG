/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PatchFrequencyBasic
public import TDCSG.Walls.StarExceptionalOrbitFour
import TDCSG.Walls.CutDescent
import TDCSG.CriticalRadius.SturmianPlacement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Windows selecting finite patches of a fivefold chart
-/

@[expose] public section

open Filter Metric Set MeasureTheory
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.FiniteCut TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel
open scoped Topology

namespace TDCSG.Walls.PatchFrequency

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

/-- All physical placements of the occupied offsets in a finite patch. -/
def body (r : ℝ) (A : Set Label) : Set ℂ :=
  {p | ∀ a ∈ A, T (p + 2 * proj a) ≤ r}

/-- Fraction of occupied anchors in a disk carrying the prescribed patch. -/
noncomputable def rate (S : Set ℂ) (A : Set Label) (z : ℂ) (H : ℝ) : ℝ :=
  ((labelOccurrences A S ∩ closedBall z H).ncard : ℝ) / (S ∩ closedBall z H).ncard

variable {r : ℝ} {A : Set Label} {x : ℂ}

theorem body_zero : body r {0} = closedSublevel r := by
  ext p
  simp [body, closedSublevel]

theorem isClosed_body : IsClosed (body r A) := by
  have he : body r A = ⋂ a ∈ A, {p : ℂ | T (p + 2 * proj a) ≤ r} := by
    ext p
    simp [body]
  rw [he]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_threshold.comp (continuous_id.add continuous_const)) continuous_const

theorem body_subset_window (h₀ : 0 ∈ A) : body r A ⊆ closedSublevel r :=
  fun p hp ↦ by
    change T p ≤ r
    simpa using hp 0 h₀

theorem isCompact_body (h₀ : 0 ∈ A) : IsCompact (body r A) :=
  (isCompact_closedSublevel r).of_isClosed_subset isClosed_body (body_subset_window h₀)

private theorem level_subset_circles (hr : R < r) :
    ∃ C : Set ℂ, C.Finite ∧ {p : ℂ | T p = r} ⊆ ⋃ c ∈ C, sphere c r := by
  obtain ⟨t, ht, htr⟩ := exists_between hr
  obtain ⟨F, hf, -, hW, htest⟩ := exists_finite_word_test_five ht
  let C := ⋃ W ∈ F, ⋃ w ∈ W, Sturmian.prefixTests 5 w
  have hc : C.Finite := hf.biUnion fun W hWF ↦ (hW W hWF).1.biUnion
    fun w _ ↦ Sturmian.finite_prefixTests 5 w
  have ht₀ := (zero_le_one.trans (one_le_criticalRadius five_radii)).trans ht.le
  refine ⟨C, hc, fun p hp ↦ ?_⟩
  change T p = r at hp
  obtain ⟨W, hWF, hw⟩ := (htest r htr.le p).mp hp.le
  let D := ⋃ w ∈ W, Sturmian.prefixTests 5 w
  have hd : D.Finite := (hW W hWF).1.biUnion fun w _ ↦ Sturmian.finite_prefixTests 5 w
  have hD : D ⊆ C := fun _ h ↦ mem_iUnion₂.mpr ⟨W, hWF, h⟩
  have hle (c : ℂ) (hcd : c ∈ D) : dist c p ≤ r := by
    obtain ⟨w, hwW, hcw⟩ := mem_iUnion₂.mp hcd
    exact mem_closedBall.mp ((Sturmian.wordCost_le_iff_prefixTests (ht₀.trans htr.le) w p).mp
      (hw w hwW) hcw)
  by_contra h
  have he : ∀ᶠ s : ℝ in 𝓝[<] r, ∀ c ∈ D, dist c p ≤ s := by
    rw [eventually_all_finite hd]
    intro c hcd
    have hlt := (hle c hcd).lt_of_ne fun he ↦ h (mem_iUnion₂.mpr
      ⟨c, hD hcd, mem_sphere.mpr (dist_comm p c ▸ he)⟩)
    exact eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds hlt)
  have hfilt : ∀ᶠ s : ℝ in 𝓝[<] r, t ≤ s ∧ s < r :=
    (eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds htr)).and self_mem_nhdsWithin
  obtain ⟨s, hs, hts, hsr⟩ := (he.and hfilt).exists
  have hps : T p ≤ s := (htest s hts p).mpr ⟨W, hWF, fun w hwW ↦
    (Sturmian.wordCost_le_iff_prefixTests (ht₀.trans hts) w p).mpr fun c hc ↦
      mem_closedBall.mpr (hs c (mem_iUnion₂.mpr ⟨w, hwW, hc⟩))⟩
  exact hsr.not_ge (hp ▸ hps)

private theorem volume_level_shift (hr : R < r) (d : ℂ) :
    volume {p : ℂ | T (p + d) = r} = 0 := by
  obtain ⟨C, hf, hs⟩ := level_subset_circles hr
  apply measure_mono_null (t := ⋃ c ∈ C, sphere (c - d) r)
  · intro p hp
    obtain ⟨c, hc, hp'⟩ := mem_iUnion₂.mp (hs hp)
    refine mem_iUnion₂.mpr ⟨c, hc, mem_sphere.mpr ?_⟩
    simpa only [dist_eq_norm, sub_sub_eq_add_sub] using mem_sphere.mp hp'
  · rw [measure_biUnion_null_iff hf.countable]
    exact fun c _ ↦ Measure.addHaar_sphere volume _ _

private theorem body_contact (hf : A.Finite) :
    frontier (body r A) ⊆ ⋃ a ∈ A, {p : ℂ | T (p + 2 * proj a) = r} := by
  rw [isClosed_body.frontier_eq]
  rintro p ⟨hp, hpi⟩
  by_contra h
  let U (a : Label) := {q : ℂ | T (q + 2 * proj a) < r}
  have ho : IsOpen (⋂ a ∈ A, U a) := hf.isOpen_biInter fun _ _ ↦
    isOpen_lt (continuous_threshold.comp (continuous_id.add continuous_const)) continuous_const
  have hsub : (⋂ a ∈ A, U a) ⊆ body r A :=
    fun q hq a ha ↦ (show T _ < r from mem_iInter₂.mp hq a ha).le
  apply hpi (interior_maximal hsub ho ?_)
  refine mem_iInter₂.mpr fun a ha ↦ (hp a ha).lt_of_ne ?_
  exact fun he ↦ h (mem_iUnion₂.mpr ⟨a, ha, he⟩)

/-- Threshold contacts form an area-zero subset of any finite patch window. -/
theorem volume_frontier_body (hr : R < r) (hf : A.Finite) :
    volume (frontier (body r A)) = 0 := by
  apply measure_mono_null (body_contact hf)
  rw [measure_biUnion_null_iff hf.countable]
  exact fun a _ ↦ volume_level_shift hr (2 * proj a)

theorem volume_frontier_window (hr : R < r) :
    volume (frontier (closedSublevel r)) = 0 := by
  rw [← body_zero]
  exact volume_frontier_body hr (finite_singleton _)

/-- A positive-area patch body is equivalent to a placement at a smaller radius. -/
theorem volumeReal_body_pos_iff (hr : R < r) (hf : A.Finite) (h₀ : 0 ∈ A) :
    0 < volume.real (body r A) ↔ ∃ s ∈ placementRadii A, s < r := by
  constructor
  · intro hp
    by_contra! h
    have he : volume (body r A) = 0 := by
      apply measure_mono_null (t := ⋃ a ∈ A, {p : ℂ | T (p + 2 * proj a) = r})
      · intro p hp'
        obtain ⟨a, ha, hle⟩ := (hf.toFinset).exists_max_image (fun a ↦ T (p + 2 * proj a))
          (hf.toFinset_nonempty.mpr ⟨0, h₀⟩)
        refine mem_iUnion₂.mpr ⟨a, hf.mem_toFinset.mp ha, le_antisymm
          (hp' a (hf.mem_toFinset.mp ha))
          (h _ ⟨p, fun b hb ↦ hle b (hf.mem_toFinset.mpr hb)⟩)⟩
      · rw [measure_biUnion_null_iff hf.countable]
        exact fun a _ ↦ volume_level_shift hr (2 * proj a)
    simp [Measure.real, he] at hp
  · rintro ⟨s, ⟨p, hp⟩, hs⟩
    let U (a : Label) := {q : ℂ | T (q + 2 * proj a) < r}
    have ho : IsOpen (⋂ a ∈ A, U a) := hf.isOpen_biInter fun _ _ ↦
      isOpen_lt (continuous_threshold.comp (continuous_id.add continuous_const)) continuous_const
    have hsub : (⋂ a ∈ A, U a) ⊆ body r A :=
      fun q hq a ha ↦ (show T _ < r from mem_iInter₂.mp hq a ha).le
    have hm : p ∈ ⋂ a ∈ A, U a := mem_iInter₂.mpr fun a ha ↦ (hp a ha).trans_lt hs
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp ho p hm
    exact (by rw [volumeReal_ball p hδ.le]; positivity : 0 < volume.real (ball p δ)).trans_le
      (measureReal_mono (hδsub.trans hsub) (isCompact_body h₀).measure_lt_top.ne)

/-- The physical placement test counts the same anchors as the actual orbit chart. -/
theorem occurrences_count (hr : R < r) (hx : T x ≤ r) (i : Fin 5) (z : ℂ) (H : ℝ)
    (h₀ : 0 ∈ A) (hw : ∀ a ∈ A, weight a = 0) :
    ((labelOccurrences A (sample x i r) ∩ closedBall z H).ncard : ℝ) =
      count (body r A) (endpoint x i 0) z H := by
  symm
  unfold count
  congr 1
  have hm (a : Label) (ha : weight a = 0) :
      (∀ b ∈ A, T (endpoint x i 0 + 2 * proj a + 2 * proj b) ≤ r) ↔
        internal a ∈ labelOccurrences A (sample x i r) := by
    apply forall₂_congr
    intro b hb
    rw [add_comm (internal b), ← internal_add,
      internal_mem_sample_iff hr hx i (by rw [map_add, ha, hw b hb, add_zero]),
      endpoint_add]
    simp [endpoint]
  apply ncard_congr (fun a _ ↦ internal a)
  · rintro a ⟨ha, hp, hi⟩
    exact ⟨(hm a ha).mp hp, hi⟩
  · rintro a b ⟨ha, -, -⟩ ⟨hb, -, -⟩ he
    exact eq_of_weight_internal (ha.trans hb.symm) he
  · rintro p ⟨hp, hzp⟩
    have hzero : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
    have hps : p ∈ sample x i r := by simpa [hzero] using hp 0 h₀
    obtain ⟨a, ha, rfl, -⟩ := hps
    exact ⟨a, ⟨ha, (hm a ha).mpr hp, hzp⟩, rfl⟩

theorem sample_count (hr : R < r) (hx : T x ≤ r) (i : Fin 5) (z : ℂ) (H : ℝ) :
    ((sample x i r ∩ closedBall z H).ncard : ℝ) =
      count (closedSublevel r) (endpoint x i 0) z H := by
  have he : labelOccurrences {0} (sample x i r) = sample x i r := by
    ext p
    have hzero : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
    simp [labelOccurrences, hzero]
  rw [← he, occurrences_count hr hx i z H (mem_singleton 0) (by simp), body_zero]

theorem rate_eq (hr : R < r) (hx : T x ≤ r) (i : Fin 5) (z : ℂ) (H : ℝ)
    (h₀ : 0 ∈ A) (hw : ∀ a ∈ A, weight a = 0) :
    rate (sample x i r) A z H =
      count (body r A) (endpoint x i 0) z H / count (closedSublevel r) (endpoint x i 0) z H := by
  rw [rate, occurrences_count hr hx i z H h₀ hw, sample_count hr hx i]

end TDCSG.Walls.PatchFrequency
