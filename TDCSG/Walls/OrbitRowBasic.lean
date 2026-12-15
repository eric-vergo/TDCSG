/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarModel
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Fivefold rows on a common internal module

The larger radius gives a relatively dense set of strict mismatches unless
both parameters agree. The physical offset is unrestricted.
-/

@[expose] public section

open Set Metric
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.FiniteCut TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel

namespace TDCSG.Walls.OrbitRow

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

/-- Internal sites selected by the physical window with offset `x`. -/
def row (r : ℝ) (x : ℂ) : Set ℂ :=
  {u | ∃ a : Label, weight a = 0 ∧ u = internal a ∧ 2 * proj a - x ∈ closedSublevel r}

variable {r s : ℝ} {x y u : ℂ} {a b : Label} {E : Set ℂ}

theorem internal_mem_row_iff (ha : weight a = 0) :
    internal a ∈ row r x ↔ 2 * proj a - x ∈ closedSublevel r := by
  constructor
  · rintro ⟨b, hb, he, hm⟩
    rwa [eq_of_weight_internal (ha.trans hb.symm) he]
  · exact fun hm ↦ ⟨a, ha, rfl, hm⟩

/-- Every fixed site's occupancy event is closed jointly in radius and offset. -/
theorem isClosed_mem_row (u : ℂ) : IsClosed {p : ℝ × ℂ | u ∈ row p.1 p.2} := by
  by_cases h : ∃ a : Label, weight a = 0 ∧ u = internal a
  · obtain ⟨a, ha, rfl⟩ := h
    simp only [internal_mem_row_iff ha, closedSublevel, mem_ofPred_eq]
    exact isClosed_le (continuous_threshold.comp (continuous_const.sub continuous_snd))
      continuous_fst
  · have hn (r : ℝ) (x : ℂ) : u ∉ row r x := by
      rintro ⟨a, ha, hu, -⟩
      exact h ⟨a, ha, hu⟩
    simp [hn]

/-- Exact observations on an arbitrary fixed set have measurable fibres.
The possible occupied sites lie in one countable module. -/
theorem measurableSet_row_inter (A S : Set ℂ) :
    MeasurableSet {p : ℝ × ℂ | row p.1 p.2 ∩ A = S} := by
  have hrow (p : ℝ × ℂ) : row p.1 p.2 ∩ A ⊆ range internal := by
    rintro _ ⟨⟨a, -, rfl, -⟩, -⟩
    exact mem_range_self a
  by_cases h : S ⊆ range internal
  · have he : {p : ℝ × ℂ | row p.1 p.2 ∩ A = S} =
        ⋂ a : Label, {p : ℝ × ℂ | internal a ∈ row p.1 p.2 ∩ A ↔ internal a ∈ S} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro hp a
        rw [hp]
      · intro hp
        ext z
        by_cases hz : z ∈ range internal
        · obtain ⟨a, rfl⟩ := hz
          exact hp a
        · exact iff_of_false (fun hm ↦ hz (hrow p hm)) (fun hm ↦ hz (h hm))
    rw [he]
    exact MeasurableSet.iInter fun a ↦
      ((isClosed_mem_row (internal a)).measurableSet.inter (MeasurableSet.const
        (internal a ∈ A))).iff (MeasurableSet.const (internal a ∈ S))
  · have hn (p : ℝ × ℂ) : row p.1 p.2 ∩ A ≠ S := fun he ↦ h (he ▸ hrow p)
    simp [hn]

/-- An open translate landing in the closed window actually lands in its
accumulation set. In particular, isolated contacts cannot absorb the shift. -/
private theorem shifted_closure_subset (hs : R < s) {v : ℂ}
    (h : ∀ z, T z < r → T (z + v) ≤ s) :
    ∀ z ∈ strictSublevelClosure r, z + v ∈ strictSublevelClosure s := by
  let U := {z | T (z - v) < r}
  have ho : IsOpen U :=
    isOpen_lt (continuous_threshold.comp (continuous_id.sub continuous_const)) continuous_const
  have hu : U ⊆ closedSublevel s := fun z hz ↦ by
    simpa [closedSublevel] using h (z - v) hz
  have hlim : U ⊆ strictSublevelClosure s := by
    rw [strictSublevelClosure, ← seed_limits hs]
    exact (preperfect_iff_subset_derivedSet.mp ho.preperfect).trans (derivedSet_mono _ _ hu)
  change strictSublevelClosure r ⊆ (fun z ↦ z + v) ⁻¹' strictSublevelClosure s
  apply closure_minimal _ (isClosed_closure.preimage (continuous_id.add continuous_const))
  intro z hz
  exact hlim (show z + v ∈ U by simpa [U] using hz)

private theorem exists_strict_point (hs : R < s) (hsr : s ≤ r) (hne : (r, x) ≠ (s, y)) :
    ∃ z : ℂ, T (z - x) < r ∧ s < T (z - y) := by
  by_contra! h
  have hr := hs.trans_le hsr
  have hsub := shifted_closure_subset (r := r) (v := x - y) hs fun z hz ↦ by
    rw [← add_sub_assoc]
    exact h (z + x) (by rwa [add_sub_cancel_right])
  have hm : strictSublevelClosure s ⊆ strictSublevelClosure r :=
    closure_mono fun z hz ↦ (show T z < s from hz).trans_le hsr
  have hxy := shift_eq_zero ⟨0, zero_mem_strictSublevelClosure hr⟩
    (isBounded_strictSublevelClosure r) fun z hz ↦ hm (hsub z hz)
  rw [hxy] at hsub
  have hrev : strictSublevelClosure r ⊆ strictSublevelClosure s := fun z hz ↦ by
    simpa using hsub z hz
  apply hne
  refine Prod.ext (le_antisymm ?_ hsr) (sub_eq_zero.mp hxy)
  by_contra! hlt
  linarith [diam_mono hrev (isBounded_strictSublevelClosure s),
    diam_strictSublevelClosure_add_le hs hlt]

/-- For distinct parameters, the larger window has strict witnesses against
the smaller one with bounded gaps in the internal plane. Equal radii work
in either direction. -/
theorem relativelyDense_strict (hs : R < s) (hsr : s ≤ r) (hne : (r, x) ≠ (s, y)) :
    RelativelyDense {u | ∃ a : Label, weight a = 0 ∧ u = internal a ∧
      T (2 * proj a - x) < r ∧ s < T (2 * proj a - y)} := by
  have hc (w : ℂ) : Continuous (fun z ↦ T (z - w)) :=
    continuous_threshold.comp (continuous_id.sub continuous_const)
  exact relativelyDense_internal ((isOpen_lt (hc x) continuous_const).inter
    (isOpen_lt continuous_const (hc y))) (exists_strict_point hs hsr hne)

theorem relativelyDense_sdiff (hs : R < s) (hsr : s ≤ r) (hne : (r, x) ≠ (s, y)) :
    RelativelyDense (row r x \ row s y) := by
  apply (relativelyDense_strict hs hsr hne).mono
  rintro _ ⟨a, ha, rfl, hx, hy⟩
  exact ⟨⟨a, ha, rfl, hx.le⟩, fun hm ↦ hy.not_ge ((internal_mem_row_iff ha).mp hm)⟩

theorem not_relativelyDense_of_bounded (h : Bornology.IsBounded E) : ¬ RelativelyDense E := by
  obtain ⟨B, hB⟩ := h.exists_norm_le
  rintro ⟨d, -, hd⟩
  let z : ℂ := ((B + d + 1 : ℝ) : ℂ)
  obtain ⟨w, hw, hdist⟩ := hd z
  have hz : B + d + 1 ≤ ‖z‖ := by
    rw [show z = _ from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  linarith [norm_sub_norm_le z w, hB w hw]

/-- A strict test remains after erasing any set with arbitrarily large holes. -/
theorem exists_strict_test_outside (hr : R < r) (hs : R < s) (hne : (r, x) ≠ (s, y))
    (hE : ¬ RelativelyDense E) :
    ∃ a : Label, weight a = 0 ∧ internal a ∉ E ∧
      (T (2 * proj a - x) < r ∧ s < T (2 * proj a - y) ∨
       T (2 * proj a - y) < s ∧ r < T (2 * proj a - x)) := by
  by_contra h
  apply hE
  rcases le_total s r with hsr | hrs
  · apply (relativelyDense_strict hs hsr hne).mono
    rintro _ ⟨a, ha, rfl, ht⟩
    exact by_contra fun he ↦ h ⟨a, ha, he, Or.inl ht⟩
  · apply (relativelyDense_strict hr hrs hne.symm).mono
    rintro _ ⟨a, ha, rfl, ht⟩
    exact by_contra fun he ↦ h ⟨a, ha, he, Or.inr ht⟩

/-- Distinct radius-offset pairs admit a strict separating test beyond any crop. -/
theorem exists_strict_test (hr : R < r) (hs : R < s) (hne : (r, x) ≠ (s, y)) (H : ℝ) :
    ∃ a : Label, weight a = 0 ∧ H ≤ ‖internal a‖ ∧
      (T (2 * proj a - x) < r ∧ s < T (2 * proj a - y) ∨
       T (2 * proj a - y) < s ∧ r < T (2 * proj a - x)) := by
  obtain ⟨a, ha, hout, ht⟩ := exists_strict_test_outside hr hs hne
    (not_relativelyDense_of_bounded (isBounded_ball (x := (0 : ℂ)) (r := H)))
  exact ⟨a, ha, by simpa using hout, ht⟩

/-- Even a partial row determines both parameters if the erased set has large holes. -/
theorem eq_of_row_sdiff_eq (hr : R < r) (hs : R < s) (hE : ¬ RelativelyDense E)
    (he : row r x \ E = row s y \ E) : r = s ∧ x = y := by
  suffices (r, x) = (s, y) from Prod.mk.inj this
  by_contra hne
  obtain ⟨a, ha, hout, ht⟩ := exists_strict_test_outside hr hs hne hE
  have h := Set.ext_iff.mp he (internal a)
  simp only [mem_sdiff, internal_mem_row_iff ha, closedSublevel, mem_ofPred_eq, hout,
    not_false_eq_true, and_true] at h
  rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h₂.not_ge (h.mp h₁.le)
  · exact h₂.not_ge (h.mpr h₁.le)

theorem eq_of_row_eq (hr : R < r) (hs : R < s) (he : row r x = row s y) :
    r = s ∧ x = y :=
  eq_of_row_sdiff_eq hr hs (not_relativelyDense_of_bounded Bornology.isBounded_empty)
    (by rw [he])

end TDCSG.Walls.OrbitRow
