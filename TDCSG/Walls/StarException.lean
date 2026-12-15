/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarExceptionField

/-!
# A countable dense set of exceptional radii

Minimum placement radii for two distinct sites meet every open interval
above the first radius. At each such minimum a chart contains that pair
only finitely many times.
-/

@[expose] public section

open TDCSG.Walls.OrbitMeter
open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Walls.StarModel

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

/-- Least radius allowing two infinite orbits at the specified displacement. -/
def PairPrice (a : Label) (r : ℝ) : Prop :=
  IsLeast (range fun p : ℂ ↦ max (T p) (T (p + 2 * proj a))) r

variable {r s : ℝ} {a : Label} {x : ℂ}

private theorem pair_bound (a : Label) (p : ℂ) (r : ℝ) :
    (∀ b ∈ ({0, a} : Set Label), T (p + 2 * proj b) ≤ r) ↔
      max (T p) (T (p + 2 * proj a)) ≤ r := by
  simp [max_le_iff]

theorem pairPrice_iff : PairPrice a r ↔ IsLeast (placementRadii {0, a}) r := by
  constructor
  · rintro ⟨⟨p, rfl⟩, h⟩
    refine ⟨⟨p, (pair_bound a p _).mpr le_rfl⟩, ?_⟩
    rintro s ⟨q, hq⟩
    exact (h (mem_range_self q)).trans ((pair_bound a q s).mp hq)
  · rintro ⟨⟨p, hp⟩, h⟩
    have hle (q : ℂ) : r ≤ max (T q) (T (q + 2 * proj a)) :=
      h ⟨q, (pair_bound a q _).mpr le_rfl⟩
    refine ⟨⟨p, le_antisymm ((pair_bound a p r).mp hp) (hle p)⟩, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hle q

theorem exists_pairPrice (a : Label) : ∃ r, PairPrice a r := by
  obtain ⟨r, h⟩ := exists_placement_minimum ((finite_singleton a).insert 0)
    ⟨0, mem_insert ..⟩
  exact ⟨r, pairPrice_iff.mpr h⟩

private theorem pair_labelOccurrences (a : Label) (S : Set ℂ) :
    labelOccurrences {0, a} S = {u | u ∈ S ∧ internal a + u ∈ S} := by
  have h₀ : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  ext u
  simp [labelOccurrences, h₀]

/-- At an attained minimum, the two prescribed occupied sites alone prevent
repetition in chart zero. -/
theorem PairPrice.obstruction (h : PairPrice a r) (hr : R < r) (ha : weight a = 0)
    (hx : T x ≤ r) (hy : T (x + 2 * proj a) ≤ r) :
    ¬ IsRepetitive (sample x 0 r) ∧
      {u | u ∈ sample x 0 r ∧ internal a + u ∈ sample x 0 r}.Finite := by
  have hf := (finite_singleton a).insert (0 : Label)
  have hm := finite_labelOccurrences hr hx 0 hf ⟨0, mem_insert ..⟩ (by simp [ha])
    (pairPrice_iff.mp h)
  rw [← pair_labelOccurrences]
  refine ⟨not_repetitive_of_finite_labelOccurrences hf ⟨0, ?_⟩ hm, hm⟩
  intro b hb
  rw [add_zero, internal_mem_sample_iff hr hx 0 (by
    rcases hb with rfl | rfl
    · exact map_zero _
    · exact ha), endpoint_zero_index]
  exact (pair_bound a x r).mpr (max_le hx hy) b hb

private theorem long_pair (hr : R ≤ r) (hrs : r < s) :
    ∃ (a : Label) (x : ℂ), weight a = 0 ∧ diam (closedSublevel r) < ‖2 * proj a‖ ∧
      max (T x) (T (x + 2 * proj a)) < s := by
  obtain ⟨u, hru, hus⟩ := exists_between hrs
  let D := diam (closedSublevel r)
  have hdiam : D < diam (closedSublevel u) :=
    (lt_add_of_pos_right _ (mul_pos two_pos (sub_pos.mpr hru))).trans_le
      (diam_closedSublevel_add_le hr hru)
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ closedSublevel u, ∃ y ∈ closedSublevel u, D < dist x y := by
    by_contra! h
    exact hdiam.not_ge (diam_le_of_forall_dist_le diam_nonneg h)
  have ho : IsOpen {z | D < dist x z ∧ T z < s} :=
    (isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
      (isOpen_lt continuous_threshold continuous_const)
  obtain ⟨_, -, hd⟩ := relativelyDense_chart x 0 ho
    ⟨y, hxy, (show T y ≤ u from hy).trans_lt hus⟩
  obtain ⟨_, ⟨a, ha, -, hdist, ht⟩, -⟩ := hd 0
  rw [endpoint_zero_index, dist_comm, dist_eq_norm, add_sub_cancel_left] at hdist
  rw [endpoint_zero_index] at ht
  exact ⟨a, x, ha, hdist, max_lt ((show T x ≤ u from hx).trans_lt hus) ht⟩

/-- Every interval above the first radius contains a two-site minimum
with a genuine displacement and only finitely many occurrences. -/
theorem exceptional_pair_between (hr : R ≤ r) (hrs : r < s) :
    ∃ t ∈ Ioo r s, ∃ x : ℂ, T x ≤ t ∧ ¬ IsRepetitive (sample x 0 t) ∧
      ∃ a : Label, weight a = 0 ∧ proj a ≠ 0 ∧ PairPrice a t ∧ T (x + 2 * proj a) ≤ t ∧
        {u | u ∈ sample x 0 t ∧ internal a + u ∈ sample x 0 t}.Finite := by
  obtain ⟨a, y, ha, hd, hy⟩ := long_pair hr hrs
  have hne : proj a ≠ 0 := by
    intro h
    rw [h, mul_zero, norm_zero] at hd
    exact hd.not_ge diam_nonneg
  obtain ⟨t, ht⟩ := exists_pairPrice a
  obtain ⟨x, he⟩ := ht.1
  have hts : t < s := (ht.2 (mem_range_self y)).trans_lt hy
  obtain ⟨hx, hx'⟩ := max_le_iff.mp he.le
  have hrt : r < t := by
    by_contra! h
    have hle := dist_le_diam_of_mem (isBounded_closedSublevel r) (hx.trans h) (hx'.trans h)
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left] at hle
    exact hd.not_ge hle
  obtain ⟨hbad, hf⟩ := ht.obstruction (hr.trans_lt hrt) ha hx hx'
  exact ⟨t, ⟨hrt, hts⟩, x, hx, hbad, a, ha, hne, ht, hx', hf⟩

/-- The exceptional radii form a countable dense subset of the ray
above the first infinite-orbit radius. -/
theorem exceptional_spectrum :
    {r | Exceptional r}.Countable ∧ closure {r | Exceptional r} = Ici R := by
  refine ⟨countable_exceptional, Subset.antisymm
    (closure_minimal (fun _ h ↦ h.1.le) isClosed_Ici) ?_⟩
  intro r hr
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨t, ⟨hrt, hte⟩, x, hx, hi, -⟩ := exceptional_pair_between hr (lt_add_of_pos_right r hε)
  refine ⟨t, ⟨lt_of_le_of_lt hr hrt, x, hx, 0, hi⟩, ?_⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hrt)]
  linarith

end TDCSG.Walls.StarModel
