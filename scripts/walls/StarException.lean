/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.StarException
import TDCSG.Walls.StarModelControls

open Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel

namespace TDCSG.StarExceptionReview

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r s : ℝ} {x : ℂ} {A : Set Label}

-- A one-site request always has its first physical placement at criticality.
theorem singleton_minimum (a : Label) : IsLeast (placementRadii {a}) R := by
  have h₀ : T 0 ≤ R := zero_mem_closedSublevel le_rfl
  refine ⟨⟨-(2 * proj a), ?_⟩, ?_⟩
  · simpa
  · rintro s ⟨p, hp⟩
    exact (isLeast_seedThreshold five_radii).2 (mem_range_self (p + 2 * proj a)) |>.trans
      (hp a (mem_singleton _))

-- A minimizing pattern is absent from every repetitive chart at that radius,
-- and is relatively dense in every eligible chart at every larger radius.
theorem absent_then_dense (hr : R < r) (hf : A.Finite) (hn : A.Nonempty)
    (hw : ∀ a ∈ A, weight a = 0) (hm : IsLeast (placementRadii A) r)
    (hx : T x ≤ r) {i : Fin 5} (hi : IsRepetitive (sample x i r)) :
    labelOccurrences A (sample x i r) = ∅ ∧
      ∀ s > r, ∀ y, T y ≤ s → ∀ j, RelativelyDense (labelOccurrences A (sample y j s)) := by
  refine ⟨not_nonempty_iff_eq_empty.mp fun ho ↦ ?_, fun s hs _ hy j ↦
    relativelyDense_labelOccurrences (hr.trans hs) hy j hf hw hm.1 hs⟩
  exact not_repetitive_of_finite_labelOccurrences hf ho
    (finite_labelOccurrences hr hx i hf hn hw hm) hi

-- The two opposite tips from the explicit chart realize the global pair minimum.
theorem pair_price_four : PairPrice (-cosetOffset) 4 := by
  have h₀ : internal 0 = 0 := (internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)
  have he : labelOccurrences {0, -cosetOffset} (sample 5 0 4) = {0} := by
    ext t
    simpa [labelOccurrences, h₀, internal_neg, sub_eq_add_neg, add_comm] using unique_pair_four t
  apply pairPrice_iff.mpr
  apply (finite_labelOccurrences_iff critical_lt_four threshold_five.le
    ((finite_singleton (-cosetOffset)).insert 0) ⟨0, mem_insert ..⟩
    (by simp [weight_cosetOffset]) (i := 0) (by rw [he]; exact singleton_nonempty _)).mp
  rw [he]
  exact finite_singleton _

-- Both behaviours occur for the same displacement in every interval.
theorem contrast_between (hr : R ≤ r) (hrs : r < s) :
    ∃ t ∈ Ioo r s, ∃ a : Label, weight a = 0 ∧ proj a ≠ 0 ∧ PairPrice a t ∧
      (∃ x : ℂ, (orbit 5 5 t t x).Infinite ∧ ¬ IsRepetitive (sample x 0 t)) ∧
      ∃ y : ℂ, T y < t ∧ ∀ i, IsRepetitive (sample y i t) ∧
        labelOccurrences {0, a} (sample y i t) = ∅ := by
  obtain ⟨t, ht, x, hx, hn, a, ha, hne, hm, -⟩ := exceptional_pair_between hr hrs
  have hrt := hr.trans_lt ht.1
  obtain ⟨y, hy, h⟩ := exists_uniform_repetitive hrt
  refine ⟨t, ht, a, ha, hne, hm, ⟨x, (infinite_orbit_iff_seedThreshold_le five_radii).mpr hx, hn⟩,
    y, hy, fun i ↦ ⟨h t le_rfl i, ?_⟩⟩
  exact (absent_then_dense hrt ((finite_singleton a).insert 0) ⟨0, mem_insert ..⟩
    (by simp [ha]) (pairPrice_iff.mp hm) hy.le (h t le_rfl i)).1

-- Transcendental radii are a seed-independent control in every chart.
theorem transcendental_control (hr : R < r) (ha : ¬ IsAlgebraic ℚ r)
    (hi : (orbit 5 5 r r x).Infinite) (i : Fin 5) :
    IsRepetitive (sample x i r) :=
  repetitive_of_not_isAlgebraic hr ha
    ((infinite_orbit_iff_seedThreshold_le five_radii).mp hi) i

-- The same dense set of seeds works at every eligible radius.
theorem uniform_control :
    Dense {x : ℂ | ∀ r, R < r → (orbit 5 5 r r x).Infinite →
      ∀ i, IsRepetitive (sample x i r)} := by
  apply dense_repetitive_seeds.mono
  intro x h r hr hi
  exact h r hr ((infinite_orbit_iff_seedThreshold_le five_radii).mp hi)

#print axioms exists_placement_minimum
#print axioms relativelyDense_labelOccurrences
#print axioms placement_contact
#print axioms finite_labelOccurrences
#print axioms finite_labelOccurrences_iff
#print axioms not_repetitive_of_finite_labelOccurrences
#print axioms minimum_of_not_repetitive
#print axioms exceptional_iff_minimum
#print axioms placement_enclosing
#print axioms placement_field
#print axioms field_of_not_repetitive
#print axioms repetitive_of_not_isAlgebraic
#print axioms repetitive_of_not_mem_field
#print axioms countable_exceptional_pairs
#print axioms countable_exceptional
#print axioms dense_repetitive_seeds
#print axioms exists_uniform_repetitive
#print axioms pairPrice_iff
#print axioms exists_pairPrice
#print axioms PairPrice.obstruction
#print axioms exceptional_pair_between
#print axioms exceptional_spectrum
#print axioms singleton_minimum
#print axioms absent_then_dense
#print axioms pair_price_four
#print axioms contrast_between
#print axioms transcendental_control
#print axioms uniform_control

end TDCSG.StarExceptionReview
