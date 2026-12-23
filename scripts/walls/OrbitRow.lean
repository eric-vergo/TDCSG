/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls

open Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel

namespace TDCSG.OrbitRowReview

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5
local notation "O" => orbit 5 5

variable {r s : ℝ} {x y u v : ℂ} {i j : Fin 5}

-- All rows, even those with distant offsets, come from actual infinite orbits.
theorem real_chart (hr : R < r) (x : ℂ) :
    ∃ y u, (O r r y).Infinite ∧ row r x = (fun z ↦ z + u) '' sample y 0 r := by
  obtain ⟨b, -, ht, he⟩ := exists_sample hr x
  exact ⟨_, _, (infinite_orbit_iff_seedThreshold_le five_radii).mpr ht.le, he⟩

theorem crop_measurable (r : ℝ) (c : ℂ) (H : ℝ) (S : Set ℂ) :
    MeasurableSet {x | row r x ∩ closedBall c H = S} := by
  change MeasurableSet ((fun x : ℂ ↦ (r, x)) ⁻¹'
    {p : ℝ × ℂ | row p.1 p.2 ∩ closedBall c H = S})
  exact (measurableSet_row_inter (closedBall c H) S).preimage
    ((measurable_const (a := r)).prodMk measurable_id)

-- Strict separation cannot include the first radius on both sides.
theorem no_strict_at_first (x y : ℂ) (a : Label) :
    ¬ ((T (2 * proj a - x) < R ∧ R < T (2 * proj a - y)) ∨
       (T (2 * proj a - y) < R ∧ R < T (2 * proj a - x))) := by
  have hl (z : ℂ) : R ≤ T z := (isLeast_seedThreshold five_radii).2 (mem_range_self z)
  exact fun h ↦ h.elim (fun t ↦ (hl _).not_gt t.1) (fun t ↦ (hl _).not_gt t.1)

-- The smaller chart can be contained in the larger one. Erasing exactly
-- the relatively dense excess leaves two identical, relatively dense records.
theorem wrong_direction (hr : R < r) (hrs : r < s) (hx : T x ≤ r) (i : Fin 5) :
    sample x i r ⊂ sample x i s ∧
    ∃ E : Set ℂ, RelativelyDense E ∧ sample x i r \ E = sample x i s \ E ∧
      RelativelyDense (sample x i s \ E) := by
  have hs := hr.trans hrs
  have hy := hx.trans hrs.le
  have hsub : sample x i r ⊆ sample x i s := by
    rintro _ ⟨a, ha, rfl, hm⟩
    exact (internal_mem_sample_iff hs hy i ha).mpr
      (((endpoint_mem_orbit_iff hr hx i ha).mp hm).trans hrs.le)
  have hd : RelativelyDense (sample x i s \ sample x i r) := by
    rw [sample_eq_row hs hy, sample_eq_row hr hx]
    exact relativelyDense_sdiff hr hrs.le (fun he ↦ hrs.ne' (Prod.mk.inj he).1)
  have he : sample x i s \ (sample x i s \ sample x i r) = sample x i r := by
    exact Set.ext fun z ↦ by
      simp only [mem_sdiff]
      exact ⟨fun h ↦ by_contra fun hn ↦ h.2 ⟨h.1, hn⟩,
        fun h ↦ ⟨hsub h, fun hn ↦ hn.2 h⟩⟩
  refine ⟨⟨hsub, fun h ↦ ?_⟩, _, hd, ?_, ?_⟩
  · obtain ⟨_, -, hb⟩ := hd
    obtain ⟨_, ⟨hz, hn⟩, -⟩ := hb 0
    exact hn (h hz)
  · rw [he]
    exact Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hn ↦ hn.2 h⟩⟩
  · rw [he]
    exact relativelyDense_sample hr hx i

-- No bounded photograph gives exact radius recovery even at a singular seed.
theorem tip_crop (N : ℝ) :
    ∃ s > 4, sample 5 0 s ∩ closedBall 0 N = sample 5 0 4 ∩ closedBall 0 N ∧
      RelativelyDense (sample 5 0 s \ sample 5 0 4) := by
  obtain ⟨s, hs, h⟩ :=
    TDCSG.Walls.StarMeter.crop_constant_right critical_lt_four threshold_five.le 0 0 N
  refine ⟨s, hs, h _ ⟨hs.le, le_rfl⟩, ?_⟩
  rw [sample_eq_row (critical_lt_four.trans hs) (threshold_five.le.trans hs.le),
    sample_eq_row critical_lt_four threshold_five.le]
  exact relativelyDense_sdiff critical_lt_four hs.le (fun he ↦ hs.ne' (Prod.mk.inj he).1)

-- The complementary observation determines the entire tip chart and orbit.
theorem erased_disk (hs : R < s) (hy : T y ≤ s) (c : ℂ) (N : ℝ)
    (he : (fun z ↦ z + u) '' sample 5 0 4 \ closedBall c N =
      (fun z ↦ z + v) '' sample y j s \ closedBall c N) :
    (fun z ↦ z + u) '' sample 5 0 4 = (fun z ↦ z + v) '' sample y j s ∧
      4 = s ∧ O 4 4 5 = O s s y :=
  recover critical_lt_four hs threshold_five.le hy
    (not_relativelyDense_of_bounded isBounded_closedBall) he

-- A whole half-plane may also be erased.
theorem erased_half_plane (hr : R < r) (hs : R < s) (hx : T x ≤ r) (hy : T y ≤ s)
    (he : (fun z ↦ z + u) '' sample x i r \ {z | z.re ≤ 0} =
      (fun z ↦ z + v) '' sample y j s \ {z | z.re ≤ 0}) :
    r = s ∧ O r r x = O s s y := by
  have hn : ¬ RelativelyDense {z | z.re ≤ 0} := by
    rintro ⟨B, -, h⟩
    obtain ⟨z, hz, hd⟩ := h ((B + 1 : ℝ) : ℂ)
    have hle := (Complex.re_le_norm _).trans hd
    rw [Complex.sub_re, Complex.ofReal_re] at hle
    exact (show z.re ≤ 0 from hz).not_gt (by linarith)
  exact (recover hr hs hx hy hn he).2

-- The five translated charts match simultaneously, including at the tips.
theorem opposite_tips :
    ∃ k : Fin 5, ∀ i : Fin 5, ∃ b : Label, weight b = 0 ∧
      (fun z ↦ z + internal b) '' sample (-5) i 4 = sample 5 (i + k) 4 := by
  apply samples_of_mem_orbit critical_lt_four threshold_five.le
  refine (mem_orbit_iff critical_lt_four threshold_five.le _).mpr
    ⟨by rw [seedThreshold_neg, threshold_five], 0, -cosetOffset, ?_, ?_⟩
  · rw [map_neg, weight_cosetOffset, neg_zero]
  · rw [endpoint_zero_index, map_neg, proj_cosetOffset]
    norm_num

-- Agreement of the actual occupation bits on the finite menu recovers the class.
theorem compact_classes {ι : Type*} [Finite ι] {K : ι → Set (ℝ × ℂ)}
    (hc : ∀ i, IsCompact (K i)) (hr : ∀ i, ∀ p ∈ K i, R < p.1)
    (hd : Pairwise fun i j ↦ Disjoint (K i) (K j)) (H : ℝ) :
    ∃ n : ℕ, ∃ a : Fin n → Label, (∀ l, weight (a l) = 0 ∧ H ≤ ‖internal (a l)‖) ∧
      ∀ i j, ∀ p ∈ K i, ∀ q ∈ K j,
        (∀ l, internal (a l) ∈ row p.1 p.2 ↔ internal (a l) ∈ row q.1 q.2) → i = j := by
  obtain ⟨n, a, ha, hm⟩ := exists_strict_menu hc hr hd H
  refine ⟨n, a, ha, fun i j p hp q hq h ↦ ?_⟩
  by_contra hij
  obtain ⟨l, ht⟩ := hm i j hij p hp q hq
  have he := h l
  rw [internal_mem_row_iff (ha l).1, internal_mem_row_iff (ha l).1] at he
  rcases ht with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact hy.not_ge (he.mp hx.le)
  · exact hx.not_ge (he.mpr hy.le)

#print axioms real_chart
#print axioms crop_measurable
#print axioms no_strict_at_first
#print axioms wrong_direction
#print axioms tip_crop
#print axioms erased_disk
#print axioms erased_half_plane
#print axioms opposite_tips
#print axioms compact_classes
#print axioms internal_mem_row_iff
#print axioms isClosed_mem_row
#print axioms measurableSet_row_inter
#print axioms relativelyDense_strict
#print axioms relativelyDense_sdiff
#print axioms not_relativelyDense_of_bounded
#print axioms exists_strict_test_outside
#print axioms exists_strict_test
#print axioms eq_of_row_sdiff_eq
#print axioms eq_of_row_eq
#print axioms sample_eq_row
#print axioms translate_row
#print axioms exists_sample
#print axioms sample_recenter
#print axioms samples_of_mem_orbit
#print axioms eq_or_relativelyDense_sdiff
#print axioms recover
#print axioms orbit_eq_iff
#print axioms exists_strict_menu_outside
#print axioms exists_strict_menu

end TDCSG.OrbitRowReview
