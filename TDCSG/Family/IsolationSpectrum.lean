/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FiniteIsolatedRadii
public import TDCSG.Family.FrameSet
public import TDCSG.Family.RepeatWord
public import TDCSG.Family.ShiftWord

/-!
# Accumulation of finite isolation radii

Finite isolation radii accumulate from both sides at each radius where the two-disk group is
infinite. At a finite-group radius there is a neighborhood without any other isolation radius.
-/

@[expose] public section

open Metric Set
open TDCSG.CriticalRadius

namespace TDCSG.Family

/-- The positive radii at which some point is isolated by finitely many disk tests. -/
def isolatedRadii (n : ℕ) : Set ℝ := {r | 0 < r ∧ ∃ p : ℂ, FinitelyIsolated n r p}

/-- At an infinite-group radius, every interval starting there contains an isolation radius. -/
theorem exists_isolatedRadius_between_right_of_infinite {n : ℕ} {r a : ℝ}
    (hr : Infinite (GG n n r r)) (ha : r < a) :
    ∃ b ∈ isolatedRadii n, r < b ∧ b < a := by
  have hn := order_ne_zero_of_nonempty (n := n) ⟨r, hr⟩
  have hrpos : 0 < r := zero_lt_one.trans_le (one_le_of_mem_infiniteRadii hr)
  obtain ⟨p, v, w, hv, hvlt, hw, ht⟩ := exists_small_translation_word hr (sub_pos.2 ha)
  obtain ⟨b, hrb, hb, q, hq⟩ := exists_finitelyIsolated_of_translation hn hrpos.le hv hw ht
  exact ⟨b, ⟨hrpos.trans hrb, q, hq⟩, hrb, hb.trans_lt (by linarith)⟩

/-- At an infinite-group radius, every interval ending there contains an isolation radius. -/
theorem exists_isolatedRadius_between_left_of_infinite {n : ℕ} {r a : ℝ}
    (hr : Infinite (GG n n r r)) (ha : a < r) :
    ∃ b ∈ isolatedRadii n, a < b ∧ b < r := by
  have hn := order_ne_zero_of_nonempty (n := n) ⟨r, hr⟩
  have hrpos : 0 < r := zero_lt_one.trans_le (one_le_of_mem_infiniteRadii hr)
  let c := max 0 a
  have hc : c < r := max_lt hrpos ha
  by_cases hfin : Finite (GG n n c c)
  · obtain ⟨w, s, p, _, hs, hw, hnot⟩ := exists_word_valid_between_finite_infinite hfin hr
    obtain ⟨b, hcb, hbs, q, hq⟩ := exists_finitelyIsolated_of_word_gap hn (le_max_left 0 a)
      hw hnot
    exact ⟨b, ⟨(le_max_left 0 a).trans_lt hcb, q, hq⟩, (le_max_right 0 a).trans_lt hcb,
      hbs.trans_lt hs⟩
  · obtain ⟨b, hb, hcb, hbr⟩ :=
      exists_isolatedRadius_between_right_of_infinite (not_finite_iff_infinite.1 hfin) hc
    exact ⟨b, hb, (le_max_right 0 a).trans_lt hcb, hbr⟩

/-- At a finite-group radius, no other isolation radii occur in a sufficiently small
neighborhood. -/
theorem exists_ball_eq_of_mem_isolatedRadii_of_finite {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    (hf : Finite (GG n n r r)) :
    ∃ ε > 0, ∀ b ∈ isolatedRadii n, b ∈ ball r ε → b = r := by
  have hall (p : ℂ) : (orbit n n r r p).Finite := by
    by_contra h
    exact not_finite_iff_infinite.2 (infinite_GG_of_infinite_orbit h) hf
  obtain ⟨s, hs, hfin⟩ := exists_lt_finite_GG_of_forall_finite_orbit hall
  let T := (isolatedRadii n ∩ Iic s) \ {r}
  have hT : T.Finite := (finite_isolatedRadii_le_of_finite hn hfin).subset
    (fun _ h ↦ ⟨h.1.2, h.1.1⟩)
  have hrT : r ∈ Tᶜ := by simp [T]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl r hrT
  refine ⟨min δ (s - r), lt_min hδ (sub_pos.2 hs), fun b hb hdist ↦ ?_⟩
  by_contra hne
  have hbdist : dist b r < δ := hdist.trans_le (min_le_left _ _)
  have hbs : b ≤ s := by
    have hnear : dist b r < s - r := hdist.trans_le (min_le_right _ _)
    rw [Real.dist_eq] at hnear
    linarith [(abs_lt.1 hnear).2]
  exact (hball hbdist) ⟨⟨hb, hbs⟩, hne⟩

/-- The infinite-group radii are exactly the right accumulation points of the isolation radii. -/
theorem infinite_GG_iff_isolatedRadii_accumulate_right {n : ℕ} (hn : n ≠ 0) {r : ℝ} :
    Infinite (GG n n r r) ↔ ∀ a > r, ∃ b ∈ isolatedRadii n, r < b ∧ b < a := by
  refine ⟨fun hr _ ha ↦ exists_isolatedRadius_between_right_of_infinite hr ha, fun h ↦ ?_⟩
  apply not_finite_iff_infinite.1
  intro hf
  obtain ⟨ε, hε, he⟩ := exists_ball_eq_of_mem_isolatedRadii_of_finite hn hf
  obtain ⟨b, hb, hrb, hbr⟩ := h (r + ε) (lt_add_of_pos_right r hε)
  have hball : b ∈ ball r ε := by
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hrb)]
    linarith
  exact hrb.ne' (he b hb hball)

/-- The infinite-group radii are exactly the left accumulation points of the isolation radii. -/
theorem infinite_GG_iff_isolatedRadii_accumulate_left {n : ℕ} (hn : n ≠ 0) {r : ℝ} :
    Infinite (GG n n r r) ↔ ∀ a < r, ∃ b ∈ isolatedRadii n, a < b ∧ b < r := by
  refine ⟨fun hr _ ha ↦ exists_isolatedRadius_between_left_of_infinite hr ha, fun h ↦ ?_⟩
  apply not_finite_iff_infinite.1
  intro hf
  obtain ⟨ε, hε, he⟩ := exists_ball_eq_of_mem_isolatedRadii_of_finite hn hf
  obtain ⟨b, hb, hrb, hbr⟩ := h (r - ε) (sub_lt_self r hε)
  have hball : b ∈ ball r ε := by
    rw [mem_ball, dist_comm, Real.dist_eq, abs_of_pos (sub_pos.2 hbr)]
    linarith
  exact hbr.ne (he b hb hball)

/-- For a group with a critical threshold, the isolation radii accumulate from the right
exactly at and above that threshold. -/
theorem isolatedRadii_accumulate_right_iff_criticalRadius_le {n : ℕ}
    (hne : (infiniteRadii n).Nonempty) {r : ℝ} :
    (∀ a > r, ∃ b ∈ isolatedRadii n, r < b ∧ b < a) ↔ criticalRadius n ≤ r := by
  rw [← infinite_GG_iff_isolatedRadii_accumulate_right (order_ne_zero_of_nonempty hne),
    ← mem_infiniteRadii, infiniteRadii_eq_Ici hne, mem_Ici]

/-- For a group with a critical threshold, the isolation radii accumulate from the left
exactly at and above that threshold. -/
theorem isolatedRadii_accumulate_left_iff_criticalRadius_le {n : ℕ}
    (hne : (infiniteRadii n).Nonempty) {r : ℝ} :
    (∀ a < r, ∃ b ∈ isolatedRadii n, a < b ∧ b < r) ↔ criticalRadius n ≤ r := by
  rw [← infinite_GG_iff_isolatedRadii_accumulate_left (order_ne_zero_of_nonempty hne),
    ← mem_infiniteRadii, infiniteRadii_eq_Ici hne, mem_Ici]

end TDCSG.Family

end
