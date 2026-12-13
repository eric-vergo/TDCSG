/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Folding
public import TDCSG.Physics.Cloud
public import TDCSG.Supercritical.FiveEndpoint
import all TDCSG.Physics.CloudGlobal
import TDCSG.Family.ShiftWord

/-!
# Orbit information retained by the folding charts

Every chart differs from the common origin shift by an unrestricted
translation word. Disk validity of the transition is a separate condition.
-/

@[expose] public section

open TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical

namespace TDCSG.Five.Label

open Cyc

local notation "E" => embed pointE
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

private theorem pow_offset (n : ℕ) : ∃ x ∈ O, 1 - zeta ^ n = E * x := by
  have hz : zeta ∈ O := Algebra.subset_adjoin (Set.mem_singleton _)
  have he : E = zeta - zeta ^ 2 := by simp [pointE, embed, sub_eq_add_neg]
  induction n with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx, h⟩ := ih
    refine ⟨x + zeta ^ 4 * zeta ^ n, add_mem hx (mul_mem (pow_mem hz _) (pow_mem hz _)), ?_⟩
    rw [mul_add, ← h, he, pow_succ]
    linear_combination (zeta - 1) * zeta ^ n * zeta_pow_five

/-- The translation relative to the common origin shift is an affine word. -/
theorem foldChart_word (a : Label) :
    ∃ w, ∀ x, globalWord 5 w (x - 5) = foldChart a x := by
  choose t ht he using pow_offset
  have hm : (∑ i, (a i : ℂ) * t i.val) ∈ O :=
    sum_mem fun i _ ↦ mul_mem (intCast_mem _ _) (ht _)
  have h : E * (∑ i, (a i : ℂ) * t i.val) = (weight a : ℂ) - proj a := by
    change _ = ((∑ i, a i : ℤ) : ℂ) - ∑ i, (a i : ℂ) * zeta ^ i.val
    rw [Int.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, ← he]
    ring
  obtain ⟨w, hw⟩ := exists_globalWord_form 0 hm
  refine ⟨w, fun x ↦ ?_⟩
  rw [hw, pow_zero, mul_assoc (2 : ℂ) E, h, foldChart]
  ring

private theorem transition (a b : Label) (w : List Letter) :
    ∃ v, ∀ x, globalWord 5 v (foldChart a x) =
      foldChart b (globalWord 5 w (x - 5) + 5) := by
  obtain ⟨s, hs⟩ := foldChart_word a
  obtain ⟨t, ht⟩ := foldChart_word b
  refine ⟨s.reverse.map inverseLetter ++ w ++ t, fun x ↦ ?_⟩
  rw [globalWord_append, globalWord_append, ← hs, globalWord_reverse_inverse,
    ← ht, add_sub_cancel_right]

private theorem global_iff (a b : Label) (x y : ℂ) :
    (∃ w, globalWord 5 w (foldChart a x) = foldChart b y) ↔
      ∃ w, globalWord 5 w (x - 5) = y - 5 := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨s, hs⟩ := foldChart_word a
    obtain ⟨t, ht⟩ := foldChart_word b
    refine ⟨s ++ w ++ t.reverse.map inverseLetter, ?_⟩
    rw [globalWord_append, globalWord_append, hs, hw, ← ht, globalWord_reverse_inverse]
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv⟩ := transition a b w
    exact ⟨v, by rw [hv, hw, sub_add_cancel]⟩

variable {k : ℕ} {r : ℝ} {a b : Label} {x y : ℂ}

/-- A valid representative agrees on the entire plane with the prescribed
change of charts composed with the chosen unrestricted word. -/
theorem foldChart_valid_word (hr : necklaceRadius 5 ≤ r)
    (ha : FoldValid k r a x) (hb : FoldValid k r b y)
    {w : List Letter} (hw : globalWord 5 w (x - 5) = y - 5) :
    ∃ v, WordValid 5 r v (foldChart a x) (foldChart a x) ∧
      ∀ z, globalWord 5 v (foldChart a z) = foldChart b (globalWord 5 w (z - 5) + 5) := by
  obtain ⟨t, ht⟩ := transition a b w
  obtain ⟨v, hv, he⟩ := valid_word_of_mem_closedUnion hr ha.mem_closedUnion t
    (by rw [ht, hw, sub_add_cancel]; exact hb.mem_closedUnion)
  exact ⟨v, hv, fun z ↦ (he _).trans (ht z)⟩

theorem foldChart_orbit_iff (hr : necklaceRadius 5 ≤ r)
    (ha : FoldValid k r a x) (hb : FoldValid k r b y) :
    foldChart b y ∈ orbit 5 5 r r (foldChart a x) ↔
      ∃ w, globalWord 5 w (x - 5) = y - 5 := by
  constructor
  · intro h
    obtain ⟨w, -, hw⟩ := exists_valid_of_mem h
    exact (global_iff a b x y).mp ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv, he⟩ := foldChart_valid_word hr ha hb hw
    have he' := he x
    rw [hw, sub_add_cancel] at he'
    rw [← he', ← IntervalWalk.applyWord_eq_globalWord_of_valid hv]
    exact applyWord_mem_orbit _ (mem_orbit_self ..)

theorem foldChart_same_orbit (hr : necklaceRadius 5 ≤ r)
    (ha : FoldValid k r a x) (hb : FoldValid k r b x) :
    foldChart b x ∈ orbit 5 5 r r (foldChart a x) :=
  (foldChart_orbit_iff hr ha hb).mpr ⟨[], rfl⟩

/-- Even a single valid starting address detects the exact threshold if all
valid target addresses are tested. -/
theorem FoldValid.classification_iff (ha : FoldValid k r a x) (hr : 0 < r) :
    (∀ b y, FoldValid k r b y →
      (foldChart b y ∈ orbit 5 5 r r (foldChart a x) ↔
        ∃ w, globalWord 5 w (x - 5) = y - 5)) ↔ necklaceRadius 5 ≤ r := by
  refine ⟨fun h ↦ ?_, fun h _ _ hb ↦ foldChart_orbit_iff h ha hb⟩
  apply (orbit_classification_iff hr ha.mem_closedUnion).mp
  intro q
  constructor
  · intro hq
    exact ⟨closure_orbit_subset_closedUnion ha.mem_closedUnion
      (subset_closure hq), global_bound hq⟩
  · rintro ⟨hq, i, t, ht, he⟩
    obtain ⟨b, y, hb, rfl⟩ := (foldChart_image k r q).mpr hq
    obtain ⟨w, hw⟩ := exists_globalWord_form i.val ht
    exact (h b y hb).mpr ((global_iff a b x y).mp ⟨w, (hw _).trans he.symm⟩)

theorem foldChart_classification_iff (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∀ a b x y, FoldValid k r a x → FoldValid k r b y →
      (foldChart b y ∈ orbit 5 5 r r (foldChart a x) ↔
        ∃ w, globalWord 5 w (x - 5) = y - 5)) ↔ necklaceRadius 5 ≤ r := by
  refine ⟨fun h ↦ ?_, fun h _ _ _ _ ha hb ↦ foldChart_orbit_iff h ha hb⟩
  obtain ⟨a, x, ha, -⟩ := (foldChart_image k r leftCenter).mpr (.inl (Metric.mem_closedBall_self
    hr.le))
  exact (ha.classification_iff hr).mp fun b y ↦ h a b x y ha

end TDCSG.Five.Label

end
