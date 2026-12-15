/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarExceptionPattern
public import TDCSG.CriticalRadius.OrbitSphere
import TDCSG.Walls.Observer
import TDCSG.CriticalRadius.SturmianPlacement
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The field of an exceptional fivefold sample

Pull the prefix tests for all sites of a minimizing pattern back to the
same physical base. Their minimum enclosing disk gives both the squared
radius and the minimizing base in the fifth cyclotomic field.
-/

public section

open TDCSG.Walls.FiniteCut TDCSG.Walls.OrbitMeter
open Metric Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label

namespace TDCSG.Walls.StarModel

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r t : ℝ} {p x : ℂ} {i : Fin 5} {A : Set Label}

private theorem tests_at_site (ht : R < t) (htr : t ≤ r) (a : Label)
    (hp : T (p + 2 * proj a) ≤ r) :
    ∃ D : Set ℂ, D.Finite ∧ D ⊆ cyclotomicField 5 ∧ D ⊆ closedBall p r ∧
      ∀ (s : ℝ), t ≤ s → ∀ q : ℂ, D ⊆ closedBall q s → T (q + 2 * proj a) ≤ s := by
  obtain ⟨F, -, -, hw, test⟩ := exists_finite_word_test_five ht
  obtain ⟨W, hW, hcost⟩ := (test r htr _).mp hp
  let D := ⋃ w ∈ W, (fun z ↦ z - 2 * proj a) '' Sturmian.prefixTests 5 w
  have he (s : ℝ) (hs : t ≤ s) (q : ℂ) :
      D ⊆ closedBall q s ↔ ∀ w ∈ W, Continuation.wordCost 5 w (q + 2 * proj a) ≤ s := by
    have hs₀ := ((zero_le_one.trans (one_le_criticalRadius five_radii)).trans ht.le).trans hs
    have hpre : (fun z ↦ z - 2 * proj a) ⁻¹' closedBall q s = closedBall (q + 2 * proj a) s := by
      ext z
      simp only [mem_preimage, mem_closedBall, dist_eq_norm, sub_add_eq_sub_sub, sub_right_comm]
    simp only [D, iUnion_subset_iff, image_subset_iff, hpre,
      Sturmian.wordCost_le_iff_prefixTests hs₀]
  refine ⟨D, (hw W hW).1.biUnion (fun w _ ↦ (Sturmian.finite_prefixTests 5 w).image _),
    ?_, (he r htr p).mpr hcost, fun s hs q hq ↦
      (test s hs _).mpr ⟨W, hW, (he s hs q).mp hq⟩⟩
  intro y hy
  obtain ⟨w, -, z, hz, rfl⟩ := mem_iUnion₂.mp hy
  exact sub_mem (Sturmian.prefixTests_subset (by decide : 5 ≠ 0) w hz)
    (mul_mem (ofNat_mem _ _) (Exterior.proj_mem_cyclotomicField a))

/-- Every minimizing placement above the first radius is a minimum enclosing
centre for finitely many points of the fifth cyclotomic field. -/
theorem placement_enclosing (hr : R < r) (hf : A.Finite)
    (hmin : IsLeast (placementRadii A) r) (hp : ∀ a ∈ A, T (p + 2 * proj a) ≤ r) :
    ∃ D : Set ℂ, D.Finite ∧ D ⊆ cyclotomicField 5 ∧ D ⊆ closedBall p r ∧
      IsLeast {s : ℝ | ∃ q : ℂ, D ⊆ closedBall q s} r := by
  obtain ⟨t, ht, htr⟩ := exists_between hr
  choose! D hD hfield hsub htest using fun a ha ↦ tests_at_site ht htr.le a (hp a ha)
  have hball : (⋃ a ∈ A, D a) ⊆ closedBall p r := iUnion₂_subset hsub
  refine ⟨_, hf.biUnion hD, iUnion₂_subset hfield, hball, ⟨p, hball⟩, ?_⟩
  rintro s ⟨q, hq⟩
  have hle : r ≤ max t s := hmin.2 ⟨q, fun a ha ↦ htest a ha _ (le_max_left ..) q
    ((iUnion₂_subset_iff.mp hq a ha).trans (closedBall_subset_closedBall (le_max_right ..)))⟩
  exact (le_max_iff.mp hle).resolve_left htr.not_ge

/-- The base and the squared minimum are cyclotomic, even without any
weight condition on the prescribed labels. -/
theorem placement_field (hr : R < r) (hf : A.Finite)
    (hmin : IsLeast (placementRadii A) r) (hp : ∀ a ∈ A, T (p + 2 * proj a) ≤ r) :
    (r : ℂ) ^ 2 ∈ cyclotomicField 5 ∧ p ∈ cyclotomicField 5 ∧ IsAlgebraic ℚ r := by
  obtain ⟨D, hd, hk, hsub, hleast⟩ := placement_enclosing hr hf hmin hp
  obtain ⟨z, ⟨hz, he⟩, hpk⟩ := exists_contact_and_mem_cyclotomicField_of_isLeast_enclosing_radius
    hd.isCompact hsub hk hleast
  have hdiff := sub_mem (hk hz) hpk
  rw [← mem_sphere.mp he]
  refine ⟨?_, hpk, isAlgebraic_dist (isAlgebraic_of_mem_cyclotomicField (hk hz))
    (isAlgebraic_of_mem_cyclotomicField hpk)⟩
  rw [dist_eq_norm, ← Complex.mul_conj']
  exact mul_mem hdiff (conj_mem_cyclotomicField hdiff)

/-- Failure of repetition fixes the arithmetic of both the seed and the radius. -/
theorem field_of_not_repetitive (hr : R < r) (hx : T x ≤ r)
    (h : ¬ IsRepetitive (sample x i r)) :
    (r : ℂ) ^ 2 ∈ cyclotomicField 5 ∧ x ∈ cyclotomicField 5 ∧ IsAlgebraic ℚ r := by
  obtain ⟨A, hf, -, -, hmin, hp⟩ := minimum_of_not_repetitive hr hx h
  obtain ⟨hsq, hk, halg⟩ := placement_field (p := dir i * (x + 1) - 1) hr hf hmin hp
  have hi : dir i ∈ cyclotomicField 5 := by
    rw [← proj_basis]
    exact Exterior.proj_mem_cyclotomicField _
  have he : x = (dir i * (x + 1) - 1 + 1) / dir i - 1 := by
    rw [sub_add_cancel, mul_div_cancel_left₀ _ (dir_ne_zero i), add_sub_cancel_right]
  refine ⟨hsq, ?_, halg⟩
  rw [he]
  exact sub_mem ((cyclotomicField 5).div_mem (add_mem hk (one_mem _)) hi) (one_mem _)

theorem repetitive_of_not_isAlgebraic (hr : R < r) (ha : ¬ IsAlgebraic ℚ r)
    (hx : T x ≤ r) (i : Fin 5) : IsRepetitive (sample x i r) := by
  by_contra h
  exact ha (field_of_not_repetitive hr hx h).2.2

theorem repetitive_of_not_mem_field (hr : R < r) (hx : T x ≤ r)
    (hk : x ∉ cyclotomicField 5) (i : Fin 5) : IsRepetitive (sample x i r) := by
  by_contra h
  exact hk (field_of_not_repetitive hr hx h).2.1

private theorem countable_field : (cyclotomicField 5 : Set ℂ).Countable :=
  (Algebraic.countable ℚ ℂ).mono fun _ h ↦ isAlgebraic_of_mem_cyclotomicField h

/-- Even the pairs consisting of a bad radius and a witnessing seed form
a countable set. -/
theorem countable_exceptional_pairs :
    {p : ℝ × ℂ | R < p.1 ∧ T p.2 ≤ p.1 ∧ ∃ i, ¬ IsRepetitive (sample p.2 i p.1)}.Countable := by
  apply ((Algebraic.countable ℚ ℝ).prod countable_field).mono
  rintro ⟨r, x⟩ ⟨hr, hx, i, h⟩
  obtain ⟨-, hk, ha⟩ := field_of_not_repetitive hr hx h
  exact ⟨ha, hk⟩

theorem countable_exceptional : {r | Exceptional r}.Countable := by
  apply (Algebraic.countable ℚ ℝ).mono
  rintro r ⟨hr, x, hx, i, h⟩
  exact (field_of_not_repetitive hr hx h).2.2

/-- A dense set of seeds works at every eligible radius simultaneously. -/
theorem dense_repetitive_seeds :
    Dense {x : ℂ | ∀ r, R < r → T x ≤ r → ∀ i, IsRepetitive (sample x i r)} :=
  (countable_field.dense_compl ℝ).mono fun _ hk _ hr hx ↦ repetitive_of_not_mem_field hr hx hk

/-- The same seed works for every larger radius, starting below the
requested radius. -/
theorem exists_uniform_repetitive (hr : R < r) :
    ∃ x : ℂ, T x < r ∧ ∀ s ≥ r, ∀ i, IsRepetitive (sample x i s) := by
  have h₀ : T 0 ≤ R := zero_mem_closedSublevel le_rfl
  obtain ⟨x, hx, h⟩ := dense_repetitive_seeds.inter_open_nonempty {x | T x < r}
    (isOpen_lt continuous_threshold continuous_const) ⟨0, h₀.trans_lt hr⟩
  exact ⟨x, hx, fun s hs ↦ h s (hr.trans_le hs) ((show T x < r from hx).le.trans hs)⟩

end TDCSG.Walls.StarModel
