/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.ThresholdContacts
public import TDCSG.Family.ShiftWord
import TDCSG.CriticalRadius.Attainment
import TDCSG.CriticalRadius.Nonempty
import TDCSG.Family.WordIsolation
import TDCSG.Family.RepeatWord
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Localization by positive word validity

For any critical infinite seed p and 0 ≤ s < r, at most three active paths with final
disk checks force dist p q ^ 2 ≤ 4 * (r ^ 2 - s ^ 2). A single returning word implements
their conjunction with twice their total length. Thus for every ε > 0 one such word
is valid at p and valid only inside the ε-ball at p, in particular for order seven.
-/

@[expose] public section

open Complex Metric Set TDCSG.Family
open scoped Real

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r s ε : ℝ} {p q : ℂ}

/-- Retracing each word before starting the next tests a finite conjunction. The length
counts every forward and reverse letter, including repeated prefixes. -/
theorem exists_returning_word (W : Finset (List Letter)) :
    ∃ w : List Letter, w.length = 2 * ∑ v ∈ W, v.length ∧
      (∀ (n : ℕ) (q : ℂ), globalWord n w q = q) ∧
      ∀ (n : ℕ) (r : ℝ) (q : ℂ), WordValid n r w q q ↔ ∀ v ∈ W, WordValid n r v q q := by
  induction W using Finset.induction_on with
  | empty => exact ⟨[], by simp, fun _ _ ↦ rfl, by simp [WordValid]⟩
  | @insert v W hv ih =>
    obtain ⟨w, hlen, he, hw⟩ := ih
    refine ⟨v ++ (v.reverse.map inverseLetter ++ w), ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_map, List.length_reverse, hlen,
        Finset.sum_insert hv]
      omega
    · intro n q
      rw [globalWord_append, globalWord_append, globalWord_reverse_inverse, he]
    · intro n r q
      rw [wordValid_append_iff, wordValid_append_iff, globalWord_reverse_inverse, hw,
        Finset.forall_mem_insert]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, wordValid_reverse_inverse h.1, h.2⟩⟩

/-- A final turn after a reachable path checks its pulled-back disk. -/
theorem exists_word_of_frameTestCenter (hn : n ≠ 0) {a : ℂ} (ha : a ∈ frameTestCenters n r p) :
    ∃ w : List Letter, WordValid n r w p p ∧
      ∀ (s : ℝ) (q : ℂ), WordValid n s w q q → q ∈ closedBall a s := by
  obtain ⟨u, b, c, hf, hc, hmem, rfl⟩ := ha
  obtain ⟨w, hw, he, -⟩ := exists_word_of_reachableFrame hf
  obtain ⟨l, hl⟩ : ∃ l : Letter, l.center = c := by
    rcases hc with rfl | rfl
    · exact ⟨.a, rfl⟩
    · exact ⟨.b, rfl⟩
  refine ⟨w ++ [l], wordValid_snoc_self_iff.2 ⟨hw, by simpa only [he, hl] using hmem⟩,
    fun s q hq ↦ ?_⟩
  have h : u * q + b ∈ closedBall c s := by
    simpa only [he, hl] using (wordValid_snoc_self_iff.1 hq).2
  rwa [mem_closedBall, dist_affine_eq_dist_pullback
    (norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn)] at h

/-- Three pulled-back disk constraints already preclude every seed at the smaller radius. -/
theorem exists_three_frameTestCenters
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    (hs : s < criticalRadius n) :
    ∃ I : Finset (frameTestCenters n (criticalRadius n) p), I.card ≤ 3 ∧
      ¬ (⋂ a ∈ I, closedBall (a : ℂ) s).Nonempty := by
  have hn := order_ne_zero_of_nonempty (n := n) ⟨_, infinite_GG_of_infinite_orbit hp⟩
  by_contra! h
  obtain ⟨q, hq⟩ := Convex.helly_theorem_compact' (𝕜 := ℝ)
    (F := fun a : frameTestCenters n (criticalRadius n) p ↦ closedBall (a : ℂ) s)
    (fun _ ↦ convex_closedBall _ _) (fun _ ↦ isCompact_closedBall _ _)
    (fun I hI ↦ h I (by simpa only [Complex.finrank_real_complex] using hI))
  have hsub : frameTestCenters n (criticalRadius n) p ⊆ closedBall q s := by
    intro a ha
    exact mem_closedBall'.2 (mem_closedBall.1 (mem_iInter.1 hq ⟨a, ha⟩))
  apply hp
  rw [← image_reachableFrames_eq_orbit hn]
  exact ((finite_all_reachableFrames hn (finite_GG_of_lt_criticalRadius hs)).subset
    ((reachableFrames_subset_of_frameTestCenters_subset_closedBall hn hsub).trans
      (subset_iUnion _ q))).image _

/-- At most three positive words force a squared distance bound. This counts complete
paths, each of which may require many individual letter checks. -/
theorem exists_three_words_dist_sq_lt
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    (hs : 0 ≤ s) (hsr : s < criticalRadius n) :
    ∃ W : Finset (List Letter), W.card ≤ 3 ∧ (∀ w ∈ W, WordValid n (criticalRadius n) w p p) ∧
      ∀ q : ℂ, (∀ w ∈ W, WordValid n (criticalRadius n) w q q) →
        dist p q ^ 2 < 4 * (criticalRadius n ^ 2 - s ^ 2) := by
  have hn := order_ne_zero_of_nonempty (n := n) ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨I, hI, hempty⟩ := exists_three_frameTestCenters hp hsr
  choose w hw htest using fun a : frameTestCenters n (criticalRadius n) p ↦
    exists_word_of_frameTestCenter hn a.property
  refine ⟨I.image w, Finset.card_image_le.trans hI, ?_, fun q hq ↦ ?_⟩
  · intro v hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
    exact hw a
  by_contra! hd
  apply hempty
  refine ⟨(p + q) / 2, mem_iInter₂.2 fun a ha ↦ ?_⟩
  exact closedBall_subset_closedBall (Real.sqrt_le_iff.2 ⟨hs, by linarith⟩)
    (midpoint_mem_smaller_closedBall (htest a _ _ (hw a))
      (htest a _ _ (hq _ (Finset.mem_image_of_mem w ha))))

/-- Every critical infinite seed can be localized to arbitrary precision by the positive
answer to a single word-validity query with identity global action. -/
theorem exists_returning_word_subset_ball
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) (hε : 0 < ε) :
    ∃ w : List Letter, (∀ z, globalWord n w z = z) ∧ WordValid n (criticalRadius n) w p p ∧
      ∀ q, WordValid n (criticalRadius n) w q q → q ∈ ball p ε := by
  have hr := zero_lt_one.trans_le (one_le_criticalRadius (n := n)
    ⟨_, infinite_GG_of_infinite_orbit hp⟩)
  let s := √(criticalRadius n ^ 2 - ε ^ 2 / 4)
  have hs : s < criticalRadius n := Real.sqrt_lt' hr |>.2 (sub_lt_self _ (by positivity))
  obtain ⟨W, -, hW, hbound⟩ := exists_three_words_dist_sq_lt hp (Real.sqrt_nonneg _) hs
  obtain ⟨w, -, he, hw⟩ := exists_returning_word W
  refine ⟨w, he n, (hw _ _ _).2 hW, fun q hq ↦ mem_ball.2 ?_⟩
  rw [dist_comm]
  apply (sq_lt_sq₀ dist_nonneg hε.le).1
  have hsq : criticalRadius n ^ 2 - ε ^ 2 / 4 ≤ s ^ 2 := (Real.sqrt_le_iff.1 (le_refl s)).2
  linarith [hbound q ((hw _ _ _).1 hq)]

/-- At order seven such a seed exists on an original boundary circle. -/
theorem exists_boundary_seed_returning_words_seven :
    ∃ p : ℂ, (orbit 7 7 (criticalRadius 7) (criticalRadius 7) p).Infinite ∧
      (dist p leftCenter = criticalRadius 7 ∨ dist p rightCenter = criticalRadius 7) ∧
      ∀ ε : ℝ, 0 < ε → ∃ w : List Letter, (∀ z, globalWord 7 w z = z) ∧
        WordValid 7 (criticalRadius 7) w p p ∧
        ∀ q, WordValid 7 (criticalRadius 7) w q q → q ∈ ball p ε := by
  obtain ⟨p, hp, hb⟩ := exists_infinite_orbit_on_boundary_criticalRadius (n := 7)
    ⟨_, twentyNine_mem_infiniteRadii_of_seven_le le_rfl⟩
  exact ⟨p, hp, hb, fun _ hε ↦ exists_returning_word_subset_ball hp hε⟩

end TDCSG.CriticalRadius

end
