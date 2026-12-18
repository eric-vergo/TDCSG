/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG

/-! # Independent API checks for prefix safety and surviving components -/

public noncomputable section

open Set Metric Real Filter Topology
open TDCSG TDCSG.ThinWall TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Family
open TDCSG.Walls.OrbitMeter
open TDCSG.Tensor TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance

namespace TDCSG.SurvivalReview

local notation "R" => criticalRadius 5
local notation "q" => Letter.aInv.perm 5 2 (0 : ℂ)

private theorem zero_infinite :
    (orbit 5 5 (R + 1) (R + 1) 0).Infinite :=
  Supercritical.five_critical_coexistence.1.mono
    (orbit_mono 5 5 (by linarith) (by linarith) 0)

private theorem inverse_left_moved : q ≠ 0 := by
  have hd : (0 : ℂ) ∈ closedBall Letter.aInv.center 2 := by
    norm_num [Letter.center, leftCenter, mem_closedBall, dist_eq_norm]
  rw [Letter.perm_apply_of_mem hd, Letter.glob, Letter.center, Letter.factor, leftCenter]
  intro h
  apply five_zeta_im_ne_zero
  have he := congrArg Complex.im h
  simpa [Five.zeta, Complex.add_im] using he

/-- A return word can miss the censor at both endpoints and still be unsafe. -/
theorem proper_prefix_obstruction :
    (0 : ℂ) ∉ ({q} : Set ℂ) ∧
      applyWord 5 2 [.aInv, .a] 0 = 0 ∧ ¬ Safe 5 2 {q} 0 [.aInv, .a] := by
  refine ⟨by simpa using inverse_left_moved.symm, ?_, ?_⟩
  · simp [applyWord, Letter.perm]
  · intro h
    exact h [.aInv] ⟨[.a], rfl⟩ (by simp [applyWord])

/-- Finite protection can keep a real step of the fragmented orbit. -/
theorem wall_preserves_step :
    ∃ D : Set ℂ, IsClosed D ∧ IsNowhereDense D ∧ Disjoint D ({0, q} : Set ℂ) ∧
      q ∈ component 5 2 D 0 ∧ q ≠ 0 ∧
      ∀ s : ℝ, ∀ a ∈ orbit 5 5 s s 0, (⋃ r : ℝ, component 5 r D a).Finite := by
  obtain ⟨D, hc, hn, hd, _, hf⟩ :=
    exists_protected_wall 0 ((Set.finite_singleton q).insert (0 : ℂ))
  refine ⟨D, hc, hn, hd, ⟨[.aInv], ?_, rfl⟩, inverse_left_moved, hf⟩
  rintro u ⟨v, hv⟩ hu
  cases u with
  | nil => exact disjoint_left.mp hd hu (by simp [applyWord])
  | cons l u =>
    rcases List.cons.inj hv with ⟨rfl, huv⟩
    have he := List.append_eq_nil_iff.mp huv
    simpa [he.1, applyWord] using disjoint_left.mp hd hu (by simp [he.1, applyWord])

/-- A nonempty censor misses a whole infinite orbit near the origin. -/
theorem singleton_has_uncut_orbit :
    ∃ x ∈ ball (0 : ℂ) 1, x ≠ 0 ∧
      component 5 (R + 1) {0} x = orbit 5 5 (R + 1) (R + 1) x ∧
      (orbit 5 5 (R + 1) (R + 1) x).Infinite := by
  have hD : IsMeagre ({0} : Set ℂ) :=
    (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton (0 : ℂ))).isMeagre
  obtain ⟨x, hx, he, hi, _⟩ := exists_uncut hD (r := R + 1) (by linarith) one_pos
  have hm : x ∈ component 5 (R + 1) {0} x := he.symm ▸ mem_orbit_self ..
  exact ⟨x, hx, by simpa using mem_component_self.mp hm, he, hi⟩

/-- The menu words and activation margin are fixed before either input is supplied. -/
theorem fixed_words_for_menu :
    ∃ (w : Fin (2 * 2) × Bool → List Letter) (s : ℝ), s < R + 1 ∧
      ∀ D : Set ℂ, IsNowhereDense D → ∀ x, (orbit 5 5 (R + 1) (R + 1) x).Infinite →
        ∃ a ∈ orbit 5 5 (R + 1) (R + 1) x ∩ ball 0 (1 / 2), a ∉ closure D ∧
          (∀ i, wordCost 5 (w i) a ≤ s ∧ Safe 5 (R + 1) (closure D) a (w i)) ∧
          Menu 2 (1 / 2) (fun i ↦ applyWord 5 (R + 1) (w i) a) := by
  obtain ⟨w, δ, _, s, hs, hball, havoid⟩ :=
    bank_words (r := R + 1) (ρ := 1 / 2) (m := 2) (by linarith)
      (by norm_num) (by decide)
  refine ⟨w, s, hs, fun D hD x hx ↦ ?_⟩
  obtain ⟨U, _, hsub, hsafe, hhit⟩ := havoid D hD
  obtain ⟨a, haU, hax⟩ := hhit x hx
  obtain ⟨haρ, hcost, hmenu⟩ := hball a (hsub haU)
  exact ⟨a, ⟨hax, haρ⟩, (hsafe a haU).1,
    fun i ↦ ⟨hcost i, (hsafe a haU).2 i⟩, hmenu⟩

/-- Two different positive crop sizes use one surviving anchor, even when zero was removed. -/
theorem finite_censor_one_anchor :
    ∃ a ∈ orbit 5 5 (R + 1) (R + 1) 0 ∩ ball 0 (1 / 8),
      a ∉ ({0, 1} : Set ℂ) ∧
      strictSublevelClosure (R + 1) ⊆ closure (component 5 (R + 1) {0, 1} a) ∧
      (∀ ρ > 0, Unlimited (component 5 (R + 1) {0, 1} a ∩ ball 0 ρ)) ∧
      FitsWith (component 5 (R + 1) {0, 1} a ∩ ball 0 (1 / 4)) 8 4
        ((1 / 8) * sin (π / 16)) ∧
      ¬ ∃ m, FitsWith (component 5 (R + 1) {0, 1} a ∩ ball 0 (1 / 2)) m 2
        ((1 / 2) * sin (π / 8)) := by
  have hD : ({0, 1} : Set ℂ).Finite := (Set.finite_singleton (1 : ℂ)).insert 0
  obtain ⟨a, ha, had, hcl, hc⟩ :=
    all_crops_of_countable (δ := 1 / 8) (by linarith) (by norm_num) zero_infinite
      hD.isClosed hD.countable
  have hsin₄ : 0 < sin (π / 16) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hsin₂ : 0 < sin (π / 8) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hbound₄ : (1 / 4 : ℝ) ≤ R + 1 - R := by linarith
  have hbound₂ : (1 / 2 : ℝ) ≤ R + 1 - R := by linarith
  have hlo := ((hc (1 / 4) (by norm_num)).2 hbound₄ 4 (by decide)
    ((1 / 8) * sin (π / 16)) (by positivity)).1.mpr
  have hhi := ((hc (1 / 2) (by norm_num)).2 hbound₂ 2 (by decide)
    ((1 / 2) * sin (π / 8)) (by positivity)).2.mp
  refine ⟨a, ha, had, hcl, fun ρ hρ ↦ (hc ρ hρ).1, ?_, ?_⟩
  · apply hlo
    rw [show (4 * (↑(4 : ℕ) : ℝ)) = 16 by norm_num]
    linarith
  · intro h
    have hh := hhi h
    rw [show (4 * (↑(2 : ℕ) : ℝ)) = 8 by norm_num] at hh
    exact (lt_irrefl _) hh

/-- Every fixed anchor can fail unlimited capacity under a closed nowhere dense censor. -/
theorem closed_nowhere_dense_obstruction :
    ∃ D : Set ℂ, IsClosed D ∧ IsNowhereDense D ∧ (0 : ℂ) ∉ D ∧
      (∀ m > 0, ∃ a ∈ orbit 5 5 (R + 1) (R + 1) 0 ∩ ball 0 (1 / 2),
        a ∉ D ∧ Bank (component 5 (R + 1) D a ∩ ball 0 (1 / 2)) m) ∧
      ∀ a ∈ orbit 5 5 (R + 1) (R + 1) 0, ¬ AllCrops (R + 1) D a := by
  obtain ⟨D, hc, hn, hzero, _, h⟩ := bank_separation 0
  obtain ⟨hbank, hfin⟩ := h (R + 1) (by linarith) zero_infinite
  refine ⟨D, hc, hn, hzero, hbank _ (by norm_num), ?_⟩
  intro a ha hall
  have hf := (hfin a ha).1.subset (subset_iUnion (fun r ↦ component 5 r D a) (R + 1))
  exact (hall 1 one_pos).1.infinite (hf.subset inter_subset_left)

/-- Deleting a countable orbit removes every anchor, despite the orbit being infinite. -/
theorem countable_censor_obstruction :
    ∃ D : Set ℂ, D.Countable ∧ (orbit 5 5 (R + 1) (R + 1) 0).Infinite ∧
      ∀ a ∈ orbit 5 5 (R + 1) (R + 1) 0, component 5 (R + 1) D a = ∅ := by
  let D := orbit 5 5 (R + 1) (R + 1) (0 : ℂ)
  have hsat := countable_saturation (Set.countable_singleton (0 : ℂ))
  refine ⟨D, hsat.mono ?_, zero_infinite, fun a ha ↦ ?_⟩
  · exact fun z hz ↦ mem_iUnion₂.mpr ⟨0, rfl, mem_iUnion.mpr ⟨R + 1, hz⟩⟩
  · exact eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hs, _⟩ ↦ hs.start ha

#print axioms proper_prefix_obstruction
#print axioms wall_preserves_step
#print axioms singleton_has_uncut_orbit
#print axioms fixed_words_for_menu
#print axioms finite_censor_one_anchor
#print axioms closed_nowhere_dense_obstruction
#print axioms countable_censor_obstruction

end TDCSG.SurvivalReview
