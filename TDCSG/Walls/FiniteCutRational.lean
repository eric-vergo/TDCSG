/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FiniteCutValue
import TDCSG.CriticalRadius.FrameCollision
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Testing for a finite-cut gap on rational seeds

Off the scaled algebraic integers, matching one endpoint forces equality of the
two affine words. A strict gap for the cost of an entire motion persists under
perturbation, so it suffices to test rational coordinates avoiding those collisions.
-/

public section

open Set Metric TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Family
open scoped ENNReal

namespace TDCSG.Walls.FiniteCut

variable {n : ℕ} {x : ℂ} {g : ℂ → ℂ}

private theorem word_eq (hn : n ≠ 0) (hx : ¬ IsIntegral ℤ ((n : ℂ) * (x + 1) / 2))
    {u v : List Letter} (h : globalWord n u x = globalWord n v x) :
    globalWord n u = globalWord n v := by
  let r := max (wordCost n u x) (wordCost n v x)
  have hr : 0 ≤ r := (wordCost_nonneg n u x).trans (le_max_left _ _)
  obtain ⟨a, b, hf, he⟩ := exists_reachableFrame_of_wordValid hn
    ((wordCost_le_iff hr).mp (show wordCost n u x ≤ r from le_max_left _ _))
  obtain ⟨c, d, hf', he'⟩ := exists_reachableFrame_of_wordValid hn
    ((wordCost_le_iff hr).mp (show wordCost n v x ≤ r from le_max_right _ _))
  have hinj : (reachableFrames n r x).InjOn (fun f : ℂ × ℂ ↦ f.1 * x + f.2) :=
    by_contra fun hcol ↦ hx (HasFrameCollision.isIntegral_half hcol hn)
  rw [he, he'] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj hf hf' h)
  exact funext fun z ↦ (he z).trans (he' z).symm

/-- A denominator test certifies that the endpoint and motion prices coincide. -/
theorem endpoint_eq_radius (hn : n ≠ 0) (hg : ∃ w, globalWord n w = g)
    (hx : ¬ IsIntegral ℤ ((n : ℂ) * (x + 1) / 2)) :
    (disks n).endpoint x (g x) = radius n g x := by
  refine ((disks n).endpoint_le_radius g x).antisymm ?_
  obtain ⟨w, rfl⟩ := hg
  refine le_of_forall_gt fun t ht ↦ ?_
  obtain ⟨u, he, hu⟩ := (disks n).endpoint_lt_iff.mp ht
  rw [run_disks] at he
  exact (disks n).radius_lt_iff_exists.mpr ⟨u, (run_disks n u).trans (word_eq hn hx he), hu⟩

private theorem small_rat_not_integral {q : ℚ} (hl : (0 : ℝ) < q) (hu : (q : ℝ) < 1) :
    ¬ IsIntegral ℤ (q : ℂ) := by
  intro h
  obtain ⟨k, hk⟩ := h.mem_range_ratCast_iff.mp ⟨q, rfl⟩
  have he : (k : ℚ) = q := by exact_mod_cast hk
  have he' : (k : ℝ) = q := by exact_mod_cast he
  rw [← he'] at hl hu
  have h0 : 0 < k := by exact_mod_cast hl
  have h1 : k < 1 := by exact_mod_cast hu
  omega

/-- Every nonempty open patch has a rational-coordinate seed passing the test.
If the first sample fails, a sufficiently small positive rational shift works. -/
theorem exists_rational_seed (hn : n ≠ 0) {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ a b : ℚ, let z : ℂ := a + b * Complex.I
               z ∈ U ∧ ¬ IsIntegral ℤ ((n : ℂ) * (z + 1) / 2) := by
  let f : ℝ × ℝ → ℂ := fun p ↦ p.1 + p.2 * Complex.I
  have hs : Function.Surjective f := fun z ↦ ⟨(z.re, z.im), z.re_add_im⟩
  have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  obtain ⟨⟨a, b⟩, hz⟩ := (hs.denseRange.comp (hd.prodMap hd)
    (by unfold f; fun_prop)).exists_mem_open ho hu
  let z : ℂ := a + b * Complex.I
  have hz' : z ∈ U := by simpa [z, f] using hz
  by_cases hi : IsIntegral ℤ ((n : ℂ) * (z + 1) / 2)
  · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp ho _ hz'
    obtain ⟨q, hl, hu⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (δ * n / 2) by positivity)
    obtain ⟨h1, h2⟩ := lt_min_iff.mp hu
    let d : ℚ := 2 * q / n
    have he : ((a + d : ℚ) : ℂ) + b * Complex.I = z + d := by simp [z, add_right_comm]
    refine ⟨a + d, b, ?_⟩
    dsimp only
    rw [he]
    constructor
    · apply hsub
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hd : (0 : ℝ) < d := by dsimp [d]; push_cast; positivity
      rw [← Complex.ofReal_ratCast, Complex.norm_of_nonneg hd.le]
      dsimp [d]
      push_cast
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by linarith)
    · intro hi'
      apply small_rat_not_integral hl h1
      have he' : (q : ℂ) = n * (z + d + 1) / 2 - n * (z + 1) / 2 := by
        dsimp [d]
        push_cast
        field_simp
        ring
      rw [he']
      exact hi'.sub hi
  · exact ⟨a, b, hz', hi⟩

/-- A motion gap supplies one interval of separated infinite components throughout
a ball, with only the possible frame-collision seeds excluded. -/
theorem gap_neighborhood (hn : (infiniteRadii n).Nonempty) (hg : ∃ w, globalWord n w = g)
    (h : ENNReal.ofReal (max (seedThreshold n x) (seedThreshold n (g x))) < radius n g x) :
    ∃ δ > (0 : ℝ), ∃ r s : ℝ, r < s ∧ ∀ z ∈ ball x δ,
      ¬ IsIntegral ℤ ((n : ℂ) * (z + 1) / 2) →
        (orbit n n r r z).Infinite ∧ (orbit n n r r (g z)).Infinite ∧ g z ∉ orbit n n s s z := by
  have hg' : Continuous g := by
    obtain ⟨w, rfl⟩ := hg
    rw [← run_disks]
    exact ((disks n).isometry_run w).continuous
  let a := fun z ↦ max (seedThreshold n z) (seedThreshold n (g z))
  have ha : Continuous a := (lipschitzWith_seedThreshold hn).continuous.max
    ((lipschitzWith_seedThreshold hn).continuous.comp hg')
  have hp : 0 < a x := (zero_lt_one.trans_le (one_le_criticalRadius hn)).trans_le
    (((isLeast_seedThreshold hn).2 (mem_range_self x)).trans (le_max_left _ _))
  have hfin (z : ℂ) : radius n g z ≠ ⊤ := (radius_lt_top_iff.mpr hg).ne
  obtain ⟨r, hr, hr'⟩ := exists_between ((ENNReal.ofReal_lt_iff_lt_toReal hp.le (hfin x)).mp h)
  obtain ⟨s, hs, hs'⟩ := exists_between hr'
  have ho := (isOpen_lt ha (continuous_const (y := r))).inter
    (isOpen_lt (continuous_const (y := s)) (lipschitzWith_radius hg).continuous)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp ho x ⟨hr, hs'⟩
  refine ⟨δ, hδ, r, s, hs, fun z hz hi ↦ ?_⟩
  obtain ⟨ht, hu⟩ := hsub hz
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp ht
  refine ⟨(infinite_orbit_iff_seedThreshold_le hn).mpr h₁.le,
    (infinite_orbit_iff_seedThreshold_le hn).mpr h₂.le, fun hm ↦ ?_⟩
  have hs₀ := ((hp.trans hr).trans hs).le
  have he := endpoint_le_of_mem (order_ne_zero_of_nonempty hn) hs₀ hm
  rw [endpoint_eq_radius (order_ne_zero_of_nonempty hn) hg hi] at he
  exact ((ENNReal.ofReal_lt_iff_lt_toReal hs₀ (hfin z)).mpr hu).not_ge he

/-- To test for a two-sided gap anywhere along one prescribed global motion,
it suffices to use rational coordinates with the collision obstruction. -/
theorem rational_gap_iff (hn : (infiniteRadii n).Nonempty) (hg : ∃ w, globalWord n w = g) :
    (∃ x : ℂ, ENNReal.ofReal (max (seedThreshold n x) (seedThreshold n (g x))) < radius n g x) ↔
    ∃ a b : ℚ, let z : ℂ := a + b * Complex.I
               ¬ IsIntegral ℤ ((n : ℂ) * (z + 1) / 2) ∧
                 (⨆ s : ℝ, ⨆ _ : Fence n s z (g z) ∨ Fence n s (g z) z, ENNReal.ofReal s) <
                   (disks n).endpoint z (g z) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨δ, hδ, r, s, hrs, h⟩ := gap_neighborhood hn hg hx
    obtain ⟨a, b, hz, hi⟩ := exists_rational_seed (order_ne_zero_of_nonempty hn)
      isOpen_ball (nonempty_ball.mpr hδ : (ball x δ).Nonempty)
    exact ⟨a, b, hi, (gap_iff hn).mpr ⟨r, s, hrs, h _ hz hi⟩⟩
  · rintro ⟨a, b, hi, h⟩
    rw [iSup_either hn, min_lt_iff, lt_self_iff_false, false_or,
      endpoint_eq_radius (order_ne_zero_of_nonempty hn) hg hi] at h
    exact ⟨_, h⟩

end TDCSG.Walls.FiniteCut
