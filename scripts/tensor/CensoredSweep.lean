/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Controls for arbitrary site sets and censored fivefold orbits -/

open Set Metric Filter TDCSG TDCSG.CriticalRadius TDCSG.Five
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open TDCSG.Walls.TriangleUniform
open scoped goldenRatio

namespace CensoredSweepChecks

def rows : Set ℂ := {z | ∃ n : ℤ, z.re = n ∧ (z.im = 0 ∨ z.im = 1)}

/-- Two parallel rows suffice even though erasing one row kills every qubit. -/
theorem two_rows : (∀ m, 0 < m → Bank rows m) ∧
    ¬ Carries (rows \ realAffineLine (Complex.I, 1)) 2 := by
  constructor
  · apply unlimited_iff_banks.mp
    intro N
    refine ⟨N + 1, by omega, 2 * (N + 1), OffLine.placement _,
      OffLine.strip_injective.comp (linkLabel _ _).injective, OffLine.lattice,
      OffLine.strip_encodes (by omega)⟩
  · refine not_carries_on_line (0, 1) ?_ (by decide)
    rintro z ⟨⟨_, _, hz | hz⟩, hn⟩
    · exact ⟨z.re, Complex.ext (by simp) (by simp [hz])⟩
    · exact (hn ⟨z.re, Complex.ext (by simp) (by simp [hz])⟩).elim

/-- The converse direction controls every finite exception budget on a single line. -/
theorem finite_exceptions (l : ℂ × ℂ) (T : Finset ℂ) :
    ¬ ∀ m, 0 < m → Bank (realAffineLine l ∪ T) m := by
  intro h
  exact ((unlimited_iff_banks.mpr h).offLine l)
    (T.finite_toSet.subset fun _ hz ↦ hz.1.resolve_left hz.2)

/-- No infinite line section is needed. The unit circle works after any finite line mask. -/
theorem circle (T : Set ℂ) (ht : CoveredByLines T) : Unlimited (sphere 0 1 \ T) := by
  refine unlimited_sdiff_iff_not_covered.mpr (fun h ↦ ?_) T ht
  have hf := h.finite_inter_sphere 0 1
  rw [inter_self] at hf
  have hi : (Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
  have hj := Circle.exp_injOn_Icc (show (1 : ℝ) - 0 < 2 * Real.pi by linarith [Real.pi_gt_three])
  refine (hi.image (show InjOn (fun t ↦ (Circle.exp t : ℂ)) (Icc (0 : ℝ) 1) from
    fun _ ht _ hu he ↦ hj ht hu (Subtype.ext he))) (hf.subset ?_)
  rintro _ ⟨t, _, rfl⟩
  simp

/-- Width 34 works in an arbitrarily small central crop of the orbit from zero. -/
theorem at_zero {r ρ : ℝ} (hr : criticalRadius 5 < r) (hρ : 0 < ρ)
    (T : Finset (ℂ × ℂ)) :
    let S := (orbit 5 5 r r 0 ∩ ball 0 ρ) \ ⋃ l ∈ T, realAffineLine l
    Fits S 34 17 ∧ ¬ Fits S 33 17 := by
  intro S
  have hi := Supercritical.five_critical_coexistence.1.mono (orbit_mono 5 5 hr.le hr.le 0)
  have hu : Unlimited S := unlimited_sdiff_iff_not_covered.mpr
    (five_crop_not_covered hr hρ hi) _ (by
      refine ⟨T, fun z hz ↦ ?_⟩
      obtain ⟨l, hl, t, he⟩ := mem_iUnion₂.mp hz
      exact ⟨l, hl, t, he.symm⟩)
  exact ⟨(hu.fits_iff (by decide : 2 ≤ 17)).mpr (by decide),
    fun h ↦ (by decide : ¬2 * 17 ≤ 33) (h.width (by decide))⟩

/-- The full retained crop, its infinite line section, and two tests on that same line. -/
theorem simultaneous {r ρ : ℝ} {x : ℂ} {D : Set ℂ} (hr : criticalRadius 5 < r)
    (hi : (orbit 5 5 r r x).Infinite) (hρ : 0 < ρ) (hd : IsNowhereDense D) :
    let S := (orbit 5 5 r r x ∩ ball 0 ρ) \ D
    Unlimited S ∧ ∃ a ∈ S, ∃ (L : Set ℂ) (K : ℝ), 0 < K ∧ a ∈ L ∧
      (S ∩ L).Infinite ∧ ¬ Carries (S ∩ L) 2 ∧
      ∀ᶠ k : ℕ in atTop, let d := chordScale k
        a + d ∈ S ∩ L ∧ a + d * φ ∈ S ∩ L ∧ a + d * 2 ∈ S ∩ L ∧
        Quadratic d (d * φ) K ∧ ¬ ∃ C : ℝ, 0 < C ∧ StrictQuadratic d (d * 2) C := by
  intro S
  obtain ⟨_, _, h⟩ := golden_section hr
  obtain ⟨a, ha, hl, hn, he⟩ := h hi hρ hd
  obtain ⟨K, hk, hh⟩ := golden_estimates
  refine ⟨(five_crop_iff hr hρ hd).mpr hi, a, ha, realAffineLine (a, chordScale 0),
    K, hk, ⟨0, by simp⟩, hl, hn 2 le_rfl, ?_⟩
  filter_upwards [he] with k h
  exact ⟨by simpa [S] using (h 1 (by simp)).1, (h φ (by simp)).1,
    by simpa [S] using (h 2 (by simp)).1, hh _ (chordScale_ne_zero k)⟩

end CensoredSweepChecks

#print axioms OrbitSweep.exists_sweep_of_offLine
#print axioms unlimited_iff_offLine
#print axioms unlimited_iff_sweeps
#print axioms unlimited_iff_banks
#print axioms Unlimited.fits_iff
#print axioms unlimited_sdiff_iff_not_covered
#print axioms nowhereDense_of_covered
#print axioms unlimited_of_interior
#print axioms five_crop_iff
#print axioms five_crop_not_covered
#print axioms five_sdiff_iff
#print axioms countable_parallel_cover
#print axioms golden_estimates
#print axioms not_carries_on_line
#print axioms golden_section
#print axioms CensoredSweepChecks.two_rows
#print axioms CensoredSweepChecks.finite_exceptions
#print axioms CensoredSweepChecks.circle
#print axioms CensoredSweepChecks.at_zero
#print axioms CensoredSweepChecks.simultaneous
