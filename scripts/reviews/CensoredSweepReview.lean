/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream checks for censored sweeps -/

open Set Metric Filter TDCSG TDCSG.CriticalRadius TDCSG.Five
open TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open TDCSG.Walls.TriangleUniform
open scoped goldenRatio Topology

namespace CensoredSweepReview

private theorem horizontal_mem (a z : ℂ) :
    z ∈ realAffineLine (a, 1) ↔ z.im = a.im := by
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · intro h
    refine ⟨z.re - a.re, ?_⟩
    apply Complex.ext <;> simp [h]

private theorem horizontal_infinite (a : ℂ) : (realAffineLine (a, 1)).Infinite := by
  apply infinite_range_of_injective
  intro x y h
  simpa using congrArg Complex.re h

private theorem im_on_line {l : ℂ × ℂ} {z : ℂ} (h : z ∈ realAffineLine l) :
    ∃ t : ℝ, z = l.1 + (t : ℂ) * l.2 ∧ z.im = l.1.im + t * l.2.im := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, rfl, by simp [Complex.mul_im]⟩

/-- An unlimited input can have a two-line cover. Deleting one row destroys capacity. -/
theorem two_parallel_rows :
    let L := realAffineLine (0, 1)
    let M := realAffineLine (Complex.I, 1)
    (∀ m, 0 < m → Bank (L ∪ M) m) ∧ ¬ Carries ((L ∪ M) \ L) 2 ∧
      CoveredByLines (L ∪ M) := by
  classical
  intro L M
  have hm : ((L ∪ M) \ L) ⊆ M := fun _ hz ↦ hz.1.resolve_left hz.2
  refine ⟨unlimited_iff_banks.mp (unlimited_iff_offLine.mpr ?_),
    not_carries_on_line (Complex.I, 1) hm (by decide), ?_⟩
  · intro l
    by_cases hl : l.2.im = 0
    · have h (a : ℂ) (ha : a.im ≠ l.1.im) (hsub : realAffineLine (a, 1) ⊆ L ∪ M) :
          ((L ∪ M) \ realAffineLine l).Infinite := by
        apply (horizontal_infinite a).mono
        intro z hz
        refine ⟨hsub hz, fun hzl ↦ ha ?_⟩
        obtain ⟨t, _, ht⟩ := im_on_line hzl
        rw [hl, mul_zero, add_zero] at ht
        exact ((horizontal_mem a z).mp hz).symm.trans ht
      by_cases hzero : l.1.im = 0
      · exact h Complex.I (by simp [hzero]) subset_union_right
      · exact h 0 (by simpa using Ne.symm hzero) subset_union_left
    · have hfinite : (L ∩ realAffineLine l).Finite := by
        apply Set.Subsingleton.finite
        intro z hz w hw
        obtain ⟨t, hzt, ht⟩ := im_on_line hz.2
        obtain ⟨u, hwu, hu⟩ := im_on_line hw.2
        have hz' := (horizontal_mem 0 z).mp hz.1
        have hw' := (horizontal_mem 0 w).mp hw.1
        have htu : t = u := mul_right_cancel₀ hl (by linarith)
        rw [hzt, hwu, htu]
      apply ((horizontal_infinite 0).sdiff hfinite).mono
      exact fun _ hz ↦ ⟨Or.inl hz.1, fun h ↦ hz.2 ⟨hz.1, h⟩⟩
  · refine ⟨{(0, 1), (Complex.I, 1)}, fun z hz ↦ ?_⟩
    rcases hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨(0, 1), by simp, t, rfl⟩
    · exact ⟨(Complex.I, 1), by simp, t, rfl⟩

private theorem puncture_nowhereDense : IsNowhereDense ({0} : Set ℂ) :=
  nowhereDense_of_covered ⟨{(0, 0)}, by
    intro z hz
    obtain rfl := mem_singleton_iff.mp hz
    exact ⟨(0, 0), by simp, 0, by simp⟩⟩

/-- The upper necklace point supports every sharp width at its own threshold. -/
theorem necklace_threshold_crop :
    let x := Supercritical.necklacePoint 5
    let r := seedThreshold 5 x
    criticalRadius 5 < r ∧
      ∀ ρ > 0, ∀ k ≥ 2, Fits ((orbit 5 5 r r x ∩ ball 0 ρ) \ {0}) (2 * k) k := by
  intro x r
  obtain ⟨hi, ε, hε, hfinite, _⟩ := Supercritical.five_critical_coexistence
  have hn : (infiniteRadii 5).Nonempty := ⟨_, infinite_GG_of_infinite_orbit hi⟩
  have hx : (orbit 5 5 (criticalRadius 5) (criticalRadius 5) x).Finite :=
    (hfinite (mem_ball_self hε : x ∈ ball (Supercritical.necklacePoint 5) ε)).2
  have hr : criticalRadius 5 < r := lt_of_not_ge fun h ↦
    ((infinite_orbit_iff_seedThreshold_le hn).mpr h) hx
  refine ⟨hr, fun ρ hρ k hk ↦ ?_⟩
  have hu := (five_crop_iff hr hρ puncture_nowhereDense).mpr (infinite_orbit_seedThreshold hn x)
  exact (hu.fits_iff hk).mpr le_rfl

private theorem zero_orbit_infinite : (orbit 5 5 (criticalRadius 5 + 1)
    (criticalRadius 5 + 1) 0).Infinite :=
  Supercritical.five_critical_coexistence.1.mono
    (orbit_mono 5 5 (by linarith) (by linarith) 0)

/-- The punctured crop has a full-plane code and a single line with both displacement tests. -/
theorem punctured_crop_shared_scale :
    let r := criticalRadius 5 + 1
    ∃ A K : ℝ, 1 ≤ A ∧ 0 < K ∧ ∀ ρ > 0,
      let S := (orbit 5 5 r r 0 ∩ ball 0 ρ) \ {0}
      Fits S 4 2 ∧ ∃ a ∈ S, let L := realAffineLine (a, chordScale 0)
        (S ∩ L).Infinite ∧ ¬ Carries (S ∩ L) 2 ∧
        ∀ᶠ k : ℕ in atTop, let d := chordScale k
          Quadratic d (d * φ) K ∧ (∀ C > 0, ¬ StrictQuadratic d (d * 2) C) ∧
          ∀ t ∈ ({1, φ, 2} : Set ℝ),
            a + d * (t : ℂ) ∈ S ∩ L ∧ a + d * (t : ℂ) ≠ a ∧
            ∃ w : List Letter, w.length ≤ ⌈A * φ ^ k⌉₊ ∧
              applyWord 5 r w a = a + d * (t : ℂ) := by
  intro r
  have hr : criticalRadius 5 < r := by dsimp [r]; linarith
  obtain ⟨A, hA, hsection⟩ := golden_section hr
  obtain ⟨K, hK, htest⟩ := golden_estimates
  refine ⟨A, K, hA, hK, fun ρ hρ ↦ ?_⟩
  have hu := (five_crop_iff hr hρ puncture_nowhereDense).mpr zero_orbit_infinite
  obtain ⟨a, ha, hi, hn, he⟩ := hsection zero_orbit_infinite hρ puncture_nowhereDense
  refine ⟨(hu.fits_iff (by decide)).mpr (by decide), a, ha, hi, hn 2 (by decide), ?_⟩
  filter_upwards [he] with k hk
  obtain ⟨hq, hnq⟩ := htest _ (chordScale_ne_zero k)
  refine ⟨hq, fun C hC h ↦ hnq ⟨C, hC, h⟩, fun t ht ↦ ?_⟩
  obtain ⟨hmem, w, hlength, hword⟩ := hk t ht
  have ht' : t ≠ 0 := by
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · norm_num
    · exact Real.goldenRatio_pos.ne'
    · norm_num
  have hne := mul_ne_zero (chordScale_ne_zero k) (Complex.ofReal_ne_zero.mpr ht')
  exact ⟨hmem, fun h ↦ hne (add_right_inj a |>.mp (h.trans (add_zero a).symm)),
    w, hlength, hword⟩

/-- A countable censor can erase the same otherwise unlimited central crops. -/
theorem countable_censor_erases :
    let r := criticalRadius 5 + 1
    let O := orbit 5 5 r r 0
    ∃ D : Set ℂ, D.Countable ∧ ¬ IsNowhereDense D ∧ O \ D = ∅ ∧
      (∀ ρ > 0, Unlimited (O ∩ ball 0 ρ)) := by
  intro r O
  have hr : criticalRadius 5 < r := by dsimp [r]; linarith
  refine ⟨O, Supercritical.orbit_countable 5 5 r r 0, ?_, Set.sdiff_self, fun ρ hρ ↦ ?_⟩
  · intro h
    have hu := (five_sdiff_iff hr h).mpr zero_orbit_infinite
    change Unlimited (O \ O) at hu
    exact hu.infinite (by rw [Set.sdiff_self]; exact finite_empty)
  · simpa using (five_crop_iff hr hρ isNowhereDense_empty).mpr zero_orbit_infinite

#print axioms two_parallel_rows
#print axioms necklace_threshold_crop
#print axioms punctured_crop_shared_scale
#print axioms countable_censor_erases

end CensoredSweepReview
