/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Public interface probes for the orbital capacity bounds -/

open Complex TDCSG
open TDCSG.CriticalRadius (orbit_eq_of_mem)
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open scoped Real

namespace GrowthBoundsReview

/-- One nonzero step works twice from an arbitrary seed and in either direction. -/
theorem mixedTranslationReplay (z : ℂ) :
    ∃ v : ℂ, v ≠ 0 ∧ ‖v‖ ≤ 8 ∧
      z + v + v ∈ orbit 2 3 (‖z‖ + 28) (‖z‖ + 28) z ∧
      z - v - v ∈ orbit 2 3 (‖z‖ + 28) (‖z‖ + 28) z := by
  obtain ⟨v, hv, hb, h⟩ := Supercritical.exists_local_translations_of_two_le
    (m := 2) (n := 3) le_rfl (by decide)
  have step {q : ℂ} (hq : ‖q‖ + 20 ≤ ‖z‖ + 28) := h 0 hq
  have h₀ : ‖z‖ + 20 ≤ ‖z‖ + 28 := by linarith
  have hplus : ‖z + v‖ + 20 ≤ ‖z‖ + 28 := by linarith [norm_add_le z v]
  have hminus : ‖z - v‖ + 20 ≤ ‖z‖ + 28 := by linarith [norm_sub_le z v]
  simp only [pow_zero, one_mul] at step
  have h₁ := (step h₀).1
  have h₂ := (step h₀).2
  exact ⟨v, hv, hb, orbit_eq_of_mem h₁ ▸ (step hplus).1,
    orbit_eq_of_mem h₂ ▸ (step hminus).2⟩

/-- The same step rotates by a common-root power at the exact public margin. -/
theorem commonRootTranslation (z : ℂ) :
    ∃ v : ℂ, v ≠ 0 ∧ ∀ j : ℕ,
      z + exp (-(2 * π * I / (12 : ℕ))) ^ (j + 7) * v ∈
        orbit 4 6 (‖z‖ + 20) (‖z‖ + 20) z ∧
      z - exp (-(2 * π * I / (12 : ℕ))) ^ (j + 7) * v ∈
        orbit 4 6 (‖z‖ + 20) (‖z‖ + 20) z := by
  obtain ⟨v, hv, -, h⟩ := Supercritical.exists_local_translations_of_two_le
    (m := 4) (n := 6) (by decide) (by decide)
  refine ⟨v, hv, fun j ↦ ?_⟩
  have hl : Nat.lcm 4 6 = 12 := by decide
  simpa only [hl] using h (j + 7) (z := z) (r := ‖z‖ + 20) le_rfl

/-- The primitive square includes boundary pairs and excludes common divisors. -/
theorem primitiveFive :
    (GrowthGrid.primitivePairs 5).card = 19 ∧
      (5, 4) ∈ GrowthGrid.primitivePairs 5 ∧ (4, 2) ∉ GrowthGrid.primitivePairs 5 := by
  decide

/-- Mixed orders give actual capacity at the exact square-side radius bound. -/
theorem mixedGridQuadratic {t : ℕ} (ht : 2 ≤ t) :
    Fits (orbit 2 3 (64 * (t : ℝ) + 20) (64 * (t : ℝ) + 20) 0) (2 * t ^ 2) (t ^ 2) ∧
      Fits (orbit 3 2 (64 * (t : ℝ) + 20) (64 * (t : ℝ) + 20) 0) (2 * t ^ 2) (t ^ 2) ∧
      ((8 * t ^ 2 : ℕ) : ℕ∞) ≤
        (orbit 2 3 (64 * (t : ℝ) + 20) (64 * (t : ℝ) + 20) 0).encard := by
  have hr : 16 * ((4 * t : ℕ) : ℝ) + 20 ≤ 64 * (t : ℝ) + 20 := by push_cast; linarith
  have hk : 2 ≤ t ^ 2 := by nlinarith
  have hc : 16 * t ^ 2 ≤ (4 * t) ^ 2 := by nlinarith
  have hf := GrowthGrid.fits (m := 2) (n := 3) le_rfl (by decide) (by decide) hr hk hc
  exact ⟨hf, GrowthGrid.fits (m := 3) (n := 2) (by decide) le_rfl (by decide) hr hk hc,
    hf.sites hk⟩

/-- The grid also handles a common order outside the crystallographic list. -/
theorem gridOrderTwelve : Fits (orbit 4 6 148 148 0) 8 4 := by
  exact GrowthGrid.fits (m := 4) (n := 6) (N := 8) (k := 4) (r := 148)
    (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)

/-- A real seed rules out every nontrivial dimension for two half turns. -/
theorem halfTurnRealSeed {q r : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    ¬ Carries (orbit 2 2 r r (q : ℂ)) k := by
  refine not_carries_on_line (0, 1) (fun z hz ↦ ?_) hk
  refine ⟨z.re, Complex.ext (by simp) ?_⟩
  have hi := GrowthHalf.orbit_im_eq_zero (by simp : (q : ℂ).im = 0) hz
  simpa using hi.symm

/-- At the sharp endpoint even arbitrary placements and width fail. -/
theorem halfTurnClosedEndpoint (p : ℂ) (w : ℕ) : ¬ Fits (orbit 2 2 14 14 p) w 2 := by
  intro h
  have hr := GrowthHalf.radius_lt_of_carries (by decide : 2 ≤ 2) ⟨w, h⟩
  norm_num at hr

/-- Every positive excess above the endpoint permits minimum width. -/
theorem halfTurnAboveEndpoint {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ, p.im ≠ 0 ∧ Fits (orbit 2 2 (14 + ε) (14 + ε) p) 4 2 := by
  have h : 8 * (2 : ℝ) - 2 < 14 + ε := by linarith
  obtain ⟨p, hf⟩ := (GrowthHalf.fits_iff (k := 2) le_rfl).mpr h
  refine ⟨p, fun hp ↦ ?_, hf⟩
  have hq : (p.re : ℂ) = p := Complex.ext (by simp) (by simpa using hp.symm)
  rw [← hq] at hf
  exact halfTurnRealSeed (q := p.re) le_rfl ⟨4, hf⟩

/-- The counting bound is attained by a concrete nonreal seed. -/
theorem halfTurnThreeSites : (orbit 2 2 2 2 I).encard = 3 := by
  have hleft : I ∈ leftDisk 2 := by
    rw [leftDisk, Metric.mem_closedBall, dist_eq_norm]
    have hs : ‖I - leftCenter‖ ^ 2 = 2 := by
      norm_num [Complex.sq_norm, Complex.normSq_apply, leftCenter]
    nlinarith [norm_nonneg (I - leftCenter)]
  have hright : I ∈ rightDisk 2 := by
    rw [rightDisk, Metric.mem_closedBall, dist_eq_norm]
    have hs : ‖I - rightCenter‖ ^ 2 = 2 := by
      norm_num [Complex.sq_norm, Complex.normSq_apply, rightCenter]
    nlinarith [norm_nonneg (I - rightCenter)]
  have h₀ := mem_orbit_self 2 2 2 2 I
  have h₁ : -2 - I ∈ orbit 2 2 2 2 I := by
    have h := apply_mem_orbit (permA_mem_GG 2 2 2 2) h₀
    rw [permA_apply, genA, diskRotation_of_mem hleft, GrowthHalf.rotation_two] at h
    simpa [leftCenter] using h
  have h₂ : 2 - I ∈ orbit 2 2 2 2 I := by
    have h := apply_mem_orbit (permB_mem_GG 2 2 2 2) h₀
    rw [permB_apply, genB, diskRotation_of_mem hright, GrowthHalf.rotation_two] at h
    simpa [rightCenter] using h
  classical
  let sites : Finset ℂ := {I, -2 - I, 2 - I}
  have hd₁ : I ≠ -2 - I := by
    intro he
    have := congrArg Complex.re he
    norm_num at this
  have hd₂ : I ≠ 2 - I := by
    intro he
    have := congrArg Complex.re he
    norm_num at this
  have hd₃ : (-2 : ℂ) - I ≠ 2 - I := by
    intro he
    have := congrArg Complex.re he
    norm_num at this
  have hcard : sites.card = 3 := by simp [sites, hd₁, hd₂, hd₃]
  have hsites : (sites : Set ℂ) ⊆ orbit 2 2 2 2 I := by
    intro p hp
    simp only [sites, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂
  apply le_antisymm
  · exact GrowthHalf.encard_le (n := 3) (by decide) (by simp) (by norm_num)
  · simpa [Set.encard_coe_eq_coe_finsetCard, hcard] using Set.encard_le_encard hsites

/-- Both orders with one half turn obey the integer count at unequal radii. -/
theorem crystalMixedRadius :
    (∀ z : ℂ, (orbit 2 3 2 5 z).encard ≤ 1350 ∧ (orbit 3 2 5 2 z).encard ≤ 1350) ∧
      ∀ z : ℂ, ∀ w k : ℕ, 2 ≤ k → Fits (orbit 2 3 2 5 z) w k → k ≤ 168 := by
  have hexact : (⌊7 / 3 * (1 + max (2 : ℝ) 5)⌋₊ : ℕ) = 14 := by
    rw [max_eq_right (by norm_num), show (7 / 3 * (1 + 5) : ℝ) = 14 by norm_num]
    norm_num
  have hforward (z : ℂ) : (orbit 2 3 2 5 z).encard ≤ 1350 := by
    have h := GrowthUpper.orbit_le_max (m := 2) (n := 3) (by decide) 2 5 z
    rw [hexact] at h
    exact_mod_cast h
  have hreverse (z : ℂ) : (orbit 3 2 5 2 z).encard ≤ 1350 := by
    have h := GrowthUpper.orbit_le_max (m := 3) (n := 2) (by decide) 5 2 z
    rw [max_comm (5 : ℝ) 2, hexact] at h
    exact_mod_cast h
  refine ⟨fun z ↦ ⟨hforward z, hreverse z⟩, fun z w k hk hf ↦ ?_⟩
  have hcard : (orbit 2 3 2 5 z).encard ≤ ((1350 : ℕ) : ℕ∞) := hforward z
  have h := ENat.natCast_le_natCast.mp ((hf.sites hk).trans hcard)
  omega

/-- Arbitrarily distant starting points give exactly one site at unequal radii. -/
theorem crystalExterior (z : ℂ) (hz : 6 < ‖z‖) : (orbit 4 2 5 2 z).encard = 1 := by
  have hout : z ∉ diskUnion 5 2 := by
    intro h
    have hb := norm_le_of_mem_diskUnion h
    rw [max_eq_left (by norm_num)] at hb
    linarith
  have he : orbit 4 2 5 2 z = {z} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, hg, rfl⟩
      simpa using apply_eq_of_notMem_diskUnion hg hout
    · exact Set.singleton_subset_iff.mpr (mem_orbit_self 4 2 5 2 z)
  simp [he]

/-- An order-one generator precludes quadratic growth even at common order three. -/
theorem crystalOrderOne (r s : ℝ) (z : ℂ) : (orbit 1 3 r s z).encard ≤ 3 := by
  let f : ℕ → ℂ := fun i ↦ (genB 3 s)^[i] z
  have ha := iterate_genA_self (n := 1) (by decide) r
  rw [Function.iterate_one] at ha
  have hb := iterate_genB_self (n := 3) (by decide) s
  have hsub : orbit 1 3 r s z ⊆ Set.range f := by
    have hz : z ∈ Set.range f := ⟨0, rfl⟩
    apply orbit_subset hz
    · apply mem_preserving_of_mapsTo (by decide : (1 : ℕ) ≠ 0)
        (iterate_genA_self (by decide) r)
      intro p hp
      simpa only [permA_apply, ha, id_eq] using hp
    · apply mem_preserving_of_mapsTo (by decide : (3 : ℕ) ≠ 0) hb
      rintro _ ⟨i, rfl⟩
      exact ⟨i + 1, Function.iterate_succ_apply' (genB 3 s) i z⟩
  have hperiod : Function.IsPeriodicPt (genB 3 s) 3 z := congrFun hb z
  have hmod : Set.range f ⊆ f '' {i | i < 3} := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i % 3, Nat.mod_lt _ (by decide), hperiod.iterate_mod_apply i⟩
  calc
    (orbit 1 3 r s z).encard ≤ (f '' {i | i < 3}).encard :=
      Set.encard_le_encard (hsub.trans hmod)
    _ ≤ {i : ℕ | i < 3}.encard := Set.encard_image_le _ _
    _ = 3 := Set.Nat.encard_range 3

/-- Dropping the least-common-multiple condition can make the count infinite. -/
theorem noncrystalInfinite : (orbit 7 8 20 20 0).encard = ⊤ := by
  apply Set.Infinite.encard_eq
  exact Supercritical.infinite_orbit_of_large_orders_of_lt le_rfl (by decide) (by norm_num)

#print axioms mixedTranslationReplay
#print axioms commonRootTranslation
#print axioms primitiveFive
#print axioms mixedGridQuadratic
#print axioms gridOrderTwelve
#print axioms halfTurnRealSeed
#print axioms halfTurnClosedEndpoint
#print axioms halfTurnAboveEndpoint
#print axioms halfTurnThreeSites
#print axioms crystalMixedRadius
#print axioms crystalExterior
#print axioms crystalOrderOne
#print axioms noncrystalInfinite
#print axioms Supercritical.exists_local_translations_of_two_le
#print axioms GrowthGrid.primitive_count
#print axioms GrowthGrid.bank_of_box
#print axioms GrowthGrid.bank
#print axioms GrowthGrid.fits
#print axioms GrowthHalf.encard_le
#print axioms GrowthHalf.bank
#print axioms GrowthHalf.fits_iff
#print axioms GrowthHalf.carries_iff
#print axioms GrowthUpper.encard_of_affine
#print axioms GrowthUpper.orbit_le_max
#print axioms GrowthUpper.fits_le_max

end GrowthBoundsReview
