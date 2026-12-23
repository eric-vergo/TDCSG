/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks of affine capacity on mixed orbits -/

open Set Metric MeasureTheory TDCSG.Supercritical
open TDCSG.CriticalRadius.OrbitDimension TDCSG.Tiling TDCSG.Tiling.Distance
open scoped goldenRatio

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Review

noncomputable section

private def F : ℝ := √(3 + φ)

private def H : ℝ := 2 * √(2 + φ)

private theorem first_eq : firstRadius 5 5 = F :=
  (firstRadius_eq_criticalRadius 5).trans CriticalRadius.criticalRadius_five

private theorem mixed_eq : firstRadius 2 5 = 2 * F ∧ firstRadius 5 2 = 2 * F := by
  simpa only [first_eq] using first_halfTurn five_admissible

/-- Equality in the overlap bound with strictly unequal radii, in both orientations. -/
theorem endpoint :
    firstRadius 2 5 = 2 * F ∧ firstRadius 5 2 = 2 * F ∧ H < 2 * F ∧
      4 * F ^ 2 = H ^ 2 + 4 ∧
      ∀ k : ℕ, 2 ≤ k →
        Fits (orbit 2 5 H (2 * F) (-1)) (2 * k) k ∧
        Fits (orbit 5 2 (2 * F) H 1) (2 * k) k := by
  have hp := Real.goldenRatio_pos
  have h₁ : 1 < F := first_eq ▸ one_lt_firstRadius five_admissible
  have he : 4 * F ^ 2 = H ^ 2 + 4 := by
    unfold F H
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hh : 0 ≤ H := by unfold H; positivity
  have h₀ : (0 : ℂ) ∈ overlap F := by
    simpa [overlap, leftDisk, rightDisk, leftCenter, rightCenter] using h₁.le
  have hi : (orbit 5 5 F F 0).Infinite := CriticalRadius.infinite_orbit_zero_five le_rfl
  have hl := (left_halfTurn_iff h₀ hh he.le).mpr hi
  have hr := (right_halfTurn_iff h₀ hh he.le).mpr hi
  simp only [mul_zero, zero_sub, sub_zero] at hl hr
  refine ⟨mixed_eq.1, mixed_eq.2, by nlinarith, he, ?_⟩
  exact fun _ hk ↦ ⟨(fits_iff hl hk).mpr le_rfl, (fits_iff hr hk).mpr le_rfl⟩

/-- The same radii admit finite orbits lifted from an entire open ball in the lens. -/
theorem finite_lifts :
    ∃ ε > 0, ∀ p ∈ ball (necklacePoint 5) ε, p ∈ overlap F ∧
      ¬ Unlimited (orbit 2 5 H (2 * F) (2 * p - 1)) ∧
      ¬ Unlimited (orbit 5 2 (2 * F) H (1 - 2 * p)) := by
  have hf : criticalRadius 5 = F := CriticalRadius.criticalRadius_five
  obtain ⟨_, ε, hε, hb, _⟩ := five_coexistence hf.le
    (hf ▸ criticalRadius_five_lt_necklaceRadius)
  have hh : 0 ≤ H := by unfold H; positivity
  have he := endpoint.2.2.2.1.le
  refine ⟨ε, hε, fun p hp ↦ ?_⟩
  obtain ⟨hl, hfin⟩ := hb hp
  exact ⟨hl, fun h ↦ (left_halfTurn_iff hl hh he).mp (unlimited_iff.mp h) hfin,
    fun h ↦ (right_halfTurn_iff hl hh he).mp (unlimited_iff.mp h) hfin⟩

/-- Keeping the large disk fixed does not permit dropping the overlap condition. -/
theorem small_half :
    ∀ x : ℂ, ¬ Unlimited (orbit 2 5 0 (2 * F) x) := by
  intro x h
  apply h.infinite
  apply (finite_rotOrbit 5 rightCenter x).subset
  refine orbit_subset (mem_rotOrbit_self ..) ?_ ?_ <;>
    apply diskPerm_mem_preserving_of_finite (finite_rotOrbit ..)
  · intro z hz hd
    have he := dist_le_zero.mp (mem_closedBall.mp hd)
    subst z
    rwa [rotation_self]
  · exact fun _ hz _ ↦ rotation_mem_rotOrbit hz

/-- An arbitrarily large half-turn cannot replace a deficit in the other radius. -/
theorem big_half :
    ∀ s h : ℝ, s < F → ∀ x : ℂ,
      ¬ Unlimited (orbit 2 5 h (2 * s) x) ∧ ¬ Unlimited (orbit 5 2 (2 * s) h x) := by
  intro s h hs x
  have ht : ¬ Infinite (GG 5 5 s s) := fun hi ↦ hs.not_ge (first_eq ▸
    (hasInfinite_iff_firstRadius_le five_admissible).mp (hasInfinite_closedUnion_iff.mpr hi))
  exact ⟨fun hu ↦ ht (halfTurn_lower (.inl (infinite_GG_of_infinite_orbit hu.infinite))),
    fun hu ↦ ht (halfTurn_lower (.inr (infinite_GG_of_infinite_orbit hu.infinite)))⟩

/-- One regular seed for all dimensions and all lower cutoffs, with the radius chosen last. -/
theorem strict_seeds {ι : Type*} [Countable ι] (c : ι → ℂ) (t : ι → ℝ) :
    ENNReal.ofReal (1 / 20) ≤ μH[1] ({x | x ∈ good 2 5 (2 * F) ∧
      ∀ k : ℕ, 2 ≤ k → ∀ u < 2 * F, ∃ r ∈ Ioo u (2 * F),
        0 < r ∧ Fits (orbit 2 5 r r x) (2 * k) k} \ ⋃ i, sphere (c i) (t i)) := by
  have hi : (orbit 2 5 (2 * F) (2 * F) (-1)).Infinite := by
    apply unlimited_iff.mp
    intro n
    have hn : 2 ≤ n + 2 := by omega
    obtain ⟨z, hz, hm, he⟩ := (endpoint.2.2.2.2 _ hn).1
    exact ⟨n + 2, by omega, _, z, hz, fun i ↦ orbit_mono _ _ endpoint.2.2.1.le le_rfl _ (hm i), he⟩
  have h := (exhausted_orbit 2 5 _ _ _).good (by decide) hi c t
  have hex : exponent 10 = 1 := by
    rw [exponent, show Nat.totient 10 = 4 by decide]
    norm_num
  rw [show Nat.lcm 2 5 = 10 by decide, hex] at h
  norm_num at h
  refine h.trans (measure_mono ?_)
  rintro x ⟨⟨_, hg⟩, hx⟩
  refine ⟨⟨hg, fun k hk u hu ↦ ?_⟩, hx⟩
  obtain ⟨s, hs, hb⟩ := below_of_good (zero_lt_one.trans (one_lt_of_infinite hi)) hg
    (2 * k) (by omega)
  obtain ⟨z, hz, hm, he⟩ := hb.fits (by omega : 0 < k) le_rfl
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt hu hs.2)
  have hsr := (le_max_right ..).trans_lt hr
  exact ⟨r, ⟨(le_max_left ..).trans_lt hr, hr'⟩, hs.1.trans hsr, z, hz,
    fun i ↦ orbit_mono _ _ hsr.le hsr.le _ (hm i), he⟩

/-- At any fixed smaller radius even changing the seed leaves a uniform bound. -/
theorem fixed_radius :
    ∀ r < 2 * F, ∃ N : ℕ, ∀ k ≥ N, ∀ x : ℂ, ¬ Carries (orbit 2 5 r r x) k := by
  intro r hr
  by_contra! h
  have hi := varying_iff_group.mp h
  exact hr.not_ge (mixed_eq.1 ▸ ((infinite_group_iff (by decide) (by decide)).mp hi).2)

/-- On the finite bank the same encoder corrects every singleton but fails on a pair.
Dimension one can use the empty register. -/
theorem register :
    let O := orbit 5 5 FiniteSwitch.radius FiniteSwitch.radius 0
    (∃ (z : Fin 16 × Site → ℂ) (V : Fin 8 → Word 16 → ℂ),
      Function.Injective z ∧ (∀ i, z i ∈ O) ∧ IsCode V ∧
        (∀ i w, V i w ≠ 0 → Realizable z w) ∧
        (∀ t, Recoverable V {t}) ∧ ∃ s, s.card = 2 ∧ ¬ Recoverable V s) ∧
      (∀ k > 8, ¬ Carries O k) ∧ Fits ∅ 0 1 ∧ ¬ Fits univ 0 2 := by
  intro O
  obtain ⟨hz, ht⟩ := FiniteSwitch.movable_menu (m := 16) (by decide) le_rfl
    (FiniteSwitch.twice 16) (fun _ ↦ false)
  refine ⟨⟨_, PatternCapacity.column 16, ht.at_center.1, hz, PatternCapacity.isCode 16,
    ?_, PatternCapacity.recoverable (by decide), ?_⟩, ?_, ?_, ?_⟩
  · intro i w hw
    obtain ⟨j, rfl⟩ := PatternCapacity.supported 16 i w hw
    exact (ht.at_center.2 _).mpr ⟨j, (FiniteSwitch.twice_walk j).symm⟩
  · refine ⟨{0, 2}, by decide, fun h ↦ ?_⟩
    have hs := (PatternCapacity.recoverable_iff (by decide) _).mp h
    exact (by decide : PatternCapacity.block (0 : Fin 16) ≠ PatternCapacity.block (2 : Fin 16))
      (hs.1 0 (by decide) 2 (by decide))
  · intro k hk h
    have := (zero_at_iff (by omega : 2 ≤ k)).mp h
    omega
  · refine ⟨fun i ↦ Fin.elim0 i.1, fun i ↦ Fin.elim0 i.1, fun i ↦ Fin.elim0 i.1,
      fun _ _ ↦ 1, ?_, ?_, fun t ↦ Fin.elim0 t⟩
    · intro i j
      simp [Physics.Code.overlap, Subsingleton.elim i j]
    · intro i w _
      exact ⟨0, 0, w, Set.ext fun p ↦ Fin.elim0 p.1⟩
  · intro h
    have := h.width (by decide)
    omega

#print axioms endpoint
#print axioms finite_lifts
#print axioms small_half
#print axioms big_half
#print axioms strict_seeds
#print axioms fixed_radius
#print axioms register
#print axioms first_measure
#print axioms common_iff
#print axioms seed_iff
#print axioms union_iff
#print axioms overlap_iff
#print axioms not_everywhere_halfTurn
#print axioms plane_iff
#print axioms banks_iff

end

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Review
