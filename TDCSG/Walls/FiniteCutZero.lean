/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FiniteCutRational
public import TDCSG.Continuation.AttainmentTransfer
import TDCSG.Physics.SingleSeed
import TDCSG.Family.RepeatWord

/-!
# Fivefold coalescence and approach to zero

An unrestricted word can join two strict orbits approaching zero above the critical
radius. Conversely, exactness of finite lower bounds forces every infinite orbit to
approach zero after any increase in radius.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Supercritical TDCSG.Family
open scoped ENNReal

namespace TDCSG.Walls.FiniteCut

variable {n : ℕ} {r s : ℝ} {x y : ℂ} {g : ℂ → ℂ}

/-- Finite barriers recover the endpoint value on each unrestricted word orbit. -/
def Exact (n : ℕ) : Prop :=
  ∀ x y, (disks n).endpoint x y < ⊤ →
    (⨆ s : ℝ, ⨆ _ : Fence n s x y ∨ Fence n s y x, ENNReal.ofReal s) = (disks n).endpoint x y

/-- Exactness for all represented pairs is equivalent to a countable family of
tests on rational-coordinate seeds. -/
theorem exact_iff_rational (hn : (infiniteRadii n).Nonempty) :
    Exact n ↔ ∀ w : List Letter, ∀ a b : ℚ, let z : ℂ := a + b * Complex.I
      let t := globalWord n w z
      ¬ IsIntegral ℤ ((n : ℂ) * (z + 1) / 2) →
        (⨆ s : ℝ, ⨆ _ : Fence n s z t ∨ Fence n s t z, ENNReal.ofReal s) =
          (disks n).endpoint z t := by
  constructor
  · intro h w a b _ _ _
    exact h _ _ ((disks n).endpoint_lt_iff.mpr ⟨w, by rw [run_disks], ENNReal.ofReal_lt_top⟩)
  · intro h x y he
    obtain ⟨w, hw, _⟩ := (disks n).endpoint_lt_iff.mp he
    rw [run_disks] at hw
    subst y
    rw [iSup_either hn, min_eq_left_iff]
    by_contra! hgap
    have h' : ENNReal.ofReal (max (seedThreshold n x) (seedThreshold n (globalWord n w x))) <
        radius n (globalWord n w) x :=
      hgap.trans_le ((disks n).endpoint_le_radius _ _)
    obtain ⟨a, b, hi, hlt⟩ := (rational_gap_iff hn ⟨w, rfl⟩).mp ⟨x, h'⟩
    exact hlt.ne (h w a b hi)

local notation "R" => criticalRadius 5

private theorem five_radii : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩

/-- A margin exceeding three times the working radius permits independent descent
of both endpoints. The resulting word preserves the whole prescribed affine map. -/
theorem strict_of_small_orbits {δ : ℝ} (hδ : 3 * δ < r - R)
    (hg : ∃ w, globalWord 5 w = g) (hx : ∃ z ∈ strictOrbit 5 r x, ‖z‖ ≤ δ)
    (hy : ∃ z ∈ strictOrbit 5 r (g x), ‖z‖ ≤ δ) : x ∈ strictDomain 5 r g := by
  refine strict_of_descent (by decide) ?_ hg hx hy
  intro w z hz hw
  have hd := ((disks 5).isometry_run w).dist_eq 0 z
  rw [run_disks, dist_zero_left] at hd
  have hnorm := dist_triangle (globalWord 5 w 0) (globalWord 5 w z) 0
  rw [hd, dist_zero_right, dist_zero_right] at hnorm
  obtain ⟨s, hs, h⟩ := Five.strict_word_of_near_zero
    (show 2 * δ < (r - δ) - R by linarith)
  obtain ⟨u, hu, he⟩ := h w (by linarith)
  have hv := wordValid_add (v := z) hu
  rw [zero_add] at hv
  exact ⟨_, by linarith, u, funext he, hv⟩

theorem strict_of_zero_mem_closure (hr : R < r) (hg : ∃ w, globalWord 5 w = g)
    (hx : 0 ∈ closure (strictOrbit 5 r x)) (hy : 0 ∈ closure (strictOrbit 5 r (g x))) :
    x ∈ strictDomain 5 r g := by
  let δ := (r - R) / 4
  have aux {z : ℂ} (h : 0 ∈ closure (strictOrbit 5 r z)) :
      ∃ a ∈ strictOrbit 5 r z, ‖a‖ ≤ δ := by
    obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.mp h δ (by unfold δ; linarith)
    rw [dist_zero_left] at hd
    exact ⟨a, ha, hd.le⟩
  exact strict_of_small_orbits (by unfold δ; linarith) hg (aux hx) (aux hy)

/-- For a fixed represented pair, approach to zero after arbitrarily small
enlargements above both thresholds excludes a gap. -/
theorem exact_of_zero_mem_closure (he : (disks 5).endpoint x y < ⊤)
    (h : ∀ s, max (seedThreshold 5 x) (seedThreshold 5 y) < s →
      0 ∈ closure (strictOrbit 5 s x) ∧ 0 ∈ closure (strictOrbit 5 s y)) :
    (⨆ s : ℝ, ⨆ _ : Fence 5 s x y ∨ Fence 5 s y x, ENNReal.ofReal s) =
      (disks 5).endpoint x y := by
  obtain ⟨w, hw, _⟩ := (disks 5).endpoint_lt_iff.mp he
  rw [run_disks] at hw
  subst y
  rw [iSup_either five_radii, min_eq_left_iff]
  have hr : R ≤ max (seedThreshold 5 x) (seedThreshold 5 (globalWord 5 w x)) :=
    ((isLeast_seedThreshold five_radii).2 (mem_range_self x)).trans (le_max_left _ _)
  apply (endpoint_le_iff (by decide) ((zero_le_one.trans
    (one_le_criticalRadius five_radii)).trans hr)).mpr
  intro s hs
  obtain ⟨hx, hy⟩ := h s hs
  obtain ⟨t, ht, ha⟩ := strict_of_zero_mem_closure (hr.trans_lt hs) ⟨w, rfl⟩ hx hy
  exact (ha.mono ht.le).mem_orbit

private theorem near_zero (x : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ℂ, (disks 5).endpoint x y < ⊤ ∧ dist 0 y < ε := by
  let t := max (superRadius 5 5 + 1) (dist x leftCenter)
  have ht : superRadius 5 5 < t := (lt_add_one _).trans_le (le_max_left _ _)
  have hp : 1 ≤ t := by linarith [two_le_superRadius five_admissible]
  have hx : x ∈ closedUnion t := .inl (mem_closedBall.mpr (le_max_right _ _))
  have hzero : (0 : ℂ) ∈ closedUnion t := by
    left
    simpa [leftDisk, leftCenter] using hp
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp
    ((allDense_of_superRadius_lt five_admissible ht).2 x hx hzero) ε hε
  exact ⟨y, (endpoint_le_of_mem (by decide) (zero_le_one.trans hp) hy).trans_lt
    ENNReal.ofReal_lt_top, hd⟩

/-- A global equivalence. The larger radius is strict and can be arbitrarily close
to the radius of the given infinite closed orbit. -/
theorem exact_five_iff :
    Exact 5 ↔ ∀ x : ℂ, ∀ r s : ℝ, r < s → (orbit 5 5 r r x).Infinite →
      0 ∈ closure (strictOrbit 5 s x) := by
  constructor
  · intro h x r s hrs hx
    have hr := criticalRadius_le (infinite_GG_of_infinite_orbit hx)
    have hs : 0 < s := by linarith [one_le_criticalRadius five_radii]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y, he, hd⟩ := near_zero x (lt_min hε (sub_pos.mpr hrs))
    obtain ⟨hε', hd'⟩ := lt_min_iff.mp hd
    refine ⟨y, (mem_strictOrbit_iff_endpoint_lt (by decide) hs).mpr ?_, hε'⟩
    rw [← h x y he, iSup_either five_radii]
    apply lt_of_le_of_lt (min_le_right _ _)
    apply (ENNReal.ofReal_lt_ofReal_iff hs).mpr
    have hy := (infinite_orbit_iff_seedThreshold_le five_radii).mp
      (infinite_orbit_add_dist five_critical_coexistence.1 y)
    exact max_lt (((infinite_orbit_iff_seedThreshold_le five_radii).mp hx).trans_lt hrs)
      (by linarith)
  · intro h x y he
    apply exact_of_zero_mem_closure he
    intro s hs
    obtain ⟨hx, hy⟩ := max_lt_iff.mp hs
    exact ⟨h x _ s hx (infinite_orbit_seedThreshold five_radii x),
      h y _ s hy (infinite_orbit_seedThreshold five_radii y)⟩

end TDCSG.Walls.FiniteCut
