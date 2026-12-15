/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FiniteCutBudget
public import TDCSG.Walls.GoldenDescentPenrose
import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.CriticalRadius.ChordReach
import TDCSG.Family.RepeatWord

/-!
# A common forty-site certificate and uniform fivefold words

From a perturbed pin, the sharp cost of every reachable target near zero has the
same least forward barrier. The opposite orientation gives a smaller supremum.
After the common entry word, one word per displacement suffices for every perturbation
and every starting point in a bounded crop at sufficiently deep deflation.
-/

@[expose] public section

namespace TDCSG.Continuation.SeparationSynthesis

open CriticalRadius Five Five.Label Walls Walls.FiniteCut Family Supercritical
open Filter Set Metric
open scoped Topology

variable {h z : ℂ}

private theorem five_radii : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit five_critical_coexistence.1⟩

private theorem five_upper : criticalRadius 5 ≤ 9 / 4 := by
  rw [criticalRadius_five, Real.sqrt_le_iff]
  exact ⟨by norm_num, by linarith [Real.goldenRatio_lt_two]⟩

private theorem threshold_lt (hh : ‖h‖ ≤ 1 / 1000) (hz : ‖z‖ ≤ 1 / 16) :
    seedThreshold 5 z < ‖PinGerm.v + h‖ := by
  have hle := (infinite_orbit_iff_seedThreshold_le five_radii).mp
    (infinite_orbit_add_dist five_critical_coexistence.1 z)
  rw [dist_zero_left] at hle
  linarith [five_upper, (PinGerm.threshold_bounds hh).1]

/-- A common barrier, its minimum budget and the obstruction in the other orientation.
This holds even for targets with infinite endpoint price. -/
theorem pin_barrier (hh : ‖h‖ ≤ 1 / 1000) (hz : ‖z‖ ≤ 1 / 16) :
    let p := PinGerm.y + h
    let t := seedThreshold 5 p
    Barrier 5 t p z (strictOrbit 5 t p) ∧ (∀ N, Within 5 t p z N ↔ 40 ≤ N) ∧ ¬ Fence 5 t z p := by
  dsimp only
  rw [PinGerm.seedThreshold_add hh]
  have ht : 0 < ‖PinGerm.v + h‖ := by linarith [(PinGerm.threshold_bounds hh).1]
  have hnot : z ∉ strictOrbit 5 ‖PinGerm.v + h‖ (PinGerm.y + h) :=
    fun hmem ↦ by linarith [PinGerm.norm_ge_of_mem_strictOrbit hh hmem]
  have hb := strictOrbit_barrier (by decide) ht (PinGerm.strictOrbit_finite hh) hnot
  refine ⟨hb, fun N ↦ ?_, fun hf ↦ (threshold_lt hh hz).not_ge (hf.le_seedThreshold five_radii)⟩
  rw [within_iff (by decide) ht, PinGerm.strictOrbit_ncard hh]
  exact and_iff_right ⟨_, hb⟩

/-- The forward barrier attains the pin threshold. Reverse barriers have supremum
the strictly smaller threshold of the target. -/
theorem pin_suprema (hh : ‖h‖ ≤ 1 / 1000) (hz : ‖z‖ ≤ 1 / 16) :
    let p := PinGerm.y + h
    let t := seedThreshold 5 p
    seedThreshold 5 z < t ∧
    (⨆ r : ℝ, ⨆ _ : Fence 5 r p z, ENNReal.ofReal r) = ENNReal.ofReal t ∧
    (⨆ r : ℝ, ⨆ _ : Fence 5 r z p, ENNReal.ofReal r) = ENNReal.ofReal (seedThreshold 5 z) := by
  have ht : seedThreshold 5 z < seedThreshold 5 (PinGerm.y + h) := by
    rw [PinGerm.seedThreshold_add hh]
    exact threshold_lt hh hz
  have hf : Fence 5 (seedThreshold 5 (PinGerm.y + h)) (PinGerm.y + h) z :=
    ⟨_, (pin_barrier hh hz).1⟩
  dsimp only
  rw [iSup_fence five_radii, iSup_fence five_radii, (disks 5).endpoint_comm z]
  exact ⟨ht, min_eq_right hf.le_endpoint,
    min_eq_right ((ENNReal.ofReal_le_ofReal ht.le).trans hf.le_endpoint)⟩

/-- Near zero the unrestricted orbit from the anchor is exactly the reachable set
from the pin, already attained at its threshold. -/
theorem pin_access (hh : ‖h‖ ≤ 1 / 1000) (hz : ‖z‖ ≤ 1 / 16) :
    let p := PinGerm.y + h
    let t := seedThreshold 5 p
    ((disks 5).endpoint p z < ⊤ ↔ ∃ w, globalWord 5 w (zeta ^ 4 * h) = z) ∧
    (z ∈ orbit 5 5 t t p ↔ (disks 5).endpoint p z < ⊤) ∧
    ((disks 5).endpoint p z = ENNReal.ofReal t ↔ (disks 5).endpoint p z < ⊤) := by
  dsimp only
  let p := PinGerm.y + h
  let t := seedThreshold 5 p
  let a := zeta ^ 4 * h
  have ht : ‖PinGerm.v + h‖ = t := (PinGerm.seedThreshold_add hh).symm
  have ht₀ : 0 < t := by linarith [(PinGerm.threshold_bounds hh).1]
  have ha : p ∈ orbit 5 5 t t a := (PinGerm.mem_orbit_iff hh t).mpr ht.le
  have hf (he : (disks 5).endpoint p z < ⊤) :
      z ∈ orbit 5 5 t t p ∧ (disks 5).endpoint p z = ENNReal.ofReal t ∧
        ∃ w, globalWord 5 w a = z := by
    have hea := ((disks 5).endpoint_strong_triangle a p z).trans_lt
      (max_lt ((endpoint_le_of_mem (by decide) ht₀.le ha).trans_lt ENNReal.ofReal_lt_top) he)
    obtain ⟨w, hw, _⟩ := (disks 5).endpoint_lt_iff.mp hea
    rw [run_disks] at hw
    have hw' : globalWord 5 w a = z := hw
    obtain ⟨⟨s, hs, hv⟩, he'⟩ := pinGerm_local_unrestricted_endpoint hh
      (g := globalWord 5 w) ⟨w, rfl⟩ (hw'.symm ▸ hz)
    refine ⟨?_, hw' ▸ he', w, hw'⟩
    rw [orbit_eq_of_mem ha, ← hw']
    exact (hv.mono hs.le).mem_orbit
  have hm (hz' : z ∈ orbit 5 5 t t p) : (disks 5).endpoint p z < ⊤ :=
    (endpoint_le_of_mem (by decide) ht₀.le hz').trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨fun he ↦ (hf he).2.2, ?_⟩, ⟨hm, fun he ↦ (hf he).1⟩,
    ⟨fun he ↦ he.trans_lt ENNReal.ofReal_lt_top, fun he ↦ (hf he).2.1⟩⟩
  rintro ⟨w, hw⟩
  have he := (pinGerm_local_unrestricted_endpoint hh (g := globalWord 5 w)
    ⟨w, rfl⟩ (hw.symm ▸ hz)).2
  exact hw ▸ he.trans_lt ENNReal.ofReal_lt_top

local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

/-- A common entry word followed by a fixed translation, with a minimum barrier budget
from the pin and no reverse certificate at that price. -/
def UniformEntry (k : ℕ) (q : ℂ) : Prop :=
  ∃ w, (∀ z, globalWord 5 w z = z + chordScale k * q) ∧
    ∀ h : ℂ, ‖h‖ ≤ 1 / 1000 →
      let x := PinGerm.y + h
      let a := zeta ^ 4 * h
      let t := ‖PinGerm.v + h‖
      let z := a + chordScale k * q
      WordValid 5 (12 / 5) w a a ∧ applyWord 5 t (PinGerm.escapeWord ++ w) x = z ∧
        (disks 5).endpoint x z = ENNReal.ofReal t ∧ (∀ N, Within 5 t x z N ↔ 40 ≤ N) ∧
        ¬ Fence 5 t z x

/-- A single displacement word valid throughout the translated lens at every perturbation. -/
def UniformShift (L : ℝ) (k : ℕ) (d : ℂ) : Prop :=
  ∃ w, (∀ z, globalWord 5 w z = z + chordScale k * d) ∧
    ∀ p : ℂ, ‖p‖ ≤ L → ‖p + d‖ ≤ L → ∀ h : ℂ, ‖h‖ ≤ 1 / 1000 →
      let x := zeta ^ 4 * h + chordScale k * p
      WordValid 5 (12 / 5) w x x

/-- The same scale cutoff, entry words and displacement words serve all perturbations.
All cyclotomic competitors in the bounded region are included. -/
theorem uniform_cyclotomic (L : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      (∀ q ∈ O, ‖q‖ ≤ L → UniformEntry k q) ∧ ∀ d ∈ O, UniformShift L k d := by
  obtain ⟨s, hs, hw⟩ := eventually_cyclotomic_ball_zero
    (show criticalRadius 5 < 23 / 10 by linarith [five_upper]) L
  have hsmall : ∀ᶠ k in atTop, ‖chordScale k‖ * L < 1 / 20 :=
    (tendsto_chordScale.norm.mul_const L).eventually_lt_const (by norm_num)
  filter_upwards [hw, hsmall] with k hk hscale
  have shift (d : ℂ) (hd : d ∈ O) : UniformShift L k d := by
    obtain ⟨w, hg, hv⟩ := hk.2 d hd
    refine ⟨w, hg, fun p hp hp' h hh ↦ ?_⟩
    have hle : s + ‖zeta ^ 4 * h‖ ≤ 12 / 5 := by
      rw [norm_mul, norm_pow, norm_zeta, one_pow, one_mul]
      linarith
    simpa only [add_comm (zeta ^ 4 * h)] using
      (wordValid_add (v := zeta ^ 4 * h) (hv p hp hp')).mono hle
  refine ⟨fun q hq hqL ↦ ?_, shift⟩
  obtain ⟨w, hg, hv⟩ := shift q hq
  refine ⟨w, hg, fun h hh ↦ ?_⟩
  dsimp only
  have hv₀ := hv 0 (norm_zero.le.trans ((norm_nonneg q).trans hqL)) (by simpa) h hh
  simp only [mul_zero, add_zero] at hv₀
  have ht : 12 / 5 ≤ ‖PinGerm.v + h‖ := by linarith [(PinGerm.threshold_bounds hh).1]
  have hpath : applyWord 5 ‖PinGerm.v + h‖ (PinGerm.escapeWord ++ w) (PinGerm.y + h) =
      zeta ^ 4 * h + chordScale k * q := by
    rw [applyWord_append, PinGerm.applyWord_escapeWord hh le_rfl,
      IntervalWalk.applyWord_eq_globalWord_of_valid (hv₀.mono ht), hg]
  have hz : ‖zeta ^ 4 * h + chordScale k * q‖ ≤ 1 / 16 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_zeta, one_pow, one_mul, norm_mul]
    linarith [mul_le_mul_of_nonneg_left hqL (norm_nonneg (chordScale k))]
  have hb := (pin_barrier hh hz).2
  have he := (pin_access hh hz).2
  rw [PinGerm.seedThreshold_add hh] at hb he
  refine ⟨hv₀, hpath, he.2.mpr (he.1.mp ?_), hb⟩
  rw [← hpath]
  exact applyWord_mem_orbit _ (mem_orbit_self ..)

private theorem dir_mem (i : Fin 5) : dir i ∈ O :=
  pow_mem (Algebra.subset_adjoin (mem_singleton zeta)) _

private theorem side_subset (m : ℕ) : penroseSide m ⊆ O := by
  intro p hp
  change ∀ᶠ ε : ℝ in 𝓝[>] 0, p ∈ penroseWindow ((-1 : ℂ) ^ m * ε) at hp
  obtain ⟨ε, ⟨v, rfl, _⟩⟩ := hp.exists
  rw [proj_apply]
  exact sum_mem fun i _ ↦ mul_mem (intCast_mem _ _) (dir_mem i)

/-- Specialization to both Penrose patterns, including all corners of crossing tiles. -/
theorem uniform_penrose (L : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      (∀ m P, P ∈ rhombTiles (penroseSide m) → (P ∩ closedBall 0 L).Nonempty →
        ∃ (z : ℂ) (i j : Fin 5), i ≠ j ∧ P = gridRhomb z i j ∧
          ∀ p ∈ rhombVertices z i j, UniformEntry k p) ∧
      ∀ i : Fin 5, ∀ b : Bool, UniformShift (L + 4) k (if b then dir i else -dir i) := by
  filter_upwards [uniform_cyclotomic (L + 4)] with k hk
  constructor
  · rintro m P ⟨z, i, j, hij, hv, rfl⟩ hP
    refine ⟨z, i, j, hij, rfl, fun q hq ↦ hk.1 q (side_subset m (hv hq)) ?_⟩
    simpa [mem_closedBall] using gridRhomb_subset_of_meets hP (subset_convexHull ℝ _ hq)
  · intro i b
    apply hk.2
    cases b <;> simp [dir_mem, neg_mem (dir_mem i)]

end TDCSG.Continuation.SeparationSynthesis
