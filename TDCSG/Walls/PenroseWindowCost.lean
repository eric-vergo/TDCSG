/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PenroseWindowLower
public import TDCSG.Walls.CutDescentBounds
import all TDCSG.Physics.SingleSeedPenrose
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord

/-!
# The price of a disk of translation lenses

At a fixed centre we can ask for every cyclotomic difference, with one word
on each full lens. Its infimum is the centre's seed threshold plus the physical
radius of the disk. Restriction to ten directions gives two-sided bounds.
-/

@[expose] public section

open Filter Set Metric TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Family TDCSG.Five
open scoped goldenRatio Topology

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5
local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

variable {c h : ℂ} {r B : ℝ}

private theorem five_radii_window : (infiniteRadii 5).Nonempty :=
  ⟨_, infinite_GG_of_infinite_orbit Supercritical.five_critical_coexistence.1⟩

/-- One translation word on each lens, for every cyclotomic difference. -/
def CyclotomicWindow (r B : ℝ) (c h : ℂ) : Prop :=
  ∀ d ∈ O, FullLens r B c h d

/-- The ten directed side differences are among the cyclotomic differences. -/
theorem CyclotomicWindow.penroseWindow (hw : CyclotomicWindow r B c h) :
    PenroseWindow r B c h := by
  intro i f
  cases f
  · exact hw _ (neg_mem (Five.dir_mem_adjoin i))
  · exact hw _ (Five.dir_mem_adjoin i)

/-- Every smaller cyclotomic step can be tested on the same physical disk. -/
theorem CyclotomicWindow.rescale (hw : CyclotomicWindow r B c h) {u : ℂ} (hu : u ∈ O)
    (hne : u ≠ 0) : CyclotomicWindow r (B / ‖u‖) c (h * u) := by
  intro d hd
  obtain ⟨w, hg, hv⟩ := hw (u * d) (mul_mem hu hd)
  have fit {p : ℂ} (hp : ‖p‖ ≤ B / ‖u‖) : ‖u * p‖ ≤ B := by
    rw [norm_mul, mul_comm]
    exact (le_div_iff₀ (norm_pos_iff.mpr hne)).mp hp
  refine ⟨w, fun z ↦ by rw [hg, mul_assoc], fun p hp hp' ↦ ?_⟩
  rw [mul_assoc]
  exact hv _ (fit hp) (by rw [← mul_add]; exact fit hp')

/-- Arbitrarily small golden rescalings remove the loss of half a critical radius
in the three-direction test. -/
theorem CyclotomicWindow.seedThreshold_add_le (hw : CyclotomicWindow r B c h)
    (hB : 0 < B) (hh : h ≠ 0) : T c + B * ‖h‖ ≤ r := by
  let u (j : ℕ) := ((φ : ℂ) - 1) ^ j
  have hu (j : ℕ) : u j ≠ 0 := pow_ne_zero _ (by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    exact (sub_pos.mpr Real.one_lt_goldenRatio).ne')
  have ht : Tendsto (fun j ↦ ‖u j‖) atTop (𝓝 0) := by
    have he : ‖(φ : ℂ) - 1‖ = φ - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_of_nonneg (sub_nonneg.mpr Real.one_lt_goldenRatio.le)]
    simp only [u, norm_pow, he]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [Real.one_lt_goldenRatio])
      (by linarith [Real.goldenRatio_lt_two])
  have small := (ht.const_mul (R / 2)).eventually_lt_const (show R / 2 * 0 < B by simpa)
  have hlim := ((tendsto_const_nhds (x := B)).sub (ht.const_mul (R / 2))).mul_const ‖h‖
  have hlim' := hlim.const_add (T c)
  rw [mul_zero, sub_zero] at hlim'
  refine le_of_tendsto hlim' ?_
  filter_upwards [small] with j hj
  have hp := norm_pos_iff.mpr (hu j)
  have hw' := (hw.rescale (pow_mem Five.tau_mem_adjoin j) (hu j)).penroseWindow
  have hl := hw'.seedThreshold_add_le ((le_div_iff₀ hp).mpr hj.le) (mul_ne_zero hh (hu j))
  rw [norm_mul, mul_left_comm, sub_mul, div_mul_cancel₀ _ hp.ne', mul_comm] at hl
  exact hl

/-- A closed path to a sufficiently small point gives words at the stated radius.
The initial path and its inverse must fit on the two endpoint disks separately. -/
theorem cyclotomicWindow_of_infinite (hr : R < r) (hi : (orbit 5 5 r r c).Infinite)
    (B : ℝ) (k : ℕ) : CyclotomicWindow (r + B * ‖chordScale k‖) B c (chordScale k) := by
  obtain ⟨a, ha, hsmall⟩ := Metric.mem_closure_iff.mp (zero_mem_closure_orbit_five hr hi)
    _ (sub_pos.mpr hr)
  rw [dist_zero_left] at hsmall
  obtain ⟨_, ⟨u, rfl, hu⟩, rfl⟩ := (mem_orbit_iff_active (by decide)).mp ha
  let ρ := B * ‖chordScale k‖
  obtain ⟨s, hs, hw⟩ := cyclotomic_lens_zero
    (show ‖globalWord 5 u c‖ + ρ < r + ρ - R by linarith)
  obtain ⟨j, _, _, he⟩ := globalWord_form u
  have shift (z v : ℂ) : globalWord 5 u (z + v) = globalWord 5 u z + zeta ^ j * v := by
    rw [he, he]
    ring
  have fit {p : ℂ} (hp : ‖p‖ ≤ B) : ‖chordScale k * p‖ ≤ ρ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have first {p : ℂ} (hp : ‖p‖ ≤ B) :
      WordValid 5 (r + ρ) u (c + chordScale k * p) (c + chordScale k * p) :=
    (wordValid_add hu).mono (add_le_add le_rfl (fit hp))
  have near {p : ℂ} (hp : ‖p‖ ≤ B) :
      ‖globalWord 5 u (c + chordScale k * p)‖ ≤ ‖globalWord 5 u c‖ + ρ := by
    rw [shift]
    exact (norm_add_le ..).trans (add_le_add le_rfl
      (by rw [norm_mul, norm_pow, norm_zeta, one_pow, one_mul]; exact fit hp))
  intro d hd
  have hz : zeta ∈ O := Algebra.subset_adjoin (mem_singleton zeta)
  obtain ⟨v, hg, hv⟩ := hw (zeta ^ j * (((φ : ℂ) - 1) ^ k * d))
    (mul_mem (pow_mem hz _) (mul_mem (pow_mem Five.tau_mem_adjoin _) hd))
  have move (z : ℂ) :
      globalWord 5 v (globalWord 5 u z) = globalWord 5 u (z + chordScale k * d) := by
    rw [hg, shift, chordScale, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  refine ⟨(u ++ v) ++ u.reverse.map inverseLetter, fun z ↦ ?_, fun p hp hp' ↦ ?_⟩
  · rw [globalWord_append, globalWord_append, move, globalWord_reverse_inverse]
  · have endpt : globalWord 5 v (globalWord 5 u (c + chordScale k * p)) =
        globalWord 5 u (c + chordScale k * (p + d)) := by rw [move, add_assoc, ← mul_add]
    refine (wordValid_append_iff ..).mpr ⟨(wordValid_append_iff ..).mpr ⟨first hp, ?_⟩, ?_⟩
    · exact (hv _ (near hp) (by rw [← hg, endpt]; exact near hp')).mono hs.le
    · rw [globalWord_append, endpt]
      exact wordValid_reverse_inverse (first hp')

/-- Every strict upper estimate permits a common smaller activation radius for
all cyclotomic differences, at this scale and centre. -/
theorem exists_cyclotomicWindow_lt {k : ℕ} (hr : T c + B * ‖chordScale k‖ < r) :
    ∃ s < r, CyclotomicWindow s B c (chordScale k) := by
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_sub_iff_add_lt.mpr hr)
  exact ⟨_, lt_sub_iff_add_lt.mp ht', cyclotomicWindow_of_infinite
    (((isLeast_seedThreshold five_radii_window).2 (mem_range_self c)).trans_lt ht)
    ((infinite_orbit_iff_seedThreshold_le five_radii_window).mpr ht.le) B k⟩

/-- The exact infimum for every cyclotomic difference on a disk of positive radius. -/
theorem isGLB_cyclotomicWindow (c : ℂ) (k : ℕ) (hB : 0 < B) :
    IsGLB {r | CyclotomicWindow r B c (chordScale k)} (T c + B * ‖chordScale k‖) := by
  refine ⟨fun _ hw ↦ CyclotomicWindow.seedThreshold_add_le hw hB (chordScale_ne_zero _),
    fun b hb ↦ le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_⟩
  obtain ⟨s, hs, hw⟩ := exists_cyclotomicWindow_lt ht
  exact (hb hw).trans hs.le

/-- When the centre has threshold above criticality, the infimum is attained. -/
theorem isLeast_cyclotomicWindow (hc : R < T c) (k : ℕ) (hB : 0 < B) :
    IsLeast {r | CyclotomicWindow r B c (chordScale k)} (T c + B * ‖chordScale k‖) :=
  ⟨cyclotomicWindow_of_infinite hc (infinite_orbit_seedThreshold five_radii_window _) B k,
    (isGLB_cyclotomicWindow c k hB).1⟩

/-- At one scale there is a gap of at most half a critical radius times the
scale norm between the two price bounds for just the ten directions. -/
theorem sInf_penroseWindow_mem (c : ℂ) (k : ℕ) (hB : R / 2 ≤ B) :
    sInf {r | PenroseWindow r B c (chordScale k)} ∈
      Icc (T c + (B - R / 2) * ‖chordScale k‖) (T c + B * ‖chordScale k‖) := by
  have hl : T c + (B - R / 2) * ‖chordScale k‖ ∈
      lowerBounds {r | PenroseWindow r B c (chordScale k)} :=
    fun _ h ↦ PenroseWindow.seedThreshold_add_le h hB (chordScale_ne_zero _)
  have hex (t : ℝ) (ht : T c + B * ‖chordScale k‖ < t) :
      ∃ s < t, PenroseWindow s B c (chordScale k) := by
    obtain ⟨s, hs, hw⟩ := exists_cyclotomicWindow_lt ht
    exact ⟨s, hs, hw.penroseWindow⟩
  obtain ⟨_, -, hw⟩ := hex _ (lt_add_one _)
  refine ⟨le_csInf ⟨_, hw⟩ hl, le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_⟩
  obtain ⟨s, hs, hw⟩ := hex t ht
  exact (csInf_le ⟨_, hl⟩ hw).trans hs.le

variable {ρ : ℝ}

private theorem eventually_large_window (hρ : 0 < ρ) :
    ∀ᶠ k in atTop, R / 2 ≤ ρ / ‖chordScale k‖ := by
  filter_upwards [(tendsto_chordScale.norm.const_mul (R / 2)).eventually_lt_const
    (show R / 2 * ‖(0 : ℂ)‖ < ρ by simpa)] with k hk
  exact (le_div_iff₀ (norm_pos_iff.mpr (chordScale_ne_zero k))).mpr hk.le

/-- With the physical disk held fixed, the infimum for just ten directions
converges to the exact price for all cyclotomic differences. -/
theorem tendsto_sInf_penroseWindow (c : ℂ) (hρ : 0 < ρ) :
    Tendsto (fun k ↦ sInf {r | PenroseWindow r (ρ / ‖chordScale k‖) c (chordScale k)})
      atTop (𝓝 (T c + ρ)) := by
  have lo := ((tendsto_chordScale.norm.const_mul (R / 2)).const_sub ρ).const_add (T c)
  rw [norm_zero, mul_zero, sub_zero] at lo
  have hb := (eventually_large_window hρ).mono fun k hk ↦ sInf_penroseWindow_mem c k hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [hb] with k hk
    simpa only [sub_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (chordScale_ne_zero k))]
      using hk.1
  · filter_upwards [hb] with k hk
    simpa only [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (chordScale_ne_zero k))] using hk.2

private theorem threshold_add_le_of_eventually (hρ : 0 < ρ)
    (hw : ∀ᶠ k in atTop, PenroseWindow r (ρ / ‖chordScale k‖) c (chordScale k)) :
    T c + ρ ≤ r := by
  refine le_of_tendsto (tendsto_sInf_penroseWindow c hρ) ?_
  filter_upwards [hw, eventually_large_window hρ] with k hk hb
  exact csInf_le ⟨_, fun _ h ↦ PenroseWindow.seedThreshold_add_le h hb (chordScale_ne_zero k)⟩ hk

private theorem window_at_physical_radius (hr : R < r - ρ) (hc : T c + ρ ≤ r) (k : ℕ) :
    PenroseWindow r (ρ / ‖chordScale k‖) c (chordScale k) := by
  have hw := cyclotomicWindow_of_infinite hr
    ((infinite_orbit_iff_seedThreshold_le five_radii_window).mpr (le_sub_iff_add_le.mpr hc))
    (ρ / ‖chordScale k‖) k
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (chordScale_ne_zero k)), sub_add_cancel] at hw
  exact hw.penroseWindow

/-- Above a noncritical centre threshold, eventual feasibility on a fixed physical
disk already implies feasibility at every scale, including at the price itself. -/
theorem eventually_penroseWindow_iff (hρ : 0 < ρ) (hc : R < T c) :
    (∀ᶠ k in atTop, PenroseWindow r (ρ / ‖chordScale k‖) c (chordScale k)) ↔ T c + ρ ≤ r :=
  ⟨threshold_add_le_of_eventually hρ, fun hr ↦ Eventually.of_forall
    (window_at_physical_radius (hc.trans_le (le_sub_iff_add_le.mpr hr)) hr)⟩

/-- With a uniform strict margin the fixed-disk price test holds at every centre. -/
theorem strict_penroseWindow_iff (hρ : 0 < ρ) :
    (∃ s < r, ∀ k, PenroseWindow s (ρ / ‖chordScale k‖) c (chordScale k)) ↔ T c + ρ < r := by
  constructor
  · rintro ⟨s, hs, hw⟩
    exact (threshold_add_le_of_eventually hρ (Eventually.of_forall hw)).trans_lt hs
  intro h
  obtain ⟨s, hs, hs'⟩ := exists_between h
  have hc := (isLeast_seedThreshold five_radii_window).2 (mem_range_self c)
  exact ⟨s, hs', window_at_physical_radius (hc.trans_lt (lt_sub_iff_add_lt.mpr hs)) hs.le⟩

end TDCSG.Walls.FiniteCut
