/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.Orbit
public import TDCSG.Continuation.RadiusEndpoint
public import TDCSG.Continuation.GermFiveExit
public import TDCSG.Continuation.AnalyticHullExact
import TDCSG.Continuation.AnalyticDensity

/-!
# Disk continuation detected by a two-point tensor
-/

@[expose] public section

open TDCSG.Continuation TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical
open scoped ENNReal Real

namespace TDCSG.Tensor

noncomputable section

/-- Strict disk reachability. -/
def strict (n : ℕ) (r : ℝ) : Setoid ℂ where
  r x y := y ∈ strictOrbit n r x
  iseqv := ⟨mem_strictOrbit_self n r, fun h ↦ mem_strictOrbit_comm.mp h,
    fun h h' ↦ (strictOrbit_eq_of_mem h).subset h'⟩

/-- Closed disk reachability. -/
def closed (n : ℕ) (r : ℝ) : Setoid ℂ where
  r x y := y ∈ orbit n n r r x
  iseqv := ⟨mem_orbit_self n n r r, fun {x _} h ↦
    (orbit_eq_of_mem h).symm.subset (mem_orbit_self n n r r x),
    fun h h' ↦ (orbit_eq_of_mem h).subset h'⟩

/-- Endpoint relation of the analytic hull. -/
def hull (n : ℕ) (r : ℝ) : Setoid ℂ where
  r x y := ∃ g, Hull n r g x ∧ g x = y
  iseqv := by
    refine ⟨fun x ↦ ⟨id, .strict ⟨r - 1, by linarith, [], rfl, trivial⟩, rfl⟩, ?_, ?_⟩
    · rintro x _ ⟨g,h,rfl⟩
      obtain ⟨w,rfl⟩ := h.word
      have hi := (disks n).isometry_run (w.reverse.map inverseLetter)
      rw [run_disks] at hi
      have hl := globalWord_reverse_inverse n w
      exact ⟨_, h.inv hl (Function.LeftInverse.rightInverse_of_injective hl hi.injective), hl x⟩
    · rintro x _ _ ⟨g,h,rfl⟩ ⟨f,hf,rfl⟩
      exact ⟨_, h.trans hf, rfl⟩

variable {n : ℕ} {r : ℝ} {x y : ℂ}

theorem strict_pair_pos_iff (hn : n ≠ 0) (hr : 0 < r) (hne : x ≠ y) :
    0 < pairValue (strict n r) x y ↔ (disks n).endpoint x y < ENNReal.ofReal r :=
  (pairValue_pos_iff _ hne).trans (mem_strictOrbit_iff_endpoint_lt hn hr)

/-- Recover the extended endpoint threshold, including the empty-infimum case. -/
theorem endpoint_eq_iInf_pair (hn : n ≠ 0) (hne : x ≠ y) :
    (disks n).endpoint x y =
      ⨅ r : ℝ, ⨅ _ : 0 < r, ⨅ _ : 0 < pairValue (strict n r) x y, ENNReal.ofReal r := by
  refine le_antisymm (le_iInf fun r ↦ le_iInf fun hr ↦ le_iInf fun h ↦
    ((strict_pair_pos_iff hn hr hne).mp h).le) ?_
  apply le_of_forall_gt
  intro t ht
  obtain ⟨u,hu,hut⟩ := exists_between ht
  have he := ENNReal.ofReal_toReal (hut.trans_le le_top).ne
  have hp := ENNReal.toReal_pos ((bot_le.trans_lt hu).ne') (hut.trans_le le_top).ne
  have hv := (strict_pair_pos_iff hn hp hne).mpr (hu.trans_eq he.symm)
  refine lt_of_le_of_lt ?_ hut
  refine iInf_le_of_le u.toReal ?_
  refine iInf_le_of_le hp ?_
  exact iInf_le_of_le hv he.le

/-- At a finite endpoint threshold, positivity tests for a word of exactly that cost. -/
theorem closed_pair_pos_iff_attained (hn : n ≠ 0) (hr : 0 ≤ r) (hne : x ≠ y)
    (he : (disks n).endpoint x y = ENNReal.ofReal r) :
    0 < pairValue (closed n r) x y ↔
      ∃ w, globalWord n w x = y ∧ wordCost n w x = r := by
  rw [pairValue_pos_iff _ hne]
  change y ∈ orbit n n r r x ↔ _
  rw [mem_orbit_iff_active hn]
  constructor
  · rintro ⟨g,hg,rfl⟩
    have hrad : radius n g x = ENNReal.ofReal r :=
      hg.radius_le.antisymm (he ▸ (disks n).endpoint_le_radius g x)
    obtain ⟨w,hw,hc⟩ := (active_iff_attained hr hrad).mp hg
    exact ⟨_, congrFun hw _, hc⟩
  · rintro ⟨w,rfl,hw⟩
    exact ⟨_, ⟨w, rfl, (wordCost_le_iff hr).mp hw.le⟩, rfl⟩

local notation "S" => necklaceRadius 5
local notation "c₅" => fiveContact
local notation "y₅" => Letter.a.glob 5 fiveContact

theorem five_exit_chord : dist c₅ y₅ = 2 * S * Real.sin (π / 5) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < π / 5) (by linarith [Real.pi_pos])
  have hf : Letter.a.factor 5 = Complex.exp (Complex.I * ((-(2 * π / 5) : ℝ) : ℂ)) := by
    simp only [Letter.factor, Nat.cast_ofNat, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    ring
  rw [dist_comm, dist_eq_norm, show y₅ - c₅ =
      (Letter.a.factor 5 - 1) * (c₅ - leftCenter) by
        simp only [Letter.glob, Letter.center]; ring,
    norm_mul, ← dist_eq_norm c₅ leftCenter, five_exit_radius.1, hf,
    Complex.norm_exp_I_mul_ofReal_sub_one, show -(2 * π / 5) / 2 = -(π / 5) by ring,
    Real.sin_neg, mul_neg, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
  ring

/-- At the fivefold exit the closed and hull tensors detect the same chord. -/
theorem five_exit_pair :
    pairValue (strict 5 S) c₅ y₅ = 0 ∧
    pairValue (closed 5 S) c₅ y₅ = 2 * S * Real.sin (π / 5) ∧
    pairValue (hull 5 S) c₅ y₅ = 2 * S * Real.sin (π / 5) := by
  classical
  have hs : ¬ (strict 5 S).r c₅ y₅ := five_exit_not_strict
  have hc : (closed 5 S).r c₅ y₅ := five_exit_radius.2.1.mem_orbit
  have hh : (hull 5 S).r c₅ y₅ :=
    ⟨Letter.a.glob 5, hull_of_endpoints (.inl rfl)
      ((inner_lt_two le_rfl).trans two_lt_necklaceRadius_five) ⟨[.a], rfl⟩
      (fiveNecklace_subset_openUnion fiveContact_mem) five_exit_mem_openUnion, rfl⟩
  simp only [pairValue_eq, ite_eq_right hs, ite_eq_left hc, ite_eq_left hh,
    five_exit_chord, and_self]

/-- The cost of reaching the exit agrees with that of the indicated affine map. -/
theorem five_exit_endpoint : (disks 5).endpoint c₅ y₅ = ENNReal.ofReal S := by
  refine ((disks 5).endpoint_le_radius (Letter.a.glob 5) c₅).trans_eq
    five_exit_radius.2.2 |>.antisymm ?_
  exact not_lt.mp fun h ↦ five_exit_not_strict
    ((mem_strictOrbit_iff_endpoint_lt (by decide) (by linarith [two_lt_necklaceRadius_five])).mpr h)

end

end TDCSG.Tensor
