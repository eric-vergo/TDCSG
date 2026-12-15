/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ReturnGermLimit
public import TDCSG.CriticalRadius.RotationCentresSpin

/-!
# Exact and limiting affine returns at the origin

For odd orders every exact return has slope one. A scaled copy supplies
strict endpoints tending to zero with each compatible slope at every larger
radius. At order seven the resulting three germ tests are unconditional
above the certified bound.
-/

@[expose] public section

open Set Filter Topology TDCSG.CriticalRadius TDCSG.CriticalRadius.RotationCentres
open TDCSG.Family

namespace TDCSG.Continuation.ReturnGermLimit

variable {n : ℕ} {s r R : ℝ} {u C : ℂ} {g : Equiv.Perm ℂ}

local notation "B" => (1.623576155884372 : ℝ)

theorem odd_loop (hn : Odd n) (a : Motion n s 0 0) : a = Motion.refl n s 0 := by
  obtain ⟨t, _, ht⟩ := a.legal
  have hinj := not_not.mp (no_collision_zero (r := t) hn)
  have he := hinj (show (a.slope, 0 - a.slope * 0) ∈ reachableFrames n t 0 from ht)
    (show (1, 0) ∈ reachableFrames n t 0 from ReachableFrame.one) (by simp)
  exact Motion.ext (congrArg Prod.fst he)

theorem odd_pathIndependent (hn : Odd n) (p : HolGerm 0) : PathIndependent n s p := by
  have hn₀ : n ≠ 0 := fun he ↦ hn.not_two_dvd_nat (he ▸ dvd_zero _)
  rw [pathIndependent_iff hn₀]
  intro a
  rw [odd_loop hn a, Motion.transport_refl]

/-- The scaled model realizes all powers of one contraction, with no
further loss of radius as the power grows. -/
theorem scaled_motions (hn : 1 < n) (hr : 0 ≤ r) (hlt : r < R) (hC : C ≠ 0)
    (hg : g ∈ GG n n r r) (h : ∀ w ∈ rightDisk R, g (C * w) = C * permB n R w) (hs : r < s) :
    ‖C‖ < 1 ∧ ∀ u : ℂ, u ^ n = 1 → ∀ k : ℕ,
      ∃ a : Motion n s 0 (C ^ k * (1 - u)), a.slope = u := by
  refine ⟨(scaled_centres hn hr hlt hC hg h).1, fun u hu k ↦ ?_⟩
  exact ⟨⟨u, r, hs, (mem_frameEndpoints_iff_reachableFrame (by omega)).mp
    (scaled_rotations hn hr hlt hC hg h hu k)⟩, rfl⟩

theorem seven_scales (hs : B < s) :
    ∃ C : ℂ, IsAlgebraic ℚ C ∧ 0 < ‖C‖ ∧ ‖C‖ < 1 ∧ ∀ u : ℂ, u ^ 7 = 1 →
      ∀ k : ℕ, ∃ a : Motion 7 s 0 (C ^ k * (1 - u)), a.slope = u := by
  obtain ⟨C, g, hC, ha, hg, h⟩ := seven_copy
  exact ⟨C, ha, norm_pos_iff.mpr hC,
    scaled_motions (by decide) (by norm_num) (by norm_num) hC hg h hs⟩

/-- Each nonidentity slope occurs at nonzero strict endpoints arbitrarily close to zero. -/
theorem seven_returns (hs : B < s) (hu : u ^ 7 = 1) (hu' : u ≠ 1) :
    ∃ᶠ y in 𝓝 (0 : ℂ), y ≠ 0 ∧ ∃ a : Motion 7 s 0 y, a.slope = u := by
  obtain ⟨C, -, hC, hc, h⟩ := seven_scales hs
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).mul_const (1 - u)
  rw [zero_mul] at ht
  apply ht.frequently
  apply Eventually.frequently
  exact Eventually.of_forall fun k ↦
    ⟨mul_ne_zero (pow_ne_zero k (norm_pos_iff.mp hC)) (sub_ne_zero.mpr hu'.symm), h u hu k⟩

theorem seven_slope_iff (hs : B < s) : NearSlope 7 s 0 u ↔ u ^ 7 = 1 := by
  rw [NearSlope, mem_closure_iff_frequently]
  constructor
  · intro h
    obtain ⟨_, a, rfl⟩ := h.exists
    exact a.slope_pow (by decide)
  intro hu
  by_cases h : u = 1
  · exact mem_closure_iff_frequently.mp (subset_closure ⟨Motion.refl 7 s 0, h.symm⟩)
  exact (seven_returns hs hu h).mono fun _ hy ↦ hy.2

theorem seven_accPt (hs : B < s) : AccPt (0 : ℂ) (𝓟 (strictOrbit 7 s 0)) := by
  have h := isPrimitiveRoot_factor (by decide : 7 ≠ 0)
  apply accPt_iff_frequently.mpr
  refine (seven_returns hs h.pow_eq_one (h.ne_one (by decide))).mono ?_
  rintro y ⟨hy, a, -⟩
  exact ⟨hy, (motion_iff (by decide)).mp ⟨a⟩⟩

/-- At the origin exact loops impose no condition, limiting slopes select
multiples of seven, and one local representative requires constancy. -/
theorem seven (hs : B < s) (p : HolGerm 0) :
    PathIndependent 7 s p ∧
    (CoeffContinuous 7 s p ↔ ∀ k, p.coeff k ≠ 0 → 7 ∣ k) ∧
    (LocalRepresentative 7 s p ↔ p.val.IsConstant) := by
  have h := isPrimitiveRoot_factor (by decide : 7 ≠ 0)
  exact ⟨odd_pathIndependent (by decide) p,
    coeff_iff_of_primitive (by decide) ((seven_slope_iff hs).mpr h.pow_eq_one) h p,
    representative_iff_of_accPt (by decide) (seven_accPt hs) p⟩

end TDCSG.Continuation.ReturnGermLimit
