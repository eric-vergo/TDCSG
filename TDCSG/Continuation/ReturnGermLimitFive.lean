/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ReturnGermLimit
public import TDCSG.Walls.StarExceptionalOrbitFour
import TDCSG.Continuation.GermRadius

/-!
# Strict motions from registered fivefold charts

Retaining the chart indices determines an exact slope as well as an orbit.
The observations may be made at a radius different from the motion radius.
The source and target need strict threshold slack for motion, while the
two observed orbits need only be infinite above the first radius.
-/

@[expose] public section

open Set Filter Topology TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.FiniteCut TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel

namespace TDCSG.Continuation.ReturnGermLimit

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {s r : ℝ} {x y : ℂ} {E : Set ℂ}

private theorem five_above (hx : T x < s) : R < s :=
  ((isLeast_seedThreshold five_radii).2 (mem_range_self x)).trans_lt hx

/-- An endpoint label specifies the slope, even if changing the realizing word is necessary. -/
theorem five_motion_iff (hx : T x < s) (hy : T y < s) (i : Fin 5) :
    (∃ a : Motion 5 s x y, a.slope = dir i) ↔ ∃ b, weight b = 0 ∧ endpoint x i b = y := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨_, _, w, hw, -⟩ := a.active (by decide)
    obtain ⟨j, b, hb, he⟩ := globalWord_endpoint w
    rw [hw] at he
    have hij : i = j := by
      apply Fin.ext
      apply isPrimitiveRoot_zeta.pow_inj i.isLt j.isLt
      change dir i = dir j
      rw [← ha]
      have h := he (x + 1)
      have h' := he x
      simp only [Motion.act, endpoint] at h h'
      linear_combination h - h'
    subst j
    exact ⟨b, hb, (he x).symm.trans a.act_src⟩
  rintro ⟨a, ha, he⟩
  obtain ⟨t, ht, hts⟩ := exists_between (max_lt hx hy)
  obtain ⟨hxt, hyt⟩ := max_lt_iff.mp ht
  obtain ⟨w, hw⟩ := exists_globalWord_endpoint i ha
  have hg : ∃ w, globalWord 5 w = fun z ↦ dir i * z + (y - dir i * x) := by
    refine ⟨w, funext fun z ↦ ?_⟩
    rw [hw, ← he, endpoint, endpoint]
    ring
  refine ⟨⟨dir i, t, hts, (active_iff_reachableFrame (by decide)).mp
    (active_of_infinite_orbits_five (five_above hxt) hg
      ((infinite_orbit_iff_seedThreshold_le five_radii).mpr hxt.le) ?_)⟩, rfl⟩
  simpa using (infinite_orbit_iff_seedThreshold_le five_radii).mpr hyt.le

/-- The translation aligning the two charts recovers the internal coordinate
of the label. A common erasure with arbitrarily large holes is allowed. -/
theorem five_alignment_iff (hr : R < r) (hx : T x ≤ r) (hy : T y ≤ r)
    (hE : ¬ RelativelyDense E) (i : Fin 5) (u : ℂ) :
    (fun z ↦ z + u) '' sample y 0 r \ E = sample x i r \ E ↔
      ∃ b, weight b = 0 ∧ endpoint x i b = y ∧ internal b = u := by
  have h₀ : sample y 0 r = row r (-y) := by simp [sample_eq_row hr hy]
  constructor
  · intro he
    have he' : (fun z ↦ z + u) '' sample y 0 r = sample x i r := by
      simpa using (recover (i := 0) (j := i) (u := u) (v := 0)
        hr hr hy hx hE (by simpa using he)).1
    have hz : (0 : ℂ) ∈ sample y 0 r :=
      ⟨0, map_zero _, ((internal_eq_zero_iff_proj_eq_zero _).mpr (map_zero _)).symm,
        by simpa using mem_orbit_self 5 5 r r y⟩
    have hu : u ∈ sample x i r := by rw [← he']; exact ⟨0, hz, zero_add u⟩
    obtain ⟨b, hb, rfl, -⟩ := hu
    rw [sample_recenter hr hx i hb, h₀] at he'
    have h := (image_injective.mpr (add_left_injective (internal b))) he'
    exact ⟨b, hb, neg_injective (eq_of_row_eq hr hr h).2.symm, rfl⟩
  rintro ⟨b, hb, he, rfl⟩
  rw [sample_recenter hr hx i hb, he, h₀]

/-- Comparing chart zero of the target with chart `i` of the source
detects strict reachability with the specified slope. -/
theorem five_chart_iff (hr : R < r) (hx : T x ≤ r) (hy : T y ≤ r)
    (hxs : T x < s) (hys : T y < s) (hE : ¬ RelativelyDense E) (i : Fin 5) :
    (∃ a : Motion 5 s x y, a.slope = dir i) ↔
      ∃ u, (fun z ↦ z + u) '' sample y 0 r \ E = sample x i r \ E := by
  simp_rw [five_motion_iff hxs hys, five_alignment_iff hr hx hy hE]
  exact ⟨fun ⟨b, hb, he⟩ ↦ ⟨_, b, hb, he, rfl⟩, fun ⟨_, b, hb, he, _⟩ ↦ ⟨b, hb, he⟩⟩

/-- At the observation radius four a single occupied pair replaces the
comparison of two entire charts for a motion ending at the right tip. -/
theorem five_tip_iff (hx : T x ≤ 4) (hs : 4 < s) (i : Fin 5) :
    (∃ a : Motion 5 s x 5, a.slope = dir i) ↔
      ∃ t, t ∈ sample x i 4 ∧ t - internal cosetOffset ∈ sample x i 4 := by
  rw [five_motion_iff (hx.trans_lt hs) (threshold_five.trans_lt hs),
    ← Four.not_repetitive_iff_pair hx, Four.not_repetitive_iff_tip hx]

/-- Every chart supplies strict, nonstationary returns with its own slope. -/
theorem five_returns (hx : T x < s) (i : Fin 5) :
    ∃ᶠ y in 𝓝 x, y ≠ x ∧ ∃ a : Motion 5 s x y, a.slope = dir i := by
  have ha : AccPt x (𝓟 (physical x i s)) := by
    rw [← mem_derivedSet, derivedSet_physical (five_above hx) hx.le]
    exact subset_closure hx
  have ht : ∀ᶠ y in 𝓝 x, T y < s :=
    (isOpen_lt continuous_threshold continuous_const).eventually_mem hx
  refine ((accPt_iff_frequently.mp ha).and_eventually ht).mono ?_
  rintro y ⟨⟨hne, b, hb, he, -⟩, hy⟩
  exact ⟨hne, (five_motion_iff hx hy i).mpr ⟨b, hb, he⟩⟩

private theorem dir_primitive : IsPrimitiveRoot (dir 1) 5 :=
  isPrimitiveRoot_zeta.pow_of_coprime _ (by decide)

/-- With strict threshold slack the coefficient and function tests do not
depend on the exact stabilizer of the seed. -/
theorem five (hx : T x < s) (p : HolGerm x) :
    (CoeffContinuous 5 s p ↔ ∀ k, p.coeff k ≠ 0 → 5 ∣ k) ∧
    (LocalRepresentative 5 s p ↔ p.val.IsConstant) := by
  have h := five_returns hx 1
  have hu : NearSlope 5 s x (dir 1) :=
    mem_closure_iff_frequently.mpr (h.mono fun _ hy ↦ hy.2)
  refine ⟨coeff_iff_of_primitive (by decide) hu dir_primitive p,
    representative_iff_of_accPt (by decide) (accPt_iff_frequently.mpr (h.mono ?_)) p⟩
  rintro y ⟨hy, a, -⟩
  exact ⟨hy, (motion_iff (by decide)).mp ⟨a⟩⟩

private theorem generator_of_loop (a : Motion 5 s x x) (ha : a.slope ≠ 1) :
    ∃ b : Motion 5 s x x, b.slope = dir 1 := by
  obtain ⟨j, hj, he⟩ := isPrimitiveRoot_zeta.eq_pow_of_pow_eq_one (a.slope_pow (by decide))
  have hj' : j ≠ 0 := fun h ↦ ha (by rw [← he, h, pow_zero])
  have hp : IsPrimitiveRoot a.slope 5 := by
    rw [← he]
    exact isPrimitiveRoot_zeta.pow_of_coprime j (by interval_cases j <;> first | decide | omega)
  obtain ⟨k, -, hk⟩ := hp.eq_pow_of_pow_eq_one dir_primitive.pow_eq_one
  rw [← hk]
  clear hk
  induction k with
  | zero => exact ⟨Motion.refl _ _ _, (pow_zero _).symm⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨a.trans b, by rw [pow_succ, ← hb]; rfl⟩

/-- The remaining distinction between continuity and path independence
can be read from two registered charts of the same seed. -/
theorem five_path_iff (hr : R < r) (hx : T x ≤ r) (hxs : T x < s)
    (hE : ¬ RelativelyDense E) (p : HolGerm x) :
    PathIndependent 5 s p ↔ CoeffContinuous 5 s p ∨
      ¬ ∃ u, (fun z ↦ z + u) '' sample x 0 r \ E = sample x 1 r \ E := by
  rw [← five_chart_iff hr hx hx hxs hxs hE]
  by_cases h : ∃ a : Motion 5 s x x, a.slope = dir 1
  · obtain ⟨a, ha⟩ := h
    have hp : IsPrimitiveRoot a.slope 5 := ha.symm ▸ dir_primitive
    rw [pathIndependent_iff_of_primitive (by decide) a hp, (five hxs p).1]
    exact or_iff_left (not_not.mpr ⟨a, ha⟩) |>.symm
  refine iff_of_true ((pathIndependent_iff (by decide) p).mpr ?_) (.inr h)
  intro a
  have he : a = Motion.refl 5 s x := Motion.ext (by_contra fun hne ↦ h (generator_of_loop a hne))
  rw [he, Motion.transport_refl]

/-- Above the first radius, seeds whose own threshold has not been
strictly crossed have finite strict orbit. All three tests then agree. -/
theorem five_isolated (hs : R < s) (hx : s ≤ T x) (p : HolGerm x) :
    (CoeffContinuous 5 s p ↔ PathIndependent 5 s p) ∧
    (LocalRepresentative 5 s p ↔ PathIndependent 5 s p) := by
  have ha : ¬ AccPt x (𝓟 (strictOrbit 5 s x)) := fun h ↦
    hx.not_gt ((infinite_strictOrbit_five_iff hs).mp (Infinite.of_accPt h))
  refine ⟨⟨fun h ↦ h.pathIndependent (by decide), fun h ↦ ?_⟩,
    representative_iff_of_isolated (by decide) ha p⟩
  rw [accPt_iff_frequently, not_frequently] at ha
  apply (coeff_iff_eventually (by decide) p).mpr
  filter_upwards [ha] with y hy a
  have he : y = x := by_contra fun hne ↦ hy ⟨hne, (motion_iff (by decide)).mp ⟨a⟩⟩
  subst y
  rw [(pathIndependent_iff (by decide) p).mp h]

end TDCSG.Continuation.ReturnGermLimit
