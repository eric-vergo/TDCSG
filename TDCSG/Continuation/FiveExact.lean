/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AttainmentExact
public import TDCSG.Continuation.Holonomy
public import TDCSG.Continuation.GermRadius
public import TDCSG.Continuation.Five

/-!
# Exact strict domains at the fivefold threshold

The necklace is one orbit. At its corner, inserting powers of the strict
two-step loop supplies every possible slope between any two of its points.
-/

public section

open Metric TDCSG.Supercritical TDCSG.Supercritical.Necklace TDCSG.CriticalRadius
open scoped Real

namespace TDCSG.Continuation

local notation "S" => necklaceRadius 5

variable {n : ℕ} {r : ℝ} {x y p : ℂ} {g : ℂ → ℂ}

private theorem motion_of_mem (hn : n ≠ 0) (h : y ∈ strictOrbit n r x) :
    Nonempty (Motion n r x y) := by
  obtain ⟨s, hs, hy⟩ := h
  obtain ⟨a, ha, rfl⟩ := (mem_orbit_iff_active hn).mp hy
  obtain ⟨m, _⟩ := (strict_active_iff_motion hn).mp
    (show ∃ t < r, Active n t a x from ⟨s, hs, ha⟩)
  exact ⟨m⟩

private theorem loop_power (a : Motion n r p p) (k : ℕ) :
    ∃ b : Motion n r p p, b.slope = a.slope ^ k := by
  induction k with
  | zero => exact ⟨Motion.refl _ _ _, (pow_zero _).symm⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨a.trans b, by rw [pow_succ, ← hb]; rfl⟩

/-- A primitive loop at an intermediate point permits any represented motion
between the endpoints, regardless of its original word price. -/
theorem strict_of_primitive_loop [NeZero n] (a : Motion n r x p) (b : Motion n r p (g x))
    (c : Motion n r p p) (hc : IsPrimitiveRoot c.slope n)
    (hg : ∃ w, globalWord n w = g) : x ∈ strictDomain n r g := by
  have hn := NeZero.ne n
  obtain ⟨w, hw⟩ := hg
  have h : ∃ s < wordCost n w x + 1, Active n s g x :=
    ⟨_, lt_add_one _, w, hw, (wordCost_le_iff (wordCost_nonneg n w x)).mp le_rfl⟩
  obtain ⟨m, hm⟩ := (strict_active_iff_motion hn).mp h
  have hpow : (m.slope / (b.slope * a.slope)) ^ n = 1 := by
    rw [div_pow, mul_pow, m.slope_pow hn, a.slope_pow hn, b.slope_pow hn, one_mul, div_one]
  obtain ⟨k, _, hk⟩ := hc.eq_pow_of_pow_eq_one hpow
  obtain ⟨d, hd⟩ := loop_power c k
  have hs : ((a.trans d).trans b).slope = m.slope := by
    change b.slope * (d.slope * a.slope) = m.slope
    rw [hd, hk, mul_left_comm]
    exact div_mul_cancel₀ _ (mul_ne_zero (b.slope_ne_zero hn) (a.slope_ne_zero hn))
  apply (strict_active_iff_motion hn).mpr
  refine ⟨(a.trans d).trans b, ?_⟩
  exact (show ((a.trans d).trans b).act = m.act by unfold Motion.act; rw [hs]).trans hm

theorem strict_of_necklace_endpoints (hg : ∃ w, globalWord 5 w = g)
    (hx : x ∈ fiveNecklace) (hy : g x ∈ fiveNecklace) : x ∈ strictDomain 5 S g := by
  rw [← five_strictOrbit_corner] at hx hy
  obtain ⟨a⟩ := motion_of_mem (by decide) hx
  obtain ⟨b⟩ := motion_of_mem (by decide) hy
  have hr : √5 - 1 < S := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), two_lt_necklaceRadius_five]
  exact strict_of_primitive_loop (a.symm (by decide)) b _ (fiveLoop_primitive hr) hg

/-- A represented nonidentity motion is strict exactly when both endpoints are
interior and their necklace membership agrees. -/
theorem five_strictDomain_iff (hg : ∃ w, globalWord 5 w = g) (hne : g ≠ id) :
    x ∈ strictDomain 5 S g ↔ x ∈ openUnion S ∧ g x ∈ openUnion S ∧
      (x ∈ fiveNecklace ↔ g x ∈ fiveNecklace) := by
  constructor
  · rintro ⟨s, hs, ha⟩
    have hsub : closedUnion s ⊆ openUnion S :=
      Set.union_subset_union (closedBall_subset_ball hs) (closedBall_subset_ball hs)
    have hy : g x ∈ strictOrbit 5 S x := ⟨s, hs, ha.mem_orbit⟩
    exact ⟨hsub (ha.endpoints hne).1, hsub (ha.endpoints hne).2,
      fun h ↦ (five_strictOrbit_necklace h).subset hy,
      fun h ↦ (five_strictOrbit_necklace h).subset (mem_strictOrbit_comm.mp hy)⟩
  · rintro ⟨hx, hy, he⟩
    by_cases h : x ∈ fiveNecklace
    · exact strict_of_necklace_endpoints hg h (he.mp h)
    · exact strict_of_supercritical_endpoints five_admissible (.inr ⟨rfl, rfl⟩)
        hg hx hy (fun _ _ ↦ h) (fun _ _ ↦ he.not.mp h)

end TDCSG.Continuation

end
