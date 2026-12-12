/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalLimit
import Mathlib.Tactic.Linarith

/-!
# Persistence of infinite interval components

Algebraic offsets and the endpoint velocity prevent a root coordinate from meeting both a
lower and an upper endpoint in a finite activity test. Its activity pattern therefore occurs on
an open interval after a small inward motion of the windows.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Filter MeasureTheory Set Topology
open scoped BigOperators

variable {ι κ : Type*} (G : IntervalSystem ι κ) {D : ℝ →ₗ[ℚ] ℝ}

private theorem eventually_preserves_activity (hD : G.Velocity D) (x : ℝ)
    {F : Set (ι × ℝ)} (hF : F.Finite) (halg : ∀ p ∈ F, IsAlgebraic ℚ p.2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ a b : ℝ, a < b ∧
      ∀ z ∈ Ioo a b, ∀ p ∈ F, G.Active t (move z p) ↔ G.Active 0 (move x p) := by
  classical
  let lower (p : ι × ℝ) := G.lo p.1 - p.2
  let upper (p : ι × ℝ) := G.hi p.1 - p.2
  let hitsLower := ∃ p ∈ F, lower p = x
  let s : ℝ := if hitsLower then 2 else -2
  -- Coincident test endpoints have the same velocity.
  have upper_direction (p : ι × ℝ) (hp : p ∈ F) (hx : upper p = x) : s = -2 := by
    have hn : ¬ hitsLower := by
      rintro ⟨q, hq, hqx⟩
      have heq := congrArg D (hqx.trans hx.symm)
      norm_num [lower, upper, map_sub, hD.lo, hD.hi, hD.alg _ (halg q hq),
        hD.alg _ (halg p hp)] at heq
    exact ite_eq_right hn
  have hslack (a : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), a ≠ x → 4 * t < |a - x| := by
    by_cases h : a = x
    · exact Eventually.of_forall fun _ hn ↦ (hn h).elim
    have hpos : 0 < |a - x| / 4 := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT hpos] with t ht _
    linarith [ht.2]
  have hclose : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ F,
      (lower p ≠ x → 4 * t < |lower p - x|) ∧ (upper p ≠ x → 4 * t < |upper p - x|) :=
    hF.eventually_all.2 fun p _ ↦ (hslack (lower p)).and (hslack (upper p))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  filter_upwards [hclose, hpos] with t hclose ht
  refine ⟨x + s * t - t / 2, x + s * t + t / 2, by linarith, fun z hz p hp ↦ ?_⟩
  have hband : x - 3 * t < z ∧ z < x + 3 * t := by
    by_cases h : hitsLower <;> simp only [s, h, ite_true, ite_false] at hz <;>
      constructor <;> linarith [hz.1, hz.2]
  have hlo : lower p + t ≤ z ↔ lower p ≤ x := by
    rcases lt_trichotomy (lower p) x with h | h | h
    · have hs := (hclose p hp).1 h.ne
      rw [abs_of_neg (sub_neg.mpr h)] at hs
      exact iff_of_true (by linarith [hband.1]) h.le
    · have hs : s = 2 := ite_eq_left ⟨p, hp, h⟩
      rw [hs] at hz
      exact iff_of_true (by linarith [hz.1]) h.le
    · have hs := (hclose p hp).1 h.ne'
      rw [abs_of_pos (sub_pos.mpr h)] at hs
      exact iff_of_false (not_le.mpr (by linarith [hband.2])) (not_le.mpr h)
  have hhi : z ≤ upper p - t ↔ x ≤ upper p := by
    rcases lt_trichotomy (upper p) x with h | h | h
    · have hs := (hclose p hp).2 h.ne
      rw [abs_of_neg (sub_neg.mpr h)] at hs
      exact iff_of_false (not_le.mpr (by linarith [hband.1])) (not_le.mpr h)
    · rw [upper_direction p hp h] at hz
      exact iff_of_true (by linarith [hz.2]) h.symm.le
    · have hs := (hclose p hp).2 h.ne'
      rw [abs_of_pos (sub_pos.mpr h)] at hs
      exact iff_of_true (by linarith [hband.2]) h.le
  have hactive (r y : ℝ) : G.Active r (move y p) ↔
      lower p + r ≤ y ∧ y ≤ upper p - r := by
    dsimp [Active, move, lower, upper]
    refine and_congr ?_ ?_ <;> constructor <;> intro h <;> linarith
  simpa only [hactive, add_zero, sub_zero] using and_congr hlo hhi

/-- An infinite component persists at a positive inward motion of the windows when the shifts
are algebraic and the endpoint velocities are induced by a single rational linear map. -/
theorem exists_pos_infinite_component [Finite ι] [Finite κ] (hD : G.Velocity D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hinf : ∃ v, (G.comp (G.edges 0) v).Infinite) :
    ∃ t > 0, ∃ v, (G.comp (G.edges t) v).Infinite := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  by_contra h
  have hfin (t : ℝ) (ht : 0 < t) (v : ι × ℝ) : (G.comp (G.edges t) v).Finite := by
    by_contra hv
    exact h ⟨t, ht, v, hv⟩
  obtain ⟨M, heq⟩ := G.eventually_integral_weight_eq_truncated hD ha hfin
  obtain ⟨⟨i, x⟩, hinf⟩ := hinf
  have hx : G.Active 0 (i, x) := by
    by_contra hi
    refine hinf ((finite_singleton (i, x)).subset (G.comp_subset_of_step (mem_singleton _) ?_))
    intro v w hv hs
    obtain rfl := mem_singleton_iff.1 hv
    exact (hi hs.mem_of_edgesOn.1).elim
  obtain ⟨F, hF, hroot, halg, _, hshape⟩ := G.exists_finite_shape_test ha i M
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, hsum, ⟨a, b, hab, htest⟩, ht⟩ :=
    (heq.and ((G.eventually_preserves_activity hD x hF halg).and hpos)).exists
  have hgap (z : ℝ) (hz : z ∈ Ioo a b) : G.truncated M t (i, z) < G.weight t (i, z) := by
    have hactive : G.Active t (i, z) := by
      simpa only [move, zero_add] using
        (htest z hz (i, 0) hroot).2 (by simpa only [move, zero_add] using hx)
    have hsmall : ¬ G.Small t (i, z) M := fun hs ↦ hinf
      ((G.small_iff_of_shape_eq (hshape t z 0 x (htest z hz) hs)).1 hs).1
    have hc : 0 < (G.comp (G.edges t) (i, z)).ncard :=
      (Set.ncard_pos (hfin t ht _)).2 ⟨_, mem_comp_self⟩
    have hc' : 0 < ((G.comp (G.edges t) (i, z)).ncard : ℝ) := by exact_mod_cast hc
    simpa only [truncated, ite_eq_right hsmall, weight, ite_eq_left hactive] using inv_pos.mpr hc'
  have hw (j : ι) := G.integrable_weight hD ha t j
  have hm (j : ι) := (G.hasMovingIntegral_truncated hD ha j M).integrable t
  have hlt : (∫ z : ℝ, G.truncated M t (i, z)) < ∫ z : ℝ, G.weight t (i, z) := by
    have hsupport : Ioo a b ⊆ Function.support (fun z ↦ G.weight t (i, z) -
        G.truncated M t (i, z)) := fun z hz ↦ (sub_pos.mpr (hgap z hz)).ne'
    have hgapint := (integral_pos_iff_support_of_nonneg
      (fun z ↦ sub_nonneg.mpr (G.truncated_le_weight M t (i, z))) ((hw i).sub (hm i))).2
      (((Measure.measure_Ioo_pos volume).2 hab).trans_le (measure_mono hsupport))
    rwa [integral_sub (hw i) (hm i), sub_pos] at hgapint
  have hsumlt := Finset.sum_lt_sum (fun j _ ↦
    integral_mono (hm j) (hw j) (fun z ↦ G.truncated_le_weight M t (j, z)))
      ⟨i, Finset.mem_univ i, hlt⟩
  exact hsumlt.ne hsum.symm

end TDCSG.CriticalRadius.IntervalSystem
