/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalLimit

/-!
# Persistence under unequal inward endpoint velocities

Algebraic offsets and the endpoint velocity prevent a root coordinate from meeting both a
lower and an upper endpoint in a finite activity test. Its activity pattern therefore occurs on
an open interval after a small inward motion of the windows.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Filter MeasureTheory Set Topology
open scoped BigOperators

variable {ι κ : Type*} (G : IntervalSystem ι κ) {D : ℝ →ₗ[ℚ] ℝ}

private theorem eventually_preserves_activity (hD : G.Inward D) (x : ℝ)
    {F : Set (ι × ℝ)} (hF : F.Finite) (halg : ∀ p ∈ F, IsAlgebraic ℚ p.2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ a b : ℝ, a < b ∧
      ∀ z ∈ Ioo a b, ∀ p ∈ F,
        (G.deform D t).Active 0 (move z p) ↔ G.Active 0 (move x p) := by
  -- If the root meets an endpoint, put the entire open interval on its inward side.
  let s := if 0 < D x then D x else D x - 1
  let a (t : ℝ) := x + t * s
  let b (t : ℝ) := x + t * (s + 1)
  have hlt {u v : ℝ} (huv : u < v) (c d : ℝ) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), u + t * c < v + t * d := by
    have hc (y r : ℝ) : ContinuousAt (fun t ↦ y + t * r) (0 : ℝ) :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact ((hc u c).eventually_lt (hc v d) (by simpa using huv)).filter_mono nhdsWithin_le_nhds
  have hlo (l : ℝ) (hl : 0 < D l) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ Ioo (a t) (b t),
      l + t * D l ≤ z ↔ l ≤ x := by
    rcases lt_trichotomy l x with h | rfl | h
    · filter_upwards [hlt h (D l) s] with t ht z hz
      exact iff_of_true (ht.trans hz.1).le h.le
    · exact Eventually.of_forall fun t z hz ↦
        iff_of_true (by simpa only [a, s, ite_eq_left hl] using hz.1.le) le_rfl
    · filter_upwards [hlt h (s + 1) (D l)] with t ht z hz
      exact iff_of_false (hz.2.trans ht).not_ge h.not_ge
  have hhi (u : ℝ) (hu : D u < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ Ioo (a t) (b t),
      z ≤ u + t * D u ↔ x ≤ u := by
    rcases lt_trichotomy u x with h | rfl | h
    · filter_upwards [hlt h (D u) s] with t ht z hz
      exact iff_of_false (ht.trans hz.1).not_ge h.not_ge
    · exact Eventually.of_forall fun t z hz ↦
        iff_of_true (by
          simpa only [b, s, ite_eq_right hu.not_gt, sub_add_cancel] using hz.2.le) le_rfl
    · filter_upwards [hlt h (s + 1) (D u)] with t ht z hz
      exact iff_of_true (hz.2.trans ht).le h.le
  have htest (p : ι × ℝ) (hp : p ∈ F) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ Ioo (a t) (b t),
      (G.deform D t).Active 0 (move z p) ↔ G.Active 0 (move x p) := by
    have hl : 0 < D (G.lo p.1 - p.2) := by
      simpa only [map_sub, hD.alg _ (halg p hp), sub_zero] using hD.lo p.1
    have hu : D (G.hi p.1 - p.2) < 0 := by
      simpa only [map_sub, hD.alg _ (halg p hp), sub_zero] using hD.hi p.1
    filter_upwards [hlo _ hl, hhi _ hu] with t ht ht' z hz
    rw [G.active_deform_move_iff_mem_movingIcc hD t z p (halg p hp)]
    have hzero := G.active_deform_move_iff_mem_movingIcc hD 0 x p (halg p hp)
    rw [deform_zero, movingIcc_zero] at hzero
    rw [hzero]
    exact and_congr (ht z hz) (ht' z hz)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  filter_upwards [hF.eventually_all.2 htest, hpos] with t ht ht'
  exact ⟨a t, b t, by simp [a, b, mul_add, ht'], fun z hz p hp ↦ ht p hp z hz⟩

/-- An infinite component survives some positive uniform erosion when shifts are algebraic
and a rational-linear map vanishing on algebraic offsets moves every endpoint strictly inward. -/
theorem exists_pos_infinite_component_of_inward [Finite ι] [Finite κ] (hD : G.Inward D)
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
  obtain ⟨M, heq⟩ := G.eventually_integral_weight_eq_truncated_deform hD ha hfin
  obtain ⟨⟨i, x⟩, hinf⟩ := hinf
  have hx : G.Active 0 (i, x) := by
    by_contra hi
    refine hinf ((finite_singleton (i, x)).subset (G.comp_subset_of_step (mem_singleton _) ?_))
    intro v w hv hs
    obtain rfl := mem_singleton_iff.1 hv
    exact (hi hs.mem_of_edgesOn.1).elim
  obtain ⟨F, hF, hroot, halg, _, hshape⟩ := G.exists_finite_shape_test_deform D ha i M
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, hsum, ⟨a, b, hab, htest⟩, ht⟩ :=
    (heq.and ((G.eventually_preserves_activity hD x hF halg).and hpos)).exists
  let H := G.deform D t
  have hgap (z : ℝ) (hz : z ∈ Ioo a b) :
      H.truncated M 0 (i, z) < H.weight 0 (i, z) := by
    have hactive : H.Active 0 (i, z) := by
      simpa only [move, zero_add] using
        (htest z hz (i, 0) hroot).2 (by simpa only [move, zero_add] using hx)
    have hsmall : ¬ H.Small 0 (i, z) M := by
      intro hs
      have hshape' := hshape t z 0 x
      rw [deform_zero] at hshape'
      exact hinf ((H.small_iff_of_shape_eq (hshape' (htest z hz) hs)).1 hs).1
    have hc : 0 < (H.comp (H.edges 0) (i, z)).ncard :=
      (Set.ncard_pos (hD.finite_comp_deform hfin ht _)).2 ⟨_, mem_comp_self⟩
    have hc' : 0 < ((H.comp (H.edges 0) (i, z)).ncard : ℝ) := by exact_mod_cast hc
    simpa only [truncated, ite_eq_right hsmall, weight, ite_eq_left hactive] using inv_pos.mpr hc'
  have hw (j : ι) := G.integrable_weight_deform hD ha t j
  have hm (j : ι) := (G.hasMovingIntegral_truncated_deform hD ha j M).integrable t
  have hlt : (∫ z : ℝ, H.truncated M 0 (i, z)) < ∫ z : ℝ, H.weight 0 (i, z) := by
    have hsupport : Ioo a b ⊆ Function.support (fun z ↦ H.weight 0 (i, z) -
        H.truncated M 0 (i, z)) := fun z hz ↦ (sub_pos.mpr (hgap z hz)).ne'
    have hgapint := (integral_pos_iff_support_of_nonneg
      (fun z ↦ sub_nonneg.mpr (H.truncated_le_weight M 0 (i, z))) ((hw i).sub (hm i))).2
      (((Measure.measure_Ioo_pos volume).2 hab).trans_le (measure_mono hsupport))
    rwa [integral_sub (hw i) (hm i), sub_pos] at hgapint
  have hsumlt := Finset.sum_lt_sum (fun j _ ↦
    integral_mono (hm j) (hw j) (fun z ↦ H.truncated_le_weight M 0 (j, z)))
      ⟨i, Finset.mem_univ i, hlt⟩
  exact hsumlt.ne hsum.symm

end TDCSG.CriticalRadius.IntervalSystem
