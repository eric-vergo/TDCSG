/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalLimit

/-!
# Persistence under unequal inward endpoint velocities

An infinite component contains a root avoiding all endpoints of its finite activity tests.
The same activity pattern occurs on an open interval after a small inward deformation, even
if some endpoints stay fixed.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Filter MeasureTheory Set Topology
open scoped BigOperators

variable {ι κ : Type*} (G : IntervalSystem ι κ) {D : ℝ →ₗ[ℚ] ℝ}

private theorem eventually_preserves_activity (hD : G.WeakInward D) (x : ℝ)
    {F : Set (ι × ℝ)} (hF : F.Finite) (halg : ∀ p ∈ F, IsAlgebraic ℚ p.2)
    (havoid : ∀ p ∈ F, G.lo p.1 - p.2 ≠ x ∧ G.hi p.1 - p.2 ≠ x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ a b : ℝ, a < b ∧
      ∀ z ∈ Ioo a b, ∀ p ∈ F,
        (G.deform D t).Active 0 (move z p) ↔ G.Active 0 (move x p) := by
  have hcompare (u : ℝ) (hu : u ≠ x) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ Ioo x (x + t),
      (moveEndpoint D t u ≤ z ↔ u ≤ x) ∧ (z ≤ moveEndpoint D t u ↔ x ≤ u) := by
    have hc : ContinuousAt (fun t ↦ moveEndpoint D t u) (0 : ℝ) :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    rcases hu.lt_or_gt with h | h
    · filter_upwards [hc.eventually (gt_mem_nhds (by simpa [moveEndpoint] using h))] with
        t ht z hz
      exact ⟨iff_of_true (ht.trans hz.1).le h.le, iff_of_false (ht.trans hz.1).not_ge h.not_ge⟩
    · have hx : ContinuousAt (fun t : ℝ ↦ x + t) 0 := continuousAt_const.add continuousAt_id
      filter_upwards [hx.eventually_lt hc (by simpa [moveEndpoint] using h)] with t ht z hz
      exact ⟨iff_of_false (hz.2.trans ht).not_ge h.not_ge, iff_of_true (hz.2.trans ht).le h.le⟩
  have htest (p : ι × ℝ) (hp : p ∈ F) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ Ioo x (x + t),
      (G.deform D t).Active 0 (move z p) ↔ G.Active 0 (move x p) := by
    filter_upwards [hcompare _ (havoid p hp).1, hcompare _ (havoid p hp).2] with t hl hu z hz
    rw [hD.active_deform_move_iff_mem_movingIcc t z p (halg p hp)]
    have hzero := hD.active_deform_move_iff_mem_movingIcc 0 x p (halg p hp)
    rw [deform_zero, movingIcc_zero] at hzero
    rw [hzero]
    exact and_congr (hl z hz).1 (hu z hz).2
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  filter_upwards [(hF.eventually_all.2 htest).filter_mono nhdsWithin_le_nhds, hpos] with t ht hp
  exact ⟨x, x + t, lt_add_of_pos_right _ hp, fun z hz p hp ↦ ht p hp z hz⟩

/-- An infinite component survives some positive weakly inward deformation when shifts are algebraic
and a rational-linear map vanishing on algebraic offsets moves every endpoint weakly inward. -/
theorem exists_pos_infinite_component_of_weakInward [Finite ι] [Finite κ] (hD : G.WeakInward D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hinf : ∃ v, (G.comp (G.edges 0) v).Infinite) :
    ∃ t > 0, ∃ v, ((G.deform D t).comp ((G.deform D t).edges 0) v).Infinite := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  by_contra h
  have hdef (t : ℝ) (ht : 0 < t) (v : ι × ℝ) :
      ((G.deform D t).comp ((G.deform D t).edges 0) v).Finite := by
    by_contra hv
    exact h ⟨t, ht, v, hv⟩
  have hfin (s : ℝ) (hs : 0 < s) (v : ι × ℝ) : (G.comp (G.edges s) v).Finite := by
    obtain ⟨t, hsub, ht⟩ := ((G.eventually_edges_subset_deform D hs).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := Ioi 0))).exists
    exact (hdef t ht v).subset fun _ hv ↦ Reach.mono hv hsub
  obtain ⟨M, heq⟩ := hD.eventually_integral_weight_eq_truncated_deform ha hfin hdef
  -- Choose a label occurring infinitely often, then avoid its finitely many test endpoints.
  obtain ⟨v, hv⟩ := hinf
  have hfiber : ∃ i, {x : ℝ | (i, x) ∈ G.comp (G.edges 0) v}.Infinite := by
    by_contra! h
    refine hv ((finite_iUnion fun i ↦ (h i).image (Prod.mk i)).subset ?_)
    rintro ⟨i, x⟩ hx
    exact mem_iUnion.mpr ⟨i, x, hx, rfl⟩
  obtain ⟨i, hi⟩ := hfiber
  obtain ⟨F, hF, hroot, halg, _, hshape⟩ := G.exists_finite_shape_test_deform D ha i M
  obtain ⟨x, hxv, hex⟩ := hi.exists_notMem_finite
    ((hF.image (fun p ↦ G.lo p.1 - p.2)).union (hF.image (fun p ↦ G.hi p.1 - p.2)))
  have havoid (p : ι × ℝ) (hp : p ∈ F) : G.lo p.1 - p.2 ≠ x ∧ G.hi p.1 - p.2 ≠ x :=
    ⟨fun he ↦ hex (Or.inl ⟨p, hp, he⟩), fun he ↦ hex (Or.inr ⟨p, hp, he⟩)⟩
  have hinf : (G.comp (G.edges 0) (i, x)).Infinite := by
    rw [comp_eq_of_mem (show (i, x) ∈ G.comp (G.edges 0) v from hxv)]
    exact hv
  have hx : G.Active 0 (i, x) := by
    by_contra hi
    refine hinf ((finite_singleton (i, x)).subset (G.comp_subset_of_step (mem_singleton _) ?_))
    intro v w hv hs
    obtain rfl := mem_singleton_iff.1 hv
    exact (hi hs.mem_of_edgesOn.1).elim
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, hsum, ⟨a, b, hab, htest⟩, ht⟩ :=
    (heq.and ((G.eventually_preserves_activity hD x hF halg havoid).and hpos)).exists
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
      (Set.ncard_pos (hdef t ht _)).2 ⟨_, mem_comp_self⟩
    have hc' : 0 < ((H.comp (H.edges 0) (i, z)).ncard : ℝ) := by exact_mod_cast hc
    simpa only [truncated, ite_eq_right hsmall, weight, ite_eq_left hactive] using inv_pos.mpr hc'
  have hw (j : ι) := hD.integrable_weight_deform ha t j
  have hm (j : ι) := (hD.hasMovingIntegral_truncated_deform ha j M).integrable t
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

/-- An infinite component survives some positive uniform erosion when shifts are algebraic
and a rational-linear map vanishing on algebraic offsets moves every endpoint strictly inward. -/
theorem exists_pos_infinite_component_of_inward [Finite ι] [Finite κ] (hD : G.Inward D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e))
    (hinf : ∃ v, (G.comp (G.edges 0) v).Infinite) :
    ∃ t > 0, ∃ v, (G.comp (G.edges t) v).Infinite := by
  obtain ⟨t, ht, v, hv⟩ := G.exists_pos_infinite_component_of_weakInward hD.weak ha hinf
  obtain ⟨s, hs, hsub⟩ := hD.exists_edges_deform_subset ht
  exact ⟨s, hs, v, hv.mono fun _ hw ↦ Reach.mono hw hsub⟩

end TDCSG.CriticalRadius.IntervalSystem
