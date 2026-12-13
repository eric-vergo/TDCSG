/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalInward
import Mathlib.Tactic.Linarith

/-!
# Kept occurrences under unequal inward velocities

Keep the original priority throughout the deformation. An earlier walk below the moved
cutoff translates back to the finite reference component. Order comparisons on this one
component therefore suffice for all competing walks. If no positive erosion has a discarded
occurrence, a stationary upper endpoint may still be discarded.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Filter Set Topology

variable {ι κ : Type*} {G : IntervalSystem ι κ} {D : ℝ →ₗ[ℚ] ℝ}

/-- Near zero the two tests for availability give a single moving interval. -/
theorem WeakInward.eventually_mem_edges_deform (hD : G.WeakInward D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) (e : κ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, (e, x) ∈ (G.deform D t).edges 0 ↔
      x ∈ movingIcc D t (G.lower e) (G.upper e) := by
  filter_upwards [eventually_moveEndpoint_max_min (D := D) (G.lo (G.src e))
    (G.lo (G.dst e) - G.shift e), eventually_moveEndpoint_max_min (D := D) (G.hi (G.src e))
    (G.hi (G.dst e) - G.shift e)] with t hlo hhi x
  have hl := hD.active_deform_move_iff_mem_movingIcc t x (G.src e, 0) isAlgebraic_zero
  have hr := hD.active_deform_move_iff_mem_movingIcc t x (G.dst e, G.shift e) (ha e)
  simp only [move, zero_add, sub_zero] at hl
  simp only [move, add_comm (G.shift e)] at hr
  change (G.deform D t).Active 0 (G.src e, x) ∧
    (G.deform D t).Active 0 (G.dst e, x + G.shift e) ↔
    moveEndpoint D t (G.lower e) ≤ x ∧ x ≤ moveEndpoint D t (G.upper e)
  rw [hl, hr, lower, upper, ← hlo.1, ← hhi.2, max_le_iff, le_min_iff]
  simp only [movingIcc, mem_Icc, moveEndpoint]
  tauto

/-- The availability test for strictly inward velocities. -/
theorem Inward.eventually_mem_edges_deform (hD : G.Inward D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) (e : κ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, (e, x) ∈ (G.deform D t).edges 0 ↔
      x ∈ movingIcc D t (G.lower e) (G.upper e) :=
  hD.weak.eventually_mem_edges_deform ha e

variable [LinearOrder κ] {e : κ} {x₀ t₀ c : ℝ}

/-- Among available occurrences the discarded ones are precisely those at or above
the moving cutoff, for every sufficiently small positive deformation. -/
theorem Cutoff.eventually_discard_deform_iff_of_weakInward
    (hc : G.Cutoff e x₀ t₀ c) (hD : G.WeakInward D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) (hfin : ∀ s > 0, ∀ v, (G.comp (G.edges s) v).Finite) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, (e, x) ∈ (G.deform D t).edges 0 →
      (G.Reach (earlier ((G.deform D t).edges 0) G.prior (e, x)) (G.left (e, x)) (G.right (e, x)) ↔
        moveEndpoint D t c ≤ x) := by
  let C := G.comp (earlier (G.edges t₀) G.prior (e, x₀)) (G.left (e, x₀))
  let L (v : ι × ℝ) := G.lo v.1 - (v.2 - x₀)
  let U (v : ι × ℝ) := G.hi v.1 - (v.2 - x₀)
  have hC : C.Finite := (hfin t₀ hc.pos _).subset fun _ hv ↦ Reach.mono hv fun _ hq ↦ hq.1
  have hactive (v : ι × ℝ) (hv : v ∈ C) (t x : ℝ) :
      (G.deform D t).Active 0 (move (x - x₀) v) ↔ x ∈ movingIcc D t (L v) (U v) := by
    have halg : IsAlgebraic ℚ (v.2 - x₀) := Reach.isAlgebraic_sub hv ha
    have hm : move (x - x₀) v = move x (v.1, v.2 - x₀) := by
      exact Prod.ext rfl (show v.2 + (x - x₀) = v.2 - x₀ + x by linarith)
    rw [hm]
    exact hD.active_deform_move_iff_mem_movingIcc t x (v.1, v.2 - x₀) halg
  have horder : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v ∈ C,
      (L v ≤ c → moveEndpoint D t (L v) ≤ moveEndpoint D t c) ∧
      (c ≤ L v → moveEndpoint D t c ≤ moveEndpoint D t (L v)) ∧
      moveEndpoint D t (G.upper e) ≤ moveEndpoint D t (U v) :=
    hC.eventually_all.2 fun _ hv ↦
      (eventually_imp_distrib_left.2 fun h ↦ eventually_moveEndpoint_le h).and
        ((eventually_imp_distrib_left.2 fun h ↦ eventually_moveEndpoint_le h).and
          (eventually_moveEndpoint_le (G.upper_le_of_mem_earlier_comp hv)))
  have hgap : ∀ᶠ t in 𝓝 (0 : ℝ), moveEndpoint D t c < x₀ - t₀ := by
    have hcont : ContinuousAt (fun t ↦ moveEndpoint D t c) (0 : ℝ) :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact hcont.eventually (gt_mem_nhds (by simpa [moveEndpoint] using hc.lt))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  filter_upwards [hpos, hgap.filter_mono nhdsWithin_le_nhds, horder.filter_mono nhdsWithin_le_nhds,
    (hD.eventually_mem_edges_deform ha e).filter_mono nhdsWithin_le_nhds] with t ht hg ho he x hp
  let S := {v | (G.deform D t).Active 0 v}
  constructor
  · intro hr
    by_contra! hlt
    -- Translate every competing walk back before applying the finite comparisons.
    have hl (v : ι × ℝ) (hv : v ∈ S) : G.lo v.1 - (v.2 - x) ≤ x₀ - t₀ := by
      have hv' : G.lo v.1 + t * D (G.lo v.1) + 0 ≤ v.2 := hv.1
      linarith [mul_nonneg ht.le (hD.lo v.1)]
    have hb := G.bypass_of_discard hc.available hl hp hr
    refine hc.minimal (hb.mono fun v hv hm ↦ ?_)
    have hvx := (hactive v hv t x).1 hm
    exact lt_of_not_ge fun h ↦ hlt.not_ge (((ho v hv).2.1 h).trans hvx.1)
  · intro h
    refine Bypass.reach_move (S := S) (x₀ := x₀) (hc.witness.mono fun v hv hl ↦ ?_)
    exact (hactive v hv t x).2 ⟨((ho v hv).1 hl).trans h, ((he x).1 hp).2.trans (ho v hv).2.2⟩

/-- The moving cutoff test for strictly inward velocities. -/
theorem Cutoff.eventually_discard_deform_iff (hc : G.Cutoff e x₀ t₀ c) (hD : G.Inward D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) (hfin : ∀ s > 0, ∀ v, (G.comp (G.edges s) v).Finite) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, (e, x) ∈ (G.deform D t).edges 0 →
      (G.Reach (earlier ((G.deform D t).edges 0) G.prior (e, x)) (G.left (e, x)) (G.right (e, x)) ↔
        moveEndpoint D t c ≤ x) :=
  hc.eventually_discard_deform_iff_of_weakInward hD.weak ha hfin

/-- With fixed priority, the kept occurrences of a type form its availability interval
minus a second moving interval. The latter is empty when no occurrence is discarded. -/
theorem WeakInward.kept_deform_cutoff (hD : G.WeakInward D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) (hfin : ∀ s > 0, ∀ v, (G.comp (G.edges s) v).Finite)
    (e : κ) :
    ∃ p : ℝ × ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
      (e, x) ∈ G.kept ((G.deform D t).edges 0) G.prior ↔
        x ∈ movingIcc D t (G.lower e) (G.upper e) \ movingIcc D t p.1 p.2 := by
  have havail := (hD.eventually_mem_edges_deform ha e).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  by_cases hex : ∃ s > 0, ∃ x, (e, x) ∈ G.edges s ∧
      G.Reach (earlier (G.edges s) G.prior (e, x)) (G.left (e, x)) (G.right (e, x))
  · obtain ⟨s, hs, x₀, hp₀, hr₀⟩ := hex
    obtain ⟨c, hc⟩ := G.exists_cutoff hfin hs hp₀ hr₀
    refine ⟨(c, G.upper e), ?_⟩
    filter_upwards [havail, hc.eventually_discard_deform_iff_of_weakInward hD ha hfin] with
      t he hd x
    rw [Set.mem_sdiff, ← he x]
    refine and_congr_right fun hp ↦ ?_
    exact not_congr ((hd x hp).trans (and_iff_left ((he x).1 hp).2).symm)
  -- Without a discard at positive erosion, the only possible discard is the upper endpoint.
  have hupper {t x : ℝ} (ht : 0 < t) (hp : (e, x) ∈ (G.deform D t).edges 0)
      (hr : G.Reach (earlier ((G.deform D t).edges 0) G.prior (e, x))
        (G.left (e, x)) (G.right (e, x))) : x = G.upper e := by
    have hsub := hD.edges_deform_subset ht.le
    have hx : x ≤ G.upper e := by simpa using (G.mem_edges_iff.mp (hsub hp)).2
    exact hx.eq_or_lt.resolve_right fun h ↦ hex (G.exists_pos_discard_of_lt_upper (hsub hp) h
      (hr.mono fun _ hq ↦ ⟨hsub hq.1, hq.2⟩))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin
  by_cases hd : ∃ t > 0, ∃ x, (e, x) ∈ (G.deform D t).edges 0 ∧
      G.Reach (earlier ((G.deform D t).edges 0) G.prior (e, x)) (G.left (e, x)) (G.right (e, x))
  · obtain ⟨u, hu, y, hp, hr⟩ := hd
    obtain rfl := hupper hu hp hr
    refine ⟨(G.upper e, G.upper e), ?_⟩
    filter_upwards [havail, hpos, (eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds] with
      t he ht htu x
    -- The discard persists for every smaller parameter, so the upper endpoint is stationary.
    have hsub := hD.edges_deform_antitone htu.le
    have hx := (he _).mp (hsub hp)
    have hm : moveEndpoint D t (G.upper e) = G.upper e := by
      refine le_antisymm ?_ hx.2
      have hp' := (he (moveEndpoint D t (G.upper e))).mpr ⟨hx.1.trans hx.2, le_rfl⟩
      simpa using (G.mem_edges_iff.mp (hD.edges_deform_subset ht.le hp')).2
    rw [Set.mem_sdiff, ← he x]
    refine and_congr_right fun h ↦ not_congr ?_
    change _ ↔ x ∈ Icc (moveEndpoint D t (G.upper e)) (moveEndpoint D t (G.upper e))
    rw [hm, Icc_self, mem_singleton_iff]
    exact ⟨hupper ht h, fun hx ↦ hx.symm ▸ hr.mono fun _ hq ↦ ⟨hsub hq.1, hq.2⟩⟩
  · refine ⟨(1, 0), ?_⟩
    filter_upwards [havail, hpos] with t he ht x
    have hempty : movingIcc D t 1 0 = ∅ := by
      simp [movingIcc, hD.alg 1 isAlgebraic_one]
    simp only [hempty, sdiff_empty, ← he]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hr ↦ hd ⟨t, ht, x, h, hr⟩⟩⟩

/-- The moving interval description of kept occurrences for strictly inward velocities. -/
theorem Inward.kept_deform_cutoff [Finite ι] (hD : G.Inward D)
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) (hfin : ∀ s > 0, ∀ v, (G.comp (G.edges s) v).Finite)
    (e : κ) :
    ∃ p : ℝ × ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
      (e, x) ∈ G.kept ((G.deform D t).edges 0) G.prior ↔
        x ∈ movingIcc D t (G.lower e) (G.upper e) \ movingIcc D t p.1 p.2 :=
  hD.weak.kept_deform_cutoff ha hfin e

end TDCSG.CriticalRadius.IntervalSystem
