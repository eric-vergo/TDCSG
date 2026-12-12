/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LineContacts
public import TDCSG.CriticalRadius.Strip

/-!
# Unbounded paths with horizontal translations

A movable horizontal line of phases with an unbounded active path yields an unbounded active
path at a smaller radius.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius.StripGraph

variable {V : Type*}

private theorem dist_sub_phase {X : Type*} [NormedAddCommGroup X] (x a z : X) :
    dist (x - a) z = dist a (x - z) := by
  rw [dist_comm a, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

/-- In an isometric family of phase slices with dense arbitrarily high translations, unbounded
active reach persists at a smaller radius if paths on the original slice can be transferred
locally to strictly active paths on small positive displacements of that slice. -/
theorem exists_lt_reachesUnbounded_of_nearby_transfer
    {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    {E : Type} [NormedAddCommGroup E] (G : StripGraph V E) (P : X → ℝ → E) {r : ℝ}
    (hP : ∀ t, Isometry (fun z ↦ P z t))
    (hT : ∀ (x : X) (ε : ℝ), 0 < ε → ∀ m : ℤ, ∃ (T : G.Translation) (a : X),
      dist a x < ε ∧ m ≤ T.rise ∧ ∀ z t, P z t - T.shift = P (z - a) t)
    (htransfer : ∀ (x : X) (F : Set V), F.Finite → ∀ ε > 0,
      ∃ δ > 0, ∀ z ∈ ball x δ, ∀ t ∈ Ioo 0 δ, ∃ w ∈ ball x ε,
        ∀ b ∈ F, dist (P w 0) (G.center b) ≤ r → dist (P z t) (G.center b) < r)
    (hreach : ∃ x u, G.ReachesUnbounded (P x 0) r u) :
    ∃ s < r, ∃ p u, G.ReachesUnbounded p s u := by
  obtain ⟨a, L, hL, hstable⟩ :=
    G.exists_eventually_sources_eq_of_continuous _ (hP 0).continuous r
  obtain ⟨ε, hε, hstable⟩ := Metric.eventually_nhds_iff.1 hstable
  let S := G.sources (P a 0) r L
  let ρ := ε / 2
  let B := closedBall a ρ
  have hS : S.Nonempty := by
    obtain ⟨x, u, hu⟩ := hreach
    obtain ⟨η, hη, hsub⟩ :=
      Metric.eventually_nhds_iff.1 (G.eventually_sources_subset (P a 0) r hL)
    obtain ⟨T, b, hclose, hrise, hcompat⟩ := hT (x - a) η hη (G.height u + 1)
    obtain ⟨v, hv, hp⟩ := hu (T.rise + L)
    have hstep := G.step_pos
    obtain ⟨w, hw, _⟩ := T.exists_prefix_to_source (by omega) (by omega) hv hp (fun _ h ↦ h)
    rw [hcompat] at hw
    refine ⟨w, hsub ?_ hw⟩
    rwa [(hP 0).dist_eq, dist_sub_phase]
  have hρ : 0 < ρ := half_pos hε
  have hρε : ρ < ε := half_lt_self hε
  have hB : IsCompact B := isCompact_closedBall _ _
  let StrictBridge (t : ℝ) (z : X) (u : V) :=
    ∃ (T : G.Translation) (b : X), (∀ w s, P w s - T.shift = P (w - b) s) ∧ 1 ≤ T.rise ∧
      z - b ∈ ball a ρ ∧ ∃ v ∈ S,
        G.Path (fun c ↦ dist (P z t) (G.center c) < r) u (T.equiv v)
  -- Transfer bounded paths while keeping the translated source in the phase ball.
  have hlocal (x : X) (hx : x ∈ B) :
      ∃ δ > 0, ∀ᶠ z in 𝓝 x, ∀ t ∈ Ioo 0 δ, ∀ u ∈ S, StrictBridge t z u := by
    have hxε : x ∈ ball a ε := closedBall_subset_ball hρε hx
    obtain ⟨T, b, hclose, hk, hcompat⟩ := hT (x - a) ρ hρ G.step
    have hxT : x - b ∈ ball a ρ := by rwa [mem_ball, dist_sub_phase]
    have hopen : IsOpen {z : X | z - b ∈ ball a ρ} :=
      isOpen_ball.preimage (continuous_id.sub continuous_const)
    have hnearT : ∀ᶠ z in 𝓝 x, z - b ∈ ball a ρ := hopen.mem_nhds hxT
    have hnear : ∀ᶠ w in 𝓝 x, w ∈ ball a ε ∧ w - b ∈ ball a ρ ∧ dist w x < 1 :=
      Eventually.and (isOpen_ball.mem_nhds hxε) (hnearT.and (ball_mem_nhds x zero_lt_one))
    obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
    let F := {v | 0 ≤ G.height v ∧ G.height v ≤ T.rise + L + G.step ∧
      dist (P x 0) (G.center v) ≤ r + 1}
    have hF : F.Finite := G.finite_vertices _ _ _ _
    obtain ⟨δ, hδ, hmove⟩ := htransfer x F hF η hη
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [ball_mem_nhds x hδ, hnearT] with z hz hzT t ht u hu
    obtain ⟨w, hw, hstrict⟩ := hmove z hz t ht
    obtain ⟨hwε, hwT, hwclose⟩ := hnear (mem_ball.1 hw)
    have hstep := G.step_pos
    have hL' : L ≤ T.rise + L := by omega
    have hu' : u ∈ G.sources (P w 0) r (T.rise + L) := by
      rw [hstable (mem_ball.1 hwε) _ hL']
      exact hu
    obtain ⟨_, huheight, v, hvheight, hp⟩ :=
      (G.mem_sources_iff_exists_bounded_path (hL.trans hL')).1 hu'
    obtain ⟨v', hv', hpre⟩ := T.exists_prefix_to_source (x := P w 0) (r := r)
      (by omega) (huheight.trans_le hk) hvheight hp fun _ h ↦ h.1.1
    rw [hcompat, hstable (mem_ball.1 (ball_subset_ball hρε.le hwT)) _ le_rfl] at hv'
    refine ⟨T, b, hcompat, by omega, hzT, v', hv', hpre.mono fun c hc ↦ ?_⟩
    have hwx : dist (P x 0) (P w 0) < 1 := by rwa [(hP 0).dist_eq, dist_comm]
    have hdist := dist_triangle (P x 0) (P w 0) (G.center c)
    have hcw : dist (P w 0) (G.center c) ≤ r := hc.1.1
    have hcF : c ∈ F := ⟨hc.1.2, hc.2, by linarith only [hwx, hdist, hcw]⟩
    exact hstrict c hcF hcw
  -- Use a negative cutoff so the condition on small displacements is increasing.
  let SmallDisplacements (s : ℝ) (z : X) := ∀ t ∈ Ioo 0 (-s), ∀ u ∈ S, StrictBridge t z u
  obtain ⟨s, hs, hstrict⟩ := exists_uniform_lt_of_eventually hB
    (P := SmallDisplacements) (r := 0)
    (fun {_ _} hst {_} hz v hv ↦ hz v ⟨hv.1, hv.2.trans_le (neg_le_neg hst)⟩) fun x hx ↦ by
      obtain ⟨δ, hδ, hnear⟩ := hlocal x hx
      exact ⟨-δ, neg_lt_zero.2 hδ, by simpa only [SmallDisplacements, neg_neg] using hnear⟩
  let t := -s / 2
  have ht : t ∈ Ioo 0 (-s) := ⟨half_pos (neg_pos.2 hs), half_lt_self (neg_pos.2 hs)⟩
  let f (z : X) := P z t
  let C := f '' B
  have hf : Continuous f := (hP t).continuous
  have hnear (z : X) (hz : z ∈ B) (u : V) (hu : u ∈ S) :
      ∃ s < r, ∀ᶠ w in 𝓝 z, G.HasBridge C S (f w) s u := by
    obtain ⟨T, b, hcompat, hT, hzT, v, hv, hp⟩ := hstrict z hz t ht u hu
    obtain ⟨s, hs, hpath⟩ := hp.exists_lt_eventually_active
    have hopen : IsOpen {w : X | w - b ∈ ball a ρ} :=
      isOpen_ball.preimage (continuous_id.sub continuous_const)
    refine ⟨s, hs, ?_⟩
    filter_upwards [hf.continuousAt.eventually hpath, hopen.mem_nhds hzT] with w hw hwT
    refine ⟨T, hT, ?_, v, hv, hw⟩
    rw [show f w - T.shift = f (w - b) from hcompat w t]
    exact mem_image_of_mem f (ball_subset_closedBall hwT)
  obtain ⟨s, hs, hbridge⟩ := exists_uniform_lt_of_eventually hB
    (P := fun s z ↦ ∀ u ∈ S, G.HasBridge C S (f z) s u)
    (fun {_ _} hst {_} hz u hu ↦ (hz u hu).mono hst) fun z hz ↦
      exists_lt_eventually_forall_mem (G.finite_sources (P a 0) r L) hS
        (fun {_ _} hst {_ _} hb ↦ hb.mono hst) (hnear z hz)
  obtain ⟨u, hu⟩ := hS
  refine ⟨s, hs, f a, u, G.reachesUnbounded_of_forall_hasBridge
    (B := C) (S := S) (fun _ hv ↦ hv.1) ?_ (mem_image_of_mem f (mem_closedBall_self hρ.le)) hu⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hbridge z hz

variable (G : StripGraph V)

/-- At arbitrarily large heights, translations approximate any horizontal shift. -/
def HasHorizontalTranslations : Prop :=
  ∀ (x : ℝ) (ε : ℝ), 0 < ε → ∀ m : ℤ, ∃ T : G.Translation,
    T.shift.im = 0 ∧ |T.shift.re - x| < ε ∧ m ≤ T.rise

/-- Unbounded active reach along a movable horizontal line persists at a smaller radius. -/
theorem exists_lt_reachesUnbounded_of_movable (hT : G.HasHorizontalTranslations)
    {y r d : ℝ} (hmove : Movable (range G.center) y r d)
    (hr : ∃ x : ℝ, ∃ u, G.ReachesUnbounded (linePoint x y) r u) :
    ∃ s < r, ∃ p u, G.ReachesUnbounded p s u := by
  apply G.exists_lt_reachesUnbounded_of_nearby_transfer (fun z t ↦ linePoint z (y + t * d))
    (fun t ↦ isometry_linePoint _) ?_ ?_ (by simpa using hr)
  · intro x ε hε m
    obtain ⟨T, him, hclose, hrise⟩ := hT x ε hε m
    exact ⟨T, T.shift.re, by rwa [Real.dist_eq], hrise, fun _ _ ↦
      linePoint_sub_of_im_eq_zero _ _ him⟩
  · intro x F hF ε hε
    obtain ⟨δ, hδ, htransfer⟩ :=
      hmove.exists_nearby_transfer x (hF.image G.center) (image_subset_range _ _) hε
    refine ⟨δ, hδ, fun z hz t ht ↦ ?_⟩
    obtain ⟨w, hw, hstrict⟩ := htransfer z (by simpa only [mem_ball, Real.dist_eq] using hz)
      t ht.1 ht.2
    exact ⟨w, by simpa only [mem_ball, Real.dist_eq] using hw,
      fun b hb h ↦ hstrict _ ⟨b, hb, rfl⟩ (by simpa using h)⟩

/-- An orbit model with finite fibres and unbounded active reach on a horizontal line at the
critical radius precludes any common direction of movement for that line. -/
theorem not_exists_movable_criticalRadius (hT : G.HasHorizontalTranslations) (n : ℕ)
    (eval : ℂ → V → ℂ) (hfinite : ∀ x y : ℂ, {v | eval x v = y}.Finite)
    (hedge : ∀ (x : ℂ) (s : ℝ) ⦃u v : V⦄, G.Active x s u → G.Active x s v →
      G.Adj u v → eval x v ∈ orbit n n s s (eval x u))
    {y : ℝ} (hr : ∃ x : ℝ, ∃ u, G.ReachesUnbounded (linePoint x y) (criticalRadius n) u) :
    ¬ ∃ d, Movable (range G.center) y (criticalRadius n) d := by
  rintro ⟨d, hd⟩
  obtain ⟨s, hs, p, u, hu⟩ := G.exists_lt_reachesUnbounded_of_movable hT hd hr
  exact hs.not_ge (criticalRadius_le (hu.infinite_GG n (eval p) (hfinite p) (hedge p s)))

/-- An orbit model with algebraic centres, finite fibres and unbounded active reach on a
horizontal line at the critical radius certifies its algebraicity. -/
theorem isAlgebraic_criticalRadius_of_horizontalTranslations (hT : G.HasHorizontalTranslations)
    (halg : ∀ v, IsAlgebraic ℚ (G.center v)) (n : ℕ) (eval : ℂ → V → ℂ)
    (hfinite : ∀ x y : ℂ, {v | eval x v = y}.Finite)
    (hedge : ∀ (x : ℂ) (s : ℝ) ⦃u v : V⦄, G.Active x s u → G.Active x s v →
      G.Adj u v → eval x v ∈ orbit n n s s (eval x u))
    {y : ℝ} (hr : ∃ x : ℝ, ∃ u, G.ReachesUnbounded (linePoint x y) (criticalRadius n) u) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra h
  apply G.not_exists_movable_criticalRadius hT n eval hfinite hedge hr
  exact exists_movable_of_not_isAlgebraic (S := range G.center)
    (fun _ ⟨v, hv⟩ ↦ hv ▸ halg v) h y

end TDCSG.CriticalRadius.StripGraph
