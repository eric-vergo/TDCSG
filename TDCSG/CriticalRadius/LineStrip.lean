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

variable {V : Type*} (G : StripGraph V)

/-- At arbitrarily large heights, translations approximate any horizontal shift. -/
def HasHorizontalTranslations : Prop :=
  ∀ (x : ℝ) (ε : ℝ), 0 < ε → ∀ m : ℤ, ∃ T : G.Translation,
    T.shift.im = 0 ∧ |T.shift.re - x| < ε ∧ m ≤ T.rise

private theorem continuous_linePoint_height (y : ℝ) :
    Continuous (fun x : ℝ ↦ linePoint x y) :=
  Complex.continuous_ofReal.add continuous_const

private theorem linePoint_sub_shift (x y : ℝ) {z : ℂ} (hz : z.im = 0) :
    linePoint x y - z = linePoint (x - z.re) y := by
  apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, hz]

private theorem dist_linePoint_height (x z y : ℝ) :
    dist (linePoint x y) (linePoint z y) = |x - z| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_linePoint_sq]
  simp

private theorem line_sources_nonempty (hT : G.HasHorizontalTranslations) {y r : ℝ}
    (hr : ∃ x : ℝ, ∃ u, G.ReachesUnbounded (linePoint x y) r u) (x : ℝ)
    {L : ℤ} (hL : G.step ≤ L) :
    (G.sources (linePoint x y) r L).Nonempty := by
  obtain ⟨a, u, hu⟩ := hr
  obtain ⟨ε, hε, hsub⟩ :=
    Metric.eventually_nhds_iff.1 (G.eventually_sources_subset (linePoint x y) r hL)
  obtain ⟨T, him, hclose, hrise⟩ := hT (a - x) ε hε (G.height u + 1)
  obtain ⟨v, hv, hp⟩ := hu (T.rise + L)
  have hstep := G.step_pos
  obtain ⟨w, hw, _⟩ := T.exists_prefix_to_source (by omega) (by omega) hv hp (fun _ h ↦ h)
  rw [linePoint_sub_shift _ _ him] at hw
  refine ⟨w, hsub ?_ hw⟩
  rwa [dist_linePoint_height, show a - T.shift.re - x = -(T.shift.re - (a - x)) by ring,
    abs_neg]

/-- Unbounded active reach along a movable horizontal line persists at a smaller radius. -/
theorem exists_lt_reachesUnbounded_of_movable (hT : G.HasHorizontalTranslations)
    {y r d : ℝ} (hmove : Movable (range G.center) y r d)
    (hr : ∃ x : ℝ, ∃ u, G.ReachesUnbounded (linePoint x y) r u) :
    ∃ s < r, ∃ p u, G.ReachesUnbounded p s u := by
  obtain ⟨a, L, hL, hstable⟩ :=
    G.exists_eventually_sources_eq_of_continuous _ (continuous_linePoint_height y) r
  obtain ⟨ε, hε, hstable⟩ := Metric.eventually_nhds_iff.1 hstable
  let S := G.sources (linePoint a y) r L
  let ρ := ε / 2
  let B := closedBall a ρ
  have hS := G.line_sources_nonempty hT hr a hL
  have hρ : 0 < ρ := half_pos hε
  have hρε : ρ < ε := half_lt_self hε
  have hB : IsCompact B := isCompact_closedBall _ _
  let StrictBridge (t z : ℝ) (u : V) := ∃ T : G.Translation, T.shift.im = 0 ∧ 1 ≤ T.rise ∧
    z - T.shift.re ∈ ball a ρ ∧ ∃ v ∈ S,
      G.Path (fun b ↦ dist (linePoint z (y + t * d)) (G.center b) < r) u (T.equiv v)
  -- Move each bounded path to strict activity while keeping its translated source in `B`.
  have hlocal (x : ℝ) (hx : x ∈ B) :
      ∃ δ > 0, ∀ᶠ z in 𝓝 x, ∀ t ∈ Ioo 0 δ, ∀ u ∈ S, StrictBridge t z u := by
    have hxε : x ∈ ball a ε := closedBall_subset_ball hρε hx
    obtain ⟨T, him, hclose, hk⟩ := hT (x - a) ρ hρ G.step
    have hxT : x - T.shift.re ∈ ball a ρ := by
      rwa [mem_ball, Real.dist_eq, show x - T.shift.re - a = -(T.shift.re - (x - a)) by ring,
        abs_neg]
    have hopen : IsOpen {z : ℝ | z - T.shift.re ∈ ball a ρ} :=
      isOpen_ball.preimage (continuous_id.sub continuous_const)
    have hnearT : ∀ᶠ z in 𝓝 x, z - T.shift.re ∈ ball a ρ := hopen.mem_nhds hxT
    have hnear : ∀ᶠ w in 𝓝 x, w ∈ ball a ε ∧ w - T.shift.re ∈ ball a ρ ∧ dist w x < 1 :=
      Eventually.and (isOpen_ball.mem_nhds hxε) (hnearT.and (ball_mem_nhds x zero_lt_one))
    obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
    let F := {v | 0 ≤ G.height v ∧ G.height v ≤ T.rise + L + G.step ∧
      dist (linePoint x y) (G.center v) ≤ r + 1}
    have hF : F.Finite := G.finite_vertices _ _ _ _
    obtain ⟨δ, hδ, htransfer⟩ := hmove.exists_nearby_transfer x (hF.image G.center)
      (image_subset_range _ _) hη
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [ball_mem_nhds x hδ, hnearT] with z hz hzT t ht u hu
    obtain ⟨w, hw, hstrict⟩ := htransfer z (by simpa only [mem_ball, Real.dist_eq] using hz)
      t ht.1 ht.2
    obtain ⟨hwε, hwT, hwclose⟩ := hnear (by simpa only [Real.dist_eq] using hw)
    have hstep := G.step_pos
    have hL' : L ≤ T.rise + L := by omega
    have hu' : u ∈ G.sources (linePoint w y) r (T.rise + L) := by
      rw [hstable (mem_ball.1 hwε) _ hL']
      exact hu
    obtain ⟨_, huheight, v, hvheight, hp⟩ :=
      (G.mem_sources_iff_exists_bounded_path (hL.trans hL')).1 hu'
    obtain ⟨v', hv', hpre⟩ := T.exists_prefix_to_source (x := linePoint w y) (r := r)
      (by omega) (huheight.trans_le hk) hvheight hp fun _ h ↦ h.1.1
    rw [linePoint_sub_shift _ _ him, hstable (mem_ball.1 (ball_subset_ball hρε.le hwT)) _ le_rfl]
      at hv'
    refine ⟨T, him, by omega, hzT, v', hv', hpre.mono fun b hb ↦ ?_⟩
    have hwx : dist (linePoint x y) (linePoint w y) < 1 := by
      rwa [dist_comm, dist_linePoint_height, ← Real.dist_eq]
    have hdist := dist_triangle (linePoint x y) (linePoint w y) (G.center b)
    have hbw : dist (linePoint w y) (G.center b) ≤ r := hb.1.1
    have hbF : b ∈ F := ⟨hb.1.2, hb.2, by linarith only [hwx, hdist, hbw]⟩
    exact hstrict _ ⟨b, hbF, rfl⟩ hbw
  -- Use a negative cutoff so the condition on small displacements is increasing.
  let SmallDisplacements (s z : ℝ) := ∀ t ∈ Ioo 0 (-s), ∀ u ∈ S, StrictBridge t z u
  obtain ⟨s, hs, hstrict⟩ := exists_uniform_lt_of_eventually hB
    (P := SmallDisplacements) (r := 0)
    (fun {_ _} hst {_} hz v hv ↦ hz v ⟨hv.1, hv.2.trans_le (neg_le_neg hst)⟩) fun x hx ↦ by
      obtain ⟨δ, hδ, hnear⟩ := hlocal x hx
      exact ⟨-δ, neg_lt_zero.2 hδ, by simpa only [SmallDisplacements, neg_neg] using hnear⟩
  let t := -s / 2
  have ht : t ∈ Ioo 0 (-s) := ⟨half_pos (neg_pos.2 hs), half_lt_self (neg_pos.2 hs)⟩
  let f (z : ℝ) := linePoint z (y + t * d)
  let C := f '' B
  have hf : Continuous f := continuous_linePoint_height _
  have hnear (z : ℝ) (hz : z ∈ B) (u : V) (hu : u ∈ S) :
      ∃ s < r, ∀ᶠ w in 𝓝 z, G.HasBridge C S (f w) s u := by
    obtain ⟨T, him, hT, hzT, v, hv, hp⟩ := hstrict z hz t ht u hu
    obtain ⟨s, hs, hpath⟩ := hp.exists_lt_eventually_active
    have hopen : IsOpen {w : ℝ | w - T.shift.re ∈ ball a ρ} :=
      isOpen_ball.preimage (continuous_id.sub continuous_const)
    refine ⟨s, hs, ?_⟩
    filter_upwards [hf.continuousAt.eventually hpath, hopen.mem_nhds hzT] with w hw hwT
    refine ⟨T, hT, ?_, v, hv, hw⟩
    rw [show f w - T.shift = f (w - T.shift.re) from linePoint_sub_shift _ _ him]
    exact mem_image_of_mem f (ball_subset_closedBall hwT)
  obtain ⟨s, hs, hbridge⟩ := exists_uniform_lt_of_eventually hB
    (P := fun s z ↦ ∀ u ∈ S, G.HasBridge C S (f z) s u)
    (fun {_ _} hst {_} hz u hu ↦ (hz u hu).mono hst) fun z hz ↦
      exists_lt_eventually_forall_mem (G.finite_sources (linePoint a y) r L) hS
        (fun {_ _} hst {_ _} hb ↦ hb.mono hst) (hnear z hz)
  obtain ⟨u, hu⟩ := hS
  refine ⟨s, hs, f a, u, G.reachesUnbounded_of_forall_hasBridge
    (B := C) (S := S) (fun _ hv ↦ hv.1) ?_ (mem_image_of_mem f (mem_closedBall_self hρ.le)) hu⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hbridge z hz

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
