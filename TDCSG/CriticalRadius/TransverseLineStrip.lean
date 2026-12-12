/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LineStrip
public import TDCSG.CriticalRadius.TransverseContacts

/-!
# Unbounded paths with horizontal translations in product phase spaces

When the auxiliary coordinates have no opposing contacts, a movable horizontal line of
physical phases with unbounded active reach gives unbounded active reach at a smaller radius.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.CriticalRadius.StripGraph

private theorem exists_nearby_transfer_prod {V : Type*} {k : ℕ}
    (G : StripGraph V (ℂ × (Fin k → ℝ))) {y r d : ℝ} (hr : 0 < r)
    (hsep : ∀ u v : V, ∀ j, (G.center u).2 j - (G.center v).2 j ≠ 2 * r)
    (hmove : Movable (range fun v ↦ (G.center v).1) y r d)
    (x : ℝ × (Fin k → ℝ)) (F : Set V) (hF : F.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ball x δ, ∀ t ∈ Ioo 0 δ, ∃ w ∈ ball x ε,
      ∀ b ∈ F, dist (linePoint w.1 y, w.2) (G.center b) ≤ r →
        dist (linePoint z.1 (y + t * d), z.2) (G.center b) < r := by
  let aux (b : V) := (G.center b).2
  have hnear : ∀ᶠ a in 𝓝 x.2, ∀ b ∈ F,
      (dist x.2 (aux b) < r → dist a (aux b) < r) ∧
        (r < dist x.2 (aux b) → r < dist a (aux b)) := by
    refine hF.eventually_all.2 fun b _ ↦ ?_
    have hc : ContinuousAt (fun a ↦ dist a (aux b)) x.2 :=
      (continuous_id.dist continuous_const).continuousAt
    rcases lt_trichotomy (dist x.2 (aux b)) r with h | h | h
    · exact (hc.eventually_lt continuousAt_const h).mono fun _ ha ↦
        ⟨fun _ ↦ ha, fun hb ↦ (h.not_gt hb).elim⟩
    · exact Eventually.of_forall fun _ ↦
        ⟨fun hb ↦ (h.not_lt hb).elim, fun hb ↦ (h.not_gt hb).elim⟩
    · exact (continuousAt_const.eventually_lt hc h).mono fun _ ha ↦
        ⟨fun hb ↦ (h.not_gt hb).elim, fun _ ↦ ha⟩
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨a, ha, havoid⟩ := exists_nearby_avoiding_coordinate_contacts aux hr hsep x.2
    (lt_min hε hη)
  have haε : dist a x.2 < ε := (mem_ball.1 ha).trans_le (min_le_left _ _)
  have haη : dist a x.2 < η := (mem_ball.1 ha).trans_le (min_le_right _ _)
  let phys (b : V) := (G.center b).1
  obtain ⟨θ, hθ, hphys⟩ := hmove.exists_nearby_transfer x.1 (hF.image phys)
    (image_subset_range _ _) hε
  refine ⟨min θ η, lt_min hθ hη, fun z hz t ht ↦ ?_⟩
  have hz' := max_lt_iff.1 (by simpa only [mem_ball, Prod.dist_eq] using hz :
    max (dist z.1 x.1) (dist z.2 x.2) < min θ η)
  obtain ⟨w, hw, hstrict⟩ := hphys z.1
    (by simpa only [Real.dist_eq] using hz'.1.trans_le (min_le_left _ _))
    t ht.1 (ht.2.trans_le (min_le_left _ _))
  refine ⟨(w, a), ?_, fun b hb hactive ↦ ?_⟩
  · exact mem_ball.2 (max_lt_iff.2 ⟨by rwa [Real.dist_eq], haε⟩)
  · have hb' := max_le_iff.1 (by simpa only [Prod.dist_eq] using hactive :
      max (dist (linePoint w y) (phys b)) (dist a (aux b)) ≤ r)
    have hstrict_aux : dist x.2 (aux b) < r := by
      refine lt_of_not_ge fun h ↦ hb'.2.not_gt ?_
      rcases h.eq_or_lt with h | h
      · exact havoid b h.symm
      · exact (hnear haη b hb).2 h
    rw [Prod.dist_eq]
    exact max_lt_iff.2 ⟨hstrict _ ⟨b, hb, rfl⟩ hb'.1,
      (hnear (hz'.2.trans_le (min_le_right _ _)) b hb).1 hstrict_aux⟩

/-- Unbounded active reach along a movable horizontal line persists at a smaller radius in
a product phase space with no opposing auxiliary contacts. -/
theorem exists_lt_reachesUnbounded_of_movable_prod {V : Type*} {k : ℕ}
    (G : StripGraph V (ℂ × (Fin k → ℝ))) {y r d : ℝ} (hr : 0 < r)
    (hsep : ∀ u v : V, ∀ j, (G.center u).2 j - (G.center v).2 j ≠ 2 * r)
    (hT : ∀ (x : ℝ × (Fin k → ℝ)) (ε : ℝ), 0 < ε → ∀ m : ℤ, ∃ T : G.Translation,
      T.shift.1.im = 0 ∧ dist (T.shift.1.re, T.shift.2) x < ε ∧ m ≤ T.rise)
    (hmove : Movable (range fun v ↦ (G.center v).1) y r d)
    (hreach : ∃ x : ℝ × (Fin k → ℝ), ∃ u, G.ReachesUnbounded (linePoint x.1 y, x.2) r u) :
    ∃ s < r, ∃ p u, G.ReachesUnbounded p s u := by
  let P (z : ℝ × (Fin k → ℝ)) (t : ℝ) := (linePoint z.1 (y + t * d), z.2)
  have hP (t : ℝ) : Isometry (fun z ↦ P z t) := by
    refine isometry_iff_dist_eq.2 fun a b ↦ ?_
    simp only [P, Prod.dist_eq, (isometry_linePoint _).dist_eq]
  apply G.exists_lt_reachesUnbounded_of_nearby_transfer P hP ?_ ?_
    (by simpa only [P, zero_mul, add_zero] using hreach)
  · intro x ε hε m
    obtain ⟨T, him, hclose, hrise⟩ := hT x ε hε m
    refine ⟨T, (T.shift.1.re, T.shift.2), hclose, hrise, fun z t ↦ ?_⟩
    exact Prod.ext (linePoint_sub_of_im_eq_zero _ _ him) rfl
  · intro x F hF ε hε
    simpa only [P, zero_mul, add_zero] using
      G.exists_nearby_transfer_prod hr hsep hmove x F hF hε

end TDCSG.CriticalRadius.StripGraph
