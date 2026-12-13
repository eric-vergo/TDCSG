/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Strip
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Finite isolating contacts at the threshold of a strip graph

At the least radius permitting unbounded active reach, some unbounded source has finitely
many reachable contacts that determine its phase uniquely. If another phase covered every
contact in a sufficiently high bounded strip, a small movement away from it would deactivate
those contacts and give the strictly active paths needed to continue at a smaller radius.
-/

@[expose] public section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace TDCSG.CriticalRadius.StripGraph

private theorem exists_nearby_outside_contacts {x y : ℂ} (hxy : x ≠ y) {r ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ ball x ε, ∀ c : ℂ, dist x c = r → dist y c ≤ r → r < dist z c := by
  let d := x - y
  let t := ε / (2 * ‖d‖)
  have hd : d ≠ 0 := sub_ne_zero.2 hxy
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have ht : 0 < t := div_pos hε (by positivity)
  have hstep : ‖t • d‖ = ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    dsimp only [t]
    field_simp
  let z := x + t • d
  refine ⟨z, mem_ball.2 ?_, ?_⟩
  · rw [dist_eq_norm, show z - x = t • d by dsimp only [z]; abel, hstep]
    linarith
  intro c hc hcy
  rw [dist_eq_norm] at hc hcy ⊢
  have hinner : 0 ≤ ⟪x - c, d⟫_ℝ := by
    have hsq : ‖(x - c) - d‖ ^ 2 ≤ ‖x - c‖ ^ 2 := by
      rw [show (x - c) - d = y - c by dsimp only [d]; abel]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcy.trans_eq hc.symm) 2
    rw [norm_sub_sq_real] at hsq
    nlinarith [sq_nonneg ‖d‖]
  rw [← hc, show z - c = (x - c) + t • d by dsimp only [z]; abel]
  by_contra! h
  have hsq : ‖(x - c) + t • d‖ ^ 2 ≤ ‖x - c‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_add_sq_real, real_inner_smul_right, hstep] at hsq
  nlinarith only [hsq, mul_nonneg ht.le hinner, sq_pos_of_pos (half_pos hε)]

/-- At the least radius permitting unbounded active reach in a strip graph with translations,
some unbounded source has finitely many reachable contacts that isolate its phase. -/
theorem exists_finite_isolating_contacts {V : Type*} (G : StripGraph V)
    (hT : G.HasTranslations) {r : ℝ} (hr : ∃ x u, G.ReachesUnbounded x r u)
    (hmin : ∀ s < r, ¬ ∃ x u, G.ReachesUnbounded x s u) :
    ∃ (x : ℂ) (u : V), G.ReachesUnbounded x r u ∧ ∃ D : Finset V,
      (∀ v ∈ D, G.Path (G.Active x r) u v ∧ dist x (G.center v) = r) ∧
      ∀ y : ℂ, (∀ v ∈ D, dist y (G.center v) ≤ r) → y = x := by
  classical
  by_contra hbad
  have hstrict (x : ℂ) (u : V) (L : ℤ) (hL : G.step ≤ L)
      (hreach : G.ReachesUnbounded x r u) (hmem : ∀ᶠ y in 𝓝 x, u ∈ G.sources y r L) :
      ∃ v, L ≤ G.height v ∧ G.Path (fun a ↦ dist x (G.center a) < r) u v := by
    let S := {v | 0 ≤ G.height v ∧ G.height v ≤ L + G.step ∧
      G.Path (G.Active x r) u v ∧ dist x (G.center v) = r}
    have hS : S.Finite := (G.finite_vertices 0 (L + G.step) x r).subset
      fun _ hv ↦ ⟨hv.1, hv.2.1, hv.2.2.2.le⟩
    let D := hS.toFinset
    have hD : ∀ v ∈ D, G.Path (G.Active x r) u v ∧ dist x (G.center v) = r :=
      fun _ hv ↦ (hS.mem_toFinset.1 hv).2.2
    have hex : ∃ y : ℂ, y ≠ x ∧ ∀ v ∈ D, dist y (G.center v) ≤ r := by
      by_contra hnone
      apply hbad
      refine ⟨x, u, hreach, D, hD, fun y hy ↦ ?_⟩
      by_contra hne
      exact hnone ⟨y, hne, hy⟩
    obtain ⟨y, hne, hy⟩ := hex
    obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.1
      (hmem.and (G.eventually_active_subset x r 0 (L + G.step)))
    obtain ⟨z, hz, havoid⟩ := exists_nearby_outside_contacts hne.symm hε (r := r)
    obtain ⟨_, _, v, hv, hp⟩ :=
      (G.mem_sources_iff_exists_bounded_path hL).1 (hnear (mem_ball.1 hz)).1
    let P := fun a ↦ (G.Active z r a ∧ 0 ≤ G.height a) ∧ G.height a ≤ L + G.step
    let Q := fun a ↦ dist x (G.center a) < r
    have hact (a : V) (ha : P a) : G.Active x r a :=
      (hnear (mem_ball.1 hz)).2 a ha.1.2 ha.2 ha.1.1
    have hlt (a : V) (hpre : G.Path (G.Active x r) u a) (ha : P a) : Q a := by
      apply (hact a ha).lt_of_ne
      intro heq
      have hDa : a ∈ D := hS.mem_toFinset.2 ⟨ha.1.2, ha.2, hpre, heq⟩
      exact (havoid _ heq (hy a hDa)).not_ge ha.1.1
    have hpath {a b : V} (hpre : G.Path (G.Active x r) u a) (h : G.Path P a b) :
        G.Path Q a b := by
      induction h with
      | nil ha => exact .nil (hlt _ hpre ha)
      | cons ha hab htail ih =>
        exact .cons (hlt _ hpre ha) hab
          (ih (hpre.trans (.cons (hact _ ha) hab (.nil (hact _ htail.source)))))
    exact ⟨v, hv, hpath (.nil (hact _ hp.source)) hp⟩
  obtain ⟨s, hs, x, u, hreach⟩ := G.exists_lt_reachesUnbounded_of_strict_paths hT hstrict hr
  exact hmin s hs ⟨x, u, hreach⟩

end TDCSG.CriticalRadius.StripGraph

end
