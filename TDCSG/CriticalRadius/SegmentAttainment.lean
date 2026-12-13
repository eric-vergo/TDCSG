/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Attainment

/-!
# Segments of infinite orbits at a limiting radius

If radii approaching a limit from above admit segments of infinite orbits with a common
lower bound on length, the limiting radius admits a segment of the same length bound.
-/

@[expose] public section

open Metric Set

namespace TDCSG

/-- Infinitude of the orbit is closed jointly in the radius and seed. -/
theorem isClosed_infinite_orbit_radius_seed (n : ℕ) :
    IsClosed {z : ℝ × ℂ | (orbit n n z.1 z.1 z.2).Infinite} := by
  rw [← isOpen_compl_iff]
  refine Metric.isOpen_iff.2 fun p hp ↦ ?_
  simp only [mem_compl_iff, mem_ofPred_eq, not_infinite] at hp
  obtain ⟨δ, hδ, N, hN⟩ := exists_pos_encard_orbit_le_of_finite hp
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  simp only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hq
  have hr : q.1 ≤ p.1 + δ := by linarith [(abs_lt.1 hq.1).2]
  exact not_infinite.2 (finite_of_encard_le_coe (hN q.2 hq.2 q.1 hr))

private theorem mem_diskUnion_of_infinite_orbit {n : ℕ} {r : ℝ} {p : ℂ}
    (h : (orbit n n r r p).Infinite) : p ∈ diskUnion r r := by
  by_contra hnot
  apply h.not_finite (finite_singleton p |>.subset ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact mem_singleton_iff.2 (apply_eq_of_notMem_diskUnion hg hnot)

/-- A uniform lower bound on the length of segments of infinite orbits persists when the
radius decreases to `R`. -/
theorem exists_infinite_orbit_segment_of_forall_gt {n : ℕ} {R ε : ℝ}
    (h : ∀ r > R, ∃ p q : ℂ, ε ≤ dist p q ∧
      ∀ z ∈ segment ℝ p q, (orbit n n r r z).Infinite) :
    ∃ p q : ℂ, ε ≤ dist p q ∧ ∀ z ∈ segment ℝ p q, (orbit n n R R z).Infinite := by
  let K := closedBall (0 : ℂ) (R + 2)
  let S := {z : ℝ × (ℂ × ℂ) | ε ≤ dist z.2.1 z.2.2 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (orbit n n z.1 z.1 ((1 - t) • z.2.1 + t • z.2.2)).Infinite}
  have hS : IsClosed S := by
    dsimp only [S]
    simp only [ofPred_and, ofPred_forall]
    have hdist : Continuous (fun z : ℝ × (ℂ × ℂ) ↦ dist z.2.1 z.2.2) := by fun_prop
    refine (isClosed_le continuous_const hdist).inter
      (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ ?_)
    let f (z : ℝ × (ℂ × ℂ)) := (z.1, (1 - t) • z.2.1 + t • z.2.2)
    have hf : Continuous f := by
      unfold f
      fun_prop
    exact (isClosed_infinite_orbit_radius_seed n).preimage hf
  let T := (Icc R (R + 1) ×ˢ (K ×ˢ K)) ∩ S
  have hK : IsCompact K := isCompact_closedBall _ _
  have hT : IsCompact T := (isCompact_Icc.prod (hK.prod hK)).inter_right hS
  have hsub : Ioc R (R + 1) ⊆ Prod.fst '' T := by
    intro r hr
    obtain ⟨p, q, hwidth, hsegment⟩ := h r hr.1
    have hbound (z : ℂ) (hz : (orbit n n r r z).Infinite) : z ∈ K := by
      have hnorm := norm_le_of_mem_diskUnion (mem_diskUnion_of_infinite_orbit hz)
      rw [max_self] at hnorm
      change z ∈ closedBall 0 (R + 2)
      rw [mem_closedBall, dist_zero_right]
      linarith [hr.2]
    refine ⟨(r, p, q), ⟨⟨⟨hr.1.le, hr.2⟩, hbound p (hsegment p (left_mem_segment ℝ p q)),
      hbound q (hsegment q (right_mem_segment ℝ p q))⟩, hwidth, fun t ht ↦ hsegment _ ?_⟩, rfl⟩
    rw [segment_eq_image]
    exact ⟨t, ht, rfl⟩
  have hR : R ∈ closure (Ioc R (R + 1)) := by
    rw [closure_Ioc (lt_add_of_pos_right R zero_lt_one).ne]
    exact ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  obtain ⟨⟨r, p, q⟩, hmem, rfl⟩ := closure_minimal hsub (hT.image continuous_fst).isClosed hR
  refine ⟨p, q, hmem.2.1, ?_⟩
  rw [segment_eq_image]
  rintro _ ⟨t, ht, rfl⟩
  exact hmem.2.2 t ht

end TDCSG

end
