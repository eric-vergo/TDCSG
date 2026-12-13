/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.WordCover
import TDCSG.CriticalRadius.Attainment
import TDCSG.CriticalRadius.ChordReach
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.Family.ShiftWord

/-!
# Infinite orbits on split chords

Every point of a split chord has infinite orbit. A uniform positive width of split chords
above the critical radius thus yields a segment of infinite orbits at the critical radius.
-/

@[expose] public section

open Metric Set
open scoped Real

namespace TDCSG.Family

open CriticalRadius

/-- A split chord contains a segment of its full width whose points have infinite orbits. -/
theorem HasSplitChord.exists_infinite_orbit_segment {n M : ℕ} {r ε : ℝ}
    (h : HasSplitChord n r M ε) :
    ∃ p q : ℂ, ε ≤ dist p q ∧ ∀ z ∈ segment ℝ p q, (orbit n n r r z).Infinite := by
  classical
  obtain ⟨p, u, _, hu, ⟨a, ha, hirr, rfl⟩, hwidth, ⟨U, _, hU⟩, ⟨V, _, hV⟩⟩ := h
  let L : ℝ := 1 + a
  let f (t : ℝ) := p + t • u
  have hL : 1 < L := lt_add_of_pos_right 1 ha
  have hLirr : Irrational L := by simpa [L] using hirr.ratCast_add 1
  let W := (U ∪ V.image (fun w : List Letter ↦ w.reverse.map inverseLetter)).toList
  have hseg (b : ℝ) (hb : 0 ≤ b) : f '' Icc 0 b = segment ℝ p (f b) := by
    have hmap := image_segment ℝ
      (AffineMap.const ℝ ℝ p + (LinearMap.toSpanSingleton ℝ ℂ u).toAffineMap) 0 b
    rw [segment_eq_Icc hb] at hmap
    change f '' Icc 0 b = segment ℝ (p + (0 : ℝ) • u) (f b) at hmap
    simpa only [zero_smul, add_zero] using hmap
  have happ {w : List Letter} {z : ℂ} (hw : WordValid n r w z z) :
      applyWord n r w z = globalWord n w z := by
    simpa using applyWord_segment hw (s := 0) (by simp)
  have hstepU (t : ℝ) (ht : t ∈ Icc 0 a) :
      ∃ w ∈ W, applyWord n r w (f t) = f (t + 1) := by
    have hm : f t ∈ segment ℝ p (f a) := hseg a ha.le ▸ mem_image_of_mem f ht
    obtain ⟨w, hw, hglob, hval⟩ := hU _ hm
    refine ⟨w, Finset.mem_toList.2 (Finset.mem_union_left _ hw), ?_⟩
    rw [happ hval, hglob]
    simp only [f, add_smul, one_smul, add_assoc]
  have hstepV (t : ℝ) (ht : t ∈ Icc a L) :
      ∃ w ∈ W, applyWord n r w (f t) = f (t - a) := by
    have ht' : t - a ∈ Icc 0 1 := ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
    have hm : f (t - a) ∈ segment ℝ p (f 1) := hseg 1 zero_le_one ▸ mem_image_of_mem f ht'
    obtain ⟨w, hw, hglob, hval⟩ := hV _ (by simpa only [f, one_smul] using hm)
    have he : globalWord n w (f (t - a)) = f t := by
      rw [hglob]
      simp only [f, add_assoc, ← add_smul, sub_add_cancel]
    have hval' := wordValid_reverse_inverse hval
    rw [he] at hval'
    refine ⟨_, Finset.mem_toList.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)), ?_⟩
    rw [happ hval', ← he, globalWord_reverse_inverse]
  have horbit (s : ℝ) (hs : s ∈ Ico 0 L) : (orbit n n r r (f s)).Infinite := by
    have hf (t : ℝ) : f s + (t : ℂ) * u = f (s + t) := by
      rw [← Complex.real_smul]
      simp only [f, add_smul, add_assoc]
    apply infinite_orbit_of_infinite_chordReach (W := W) hu
    refine infinite_chordReach_of_wrapped_translation (a := -s) (b := L - s) (δ := 1)
      ⟨by linarith [hs.1], sub_pos.2 hs.2⟩ one_pos (by linarith) ?_ ?_ ?_
    · intro t ht hta
      obtain ⟨w, hw, he⟩ := hstepU (s + t) ⟨by linarith [ht.1], by dsimp [L] at hta; linarith⟩
      refine Relation.ReflTransGen.single ⟨w, hw, ?_⟩
      rw [hf, hf, he, add_assoc]
    · intro t ht hta
      obtain ⟨w, hw, he⟩ := hstepV (s + t)
        ⟨by dsimp [L] at hta; linarith, by linarith [ht.2]⟩
      refine Relation.ReflTransGen.single ⟨w, hw, ?_⟩
      rw [hf, hf, he]
      congr 1
      dsimp only [L]
      ring
    · intro k m hkm
      have he : (k : ℝ) + (m : ℝ) * L = 0 := by linear_combination hkm
      by_cases hm : m = 0
      · exact_mod_cast (show (k : ℝ) = 0 by simpa [hm] using he)
      · exact ((irrational_intCast_mul_iff.2 ⟨hm, hLirr⟩).ne_int (-k) (by
          rw [Int.cast_neg]
          linarith)).elim
  refine ⟨p, f L, ?_, ?_⟩
  · have hnorm : dist p (f L) = ‖u‖ + ‖a • u‖ := by
      rw [dist_comm, dist_eq_norm]
      simp only [f, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans hL), abs_of_pos ha, L, add_mul, one_mul]
    exact hnorm ▸ hwidth
  rw [← hseg L (zero_lt_one.trans hL).le]
  rintro _ ⟨s, hs, rfl⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hsL
  · obtain ⟨w, _, hw⟩ := hstepV L ⟨by dsimp [L]; linarith, le_rfl⟩
    have hmem := applyWord_mem_orbit w (mem_orbit_self n n r r (f L))
    rw [hw, show L - a = 1 by simp [L]] at hmem
    rw [← orbit_eq_of_mem hmem]
    exact horbit 1 ⟨zero_le_one, hL⟩
  · exact horbit s ⟨hs.1, hsL⟩

private theorem isClosed_infinite_orbit_radius_seed (n : ℕ) :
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

/-- Split chords of uniformly positive width above the critical radius yield a segment
of infinite orbits of that width at the critical radius. -/
theorem exists_infinite_orbit_segment_criticalRadius_of_forall_gt {n : ℕ} {ε : ℝ}
    (h : ∀ r > criticalRadius n, ∃ M, HasSplitChord n r M ε) :
    ∃ p q : ℂ, ε ≤ dist p q ∧ ∀ z ∈ segment ℝ p q,
      (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite := by
  let R := criticalRadius n
  let K := closedBall (0 : ℂ) (R + 2)
  let S := {z : ℝ × (ℂ × ℂ) | ε ≤ dist z.2.1 z.2.2 ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (orbit n n z.1 z.1 ((1 - t) • z.2.1 + t • z.2.2)).Infinite}
  have hS : IsClosed S := by
    simp only [S, ofPred_and, ofPred_forall]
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
    obtain ⟨M, hchord⟩ := h r hr.1
    obtain ⟨p, q, hwidth, hsegment⟩ := hchord.exists_infinite_orbit_segment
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

/-- A common positive width of split chords above the critical radius yields a nondegenerate
segment of infinite orbits there. -/
theorem exists_nontrivial_infinite_orbit_segment_criticalRadius {n : ℕ}
    (h : ∃ ε > 0, ∀ r > criticalRadius n, ∃ M, HasSplitChord n r M ε) :
    ∃ p q : ℂ, p ≠ q ∧ ∀ z ∈ segment ℝ p q,
      (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨p, q, hpq, hsegment⟩ := exists_infinite_orbit_segment_criticalRadius_of_forall_gt h
  exact ⟨p, q, dist_pos.1 (hε.trans_le hpq), hsegment⟩

end TDCSG.Family

end
