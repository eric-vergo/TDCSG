/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.WordCover
import TDCSG.CriticalRadius.ChordReach
import TDCSG.CriticalRadius.SegmentAttainment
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

/-- Split chords of uniformly positive width above the critical radius yield a segment
of infinite orbits of that width at the critical radius. -/
theorem exists_infinite_orbit_segment_criticalRadius_of_forall_gt {n : ℕ} {ε : ℝ}
    (h : ∀ r > criticalRadius n, ∃ M, HasSplitChord n r M ε) :
    ∃ p q : ℂ, ε ≤ dist p q ∧ ∀ z ∈ segment ℝ p q,
      (orbit n n (criticalRadius n) (criticalRadius n) z).Infinite :=
  exists_infinite_orbit_segment_of_forall_gt fun r hr ↦ by
    obtain ⟨M, hc⟩ := h r hr
    exact hc.exists_infinite_orbit_segment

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
