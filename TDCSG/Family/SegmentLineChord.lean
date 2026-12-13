/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SegmentCover
public import TDCSG.Family.SplitCubeChord
import Mathlib.Topology.Perfect

/-!
# Split chords from dense translation endpoints

A short forward difference of endpoints translates the whole segment by a finite word
cover at a larger radius. Repeating this cover gives a long side. A second, sufficiently
short forward difference has infinite order modulo the long side, giving a split cube
with a zero side and arbitrarily short displacement.
-/

public section

open Metric Set

namespace TDCSG.Family

variable {n : ℕ} {R r η : ℝ} {x α p q : ℂ}

/-- A dense subset of a nondegenerate segment has arbitrarily short, positively oriented
differences along the segment. -/
theorem exists_short_forward_difference {E : Set ℂ}
    (hpq : p ≠ q) (hd : segment ℝ p q ⊆ closure (E ∩ segment ℝ p q))
    (hK : IsCompact (segment ℝ p q)) (hη : 0 < η) :
    ∃ b ∈ E, ∃ c ∈ E, ‖c - b‖ < η ∧ ∃ t : ℝ, 0 < t ∧ c - b = t • (q - p) := by
  have hperfect : Preperfect (E ∩ segment ℝ p q) := by
    have he := subset_antisymm (closure_minimal inter_subset_right hK.isClosed) hd
    rw [preperfect_iff_perfect_closure, he]
    exact ⟨hK.isClosed, (convex_segment (𝕜 := ℝ) p q).isPreconnected.preperfect_of_nontrivial
      ⟨p, left_mem_segment ℝ p q, q, right_mem_segment ℝ p q, hpq⟩⟩
  obtain ⟨b, hb, -⟩ := Metric.mem_closure_iff.mp (hd (left_mem_segment ℝ p q)) η hη
  obtain ⟨c, ⟨hball, hc'⟩, hne⟩ := preperfect_iff_nhds.mp hperfect b hb _ (ball_mem_nhds b hη)
  have hdist : ‖c - b‖ < η := by rw [← dist_eq_norm]; exact mem_ball.mp hball
  obtain ⟨hb, hb'⟩ := hb
  obtain ⟨hc, hc'⟩ := hc'
  rw [segment_eq_image'] at hb' hc'
  obtain ⟨s, -, rfl⟩ := hb'
  obtain ⟨t, -, rfl⟩ := hc'
  have hts : s ≠ t := by rintro rfl; exact hne rfl
  rcases lt_or_gt_of_ne hts with h | h
  · exact ⟨_, hb, _, hc, hdist, t - s, sub_pos.mpr h,
      by simp only [add_sub_add_left_eq_sub, sub_smul]⟩
  · rw [norm_sub_rev] at hdist
    exact ⟨_, hc, _, hb, hdist, s - t, sub_pos.mpr h,
      by simp only [add_sub_add_left_eq_sub, sub_smul]⟩

private theorem exists_short_forward_cover (hn : n ≠ 0) (hr : R < r) (hpq : p ≠ q)
    (hα : ‖α‖ = 1) (hd : segment ℝ p q ⊆ closure (frameEndpoints n R x α ∩ segment ℝ p q))
    (hη : 0 < η) :
    ∃ (u : ℂ) (t : ℝ) (M : ℕ), 0 < t ∧ t < 1 / 4 ∧ u = t • (q - p) ∧
      ‖u‖ < η ∧ IsIntegral ℤ u ∧ HasWordCover n r M (segment ℝ p q) u := by
  have hK : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have hL : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  obtain ⟨b, hb, c, hc, hlt, t, ht, he⟩ := exists_short_forward_difference hpq hd hK
    (lt_min (lt_min hη (sub_pos.mpr hr)) (show 0 < ‖q - p‖ / 4 by positivity))
  obtain ⟨⟨hη', hr'⟩, ht'⟩ := (lt_min_iff.mp hlt).imp_left lt_min_iff.mp
  obtain ⟨M, hM⟩ := exists_hasWordCover_sub_of_mem_frameEndpoints hα hb hc hr' hK
    (hd.trans (closure_mono inter_subset_left))
  refine ⟨c - b, t, M, ht, ?_, he, hη', isIntegral_sub_of_mem_frameEndpoints hn hb hc, hM⟩
  rw [he, norm_smul, Real.norm_of_nonneg ht.le] at ht'
  exact (mul_lt_mul_iff_left₀ hL).mp (by linarith)

private theorem exists_splitCube_zero_of_dense_segment (hn : n ≠ 0) (hr : R < r) (hpq : p ≠ q)
    (hα : ‖α‖ = 1) (hd : segment ℝ p q ⊆ closure (frameEndpoints n R x α ∩ segment ℝ p q))
    (hη : 0 < η) :
    ∃ (M : ℕ) (v d : ℂ), dist p q / 2 ≤ ‖v‖ ∧ ‖d‖ < η ∧ SplitCube n r M p v 0 d := by
  classical
  obtain ⟨u, t, A, ht, ht', hu, -, hui, hA⟩ :=
    exists_short_forward_cover hn hr hpq hα hd zero_lt_one
  let k := ⌈(1 / 2) / t⌉₊
  let a : ℝ := k * t
  let v := k • u
  have hlo : 1 / 2 ≤ a := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hhi : a < 3 / 4 := by
    have h := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (show 0 ≤ (1 / 2) / t by positivity)) ht
    rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul] at h
    change (k : ℝ) * t < 1 / 2 + t at h
    change (k : ℝ) * t < 3 / 4
    linarith
  have ha : 0 < a := by linarith
  have hv : v = a • (q - p) := by
    rw [show v = k • u from rfl, hu, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hv₀ : v ≠ 0 := hv ▸ smul_ne_zero ha.ne' (sub_ne_zero.mpr hpq.symm)
  obtain ⟨ε, hε, hne⟩ := exists_no_smul_bound (hui.nsmul k) hv₀
  obtain ⟨d, b, B, hb, hb', hd', hdlt, hdi, hB⟩ :=
    exists_short_forward_cover hn hr hpq hα hd (lt_min hη hε)
  have hd₀ : d ≠ 0 := hd' ▸ smul_ne_zero hb.ne' (sub_ne_zero.mpr hpq.symm)
  have hwidth : dist p q / 2 ≤ ‖v‖ := by
    rw [dist_eq_norm_sub', hv, norm_smul, Real.norm_of_nonneg ha.le]
    linarith only [mul_le_mul_of_nonneg_right hlo (norm_nonneg (q - p))]
  -- All intermediate points have coordinate at most the sum of the two side lengths.
  have hV : HasWordCover n r (A ^ k) (cubeFace p 0 d) v := by
    apply hA.nsmul
    rintro _ ⟨_, y, -, hy, rfl⟩ j hj
    have hj' : (j : ℝ) * t ≤ a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) ht.le
    rw [segment_eq_image']
    refine ⟨y * b + j * t, ⟨add_nonneg (mul_nonneg hy.1 hb.le) (by positivity), ?_⟩, ?_⟩
    · linarith only [mul_le_of_le_one_left hb.le hy.2, hb', hj', hhi]
    · rw [smul_zero, add_zero, hd', hu, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul,
        add_assoc, ← add_smul]
  have hD : HasWordCover n r B (cubeFace p v 0) d := by
    obtain ⟨W, hW, hcover⟩ := hB
    refine ⟨W, hW, ?_⟩
    rintro _ ⟨y, _, hy, -, rfl⟩
    apply hcover
    rw [segment_eq_image']
    refine ⟨y * a, ⟨mul_nonneg hy.1 ha.le, ?_⟩, ?_⟩
    · linarith only [mul_le_of_le_one_left ha.le hy.2, hhi]
    · rw [smul_zero, add_zero, hv, smul_smul]
  refine ⟨max (A ^ k) (max 1 B), v, d, hwidth, (lt_min_iff.mp hdlt).1,
    hV.mono_card (le_max_left _ _), ?_, hD.mono_card (le_max_of_le_right (le_max_right _ _)),
    ⟨b / a, 0, ⟨(div_pos hb ha).le, (div_le_one ha).mpr (by linarith)⟩, by simp, ?_⟩, ?_⟩
  · refine ⟨{[]}, by simp, fun z _ ↦ ?_⟩
    exact ⟨[], Finset.mem_singleton_self _, fun z ↦ (add_zero z).symm, trivial⟩
  · rw [smul_zero, add_zero, hd', hv, smul_smul, div_mul_cancel₀ _ ha.ne']
  · intro m hm i j
    simpa only [smul_zero, add_zero] using hne d hdi hd₀ (lt_min_iff.mp hdlt).2 m hm i

/-- Exact density on a segment gives split cubes at every larger radius, with a uniformly
long first side and arbitrarily small total length of the other two displacements. -/
theorem exists_thin_splitCube_of_dense_segment (hn : n ≠ 0) (hr : R < r) (hpq : p ≠ q)
    (hα : ‖α‖ = 1) (hd : segment ℝ p q ⊆ closure (frameEndpoints n R x α ∩ segment ℝ p q))
    (hη : 0 < η) :
    ∃ (M : ℕ) (a v w d : ℂ), dist p q / 4 ≤ ‖v‖ ∧ ‖w‖ + ‖d‖ < η ∧
      SplitCube n r M a v w d := by
  obtain ⟨M, v, d, hv, hd', hc⟩ := exists_splitCube_zero_of_dense_segment hn hr hpq hα hd hη
  exact ⟨M, p, v, 0, d, by linarith [dist_nonneg (x := p) (y := q)], by simpa using hd', hc⟩

/-- Exact density on a segment gives a split chord of uniformly positive width at
every larger radius. -/
theorem exists_hasSplitChord_of_dense_segment (hn : n ≠ 0) (hr : R < r) (hpq : p ≠ q)
    (hα : ‖α‖ = 1) (hd : segment ℝ p q ⊆ closure (frameEndpoints n R x α ∩ segment ℝ p q)) :
    ∃ M, HasSplitChord n r M (dist p q / 4) := by
  obtain ⟨M, v, d, hv, -, hc⟩ := exists_splitCube_zero_of_dense_segment hn hr hpq hα hd zero_lt_one
  obtain ⟨a, u, w, hu, hw, hwidth, hU, hW⟩ := hc.hasSplitChord_of_collinear (by simp)
  exact ⟨M, a, u, w, hu, hw, by rw [norm_zero] at hwidth; linarith, hU, hW⟩

end TDCSG.Family
