/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PentagridTiling

/-!
# Separation from tiles outside a vertex star

The open disk of radius one half about a tiling vertex meets only tiles
incident to that vertex.
-/

@[expose] public section

open Complex Metric
open scoped ComplexConjugate

namespace TDCSG.Five.Label


private theorem dir_angle_bounds {i j : Fin 5} (hij : i ≠ j) :
    |(dir i * conj (dir j)).re| ≤ 5 / 6 ∧ |(dir i * conj (dir j)).re| ≠ 1 / 2 := by
  rw [dir_mul_conj_dir]
  have hn := sub_ne_zero.mpr hij
  generalize i - j = k at hn ⊢
  have hφ : Real.goldenRatio < 5 / 3 := by
    by_contra! h
    nlinarith [Real.goldenRatio_sq,
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.goldenRatio + 2 / 3 by linarith)]
  fin_cases k
  · exact (hn rfl).elim
  all_goals
    change |(zeta ^ _).re| ≤ 5 / 6 ∧ |(zeta ^ _).re| ≠ 1 / 2
    norm_num [re_zeta, re_zeta_sq, re_zeta_pow_three, re_zeta_pow_four]
    first
    | rw [abs_of_nonneg (by linarith [Real.one_lt_goldenRatio])]
      exact ⟨by linarith, by linarith⟩
    | rw [abs_of_nonpos (by linarith [Real.one_lt_goldenRatio])]
      exact ⟨by linarith, by linarith [Real.one_lt_goldenRatio]⟩

private theorem opposite_edge_bound {p v w q : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ha : |(v * conj w).re| ≤ 5 / 6) (hq : q ∈ segment ℝ (p + v) (p + v + w)) :
    (1 : ℝ) / 2 ≤ ‖q - p‖ := by
  have hn : ‖v * conj w‖ = 1 := by simp [hv, hw]
  have hsq := normSq_eq_norm_sq (v * conj w)
  rw [hn, normSq_apply] at hsq
  have hre := abs_le.mp ha
  have him : (1 : ℝ) / 2 ≤ |(v * conj w).im| := by
    by_contra! h
    obtain ⟨hl, hr⟩ := abs_lt.mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr hre.2) (sub_nonneg.mpr (neg_le.mp hre.1)),
      mul_pos (sub_pos.mpr hr) (sub_pos.mpr (neg_lt.mp hl))]
  rw [segment_eq_image] at hq
  obtain ⟨t, -, rfl⟩ := hq
  have he : (1 - t) • (p + v) + t • (p + v + w) - p = v + t • w := by
    simp only [Complex.real_smul, ofReal_sub, ofReal_one]
    ring
  rw [he]
  have hproj : ((v + t • w) * conj w).im = (v * conj w).im := by
    rw [add_mul, add_im, Complex.real_smul, mul_assoc, mul_conj', hw]
    simp
  calc
    _ ≤ |((v + t • w) * conj w).im| := hproj ▸ him
    _ ≤ ‖(v + t • w) * conj w‖ := abs_im_le_norm _
    _ = ‖v + t • w‖ := by simp [hw]

private theorem remaining_corners {p v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (ha : |(v * conj w).re| ≤ 5 / 6) (hd : |(v * conj w).re| ≠ 1 / 2)
    {x y q : ℂ} (hx : x ∈ ({p, p + v, p + w, p + v + w} : Set ℂ)) (hxp : x ≠ p)
    (hy : y ∈ ({p, p + v, p + w, p + v + w} : Set ℂ)) (hyp : y ≠ p)
    (hxy : x = y ∨ ‖y - x‖ = 1) (hq : q ∈ segment ℝ x y) :
    (1 : ℝ) / 2 ≤ ‖q - p‖ := by
  have hswap : |(w * conj v).re| = |(v * conj w).re| := by
    congr 1
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_comm]
  have h₁ := opposite_edge_bound (p := p) hv hw ha (q := q)
  have h₂ : q ∈ segment ℝ (p + w) (p + v + w) → (1 : ℝ) / 2 ≤ ‖q - p‖ := by
    rw [add_right_comm p v w]
    exact opposite_edge_bound hw hv (hswap.trans_le ha)
  have hdiag : ¬ (p + v = p + w ∨ ‖(p + w) - (p + v)‖ = 1) := by
    rw [not_or, add_right_inj, add_sub_add_left_eq_sub, norm_sub_rev w v]
    have hs := normSq_sub v w
    rw [normSq_eq_norm_sq (v - w), normSq_eq_norm_sq v, normSq_eq_norm_sq w, hv, hw] at hs
    constructor
    · intro h
      rw [h, sub_self, norm_zero] at hs
      have hh := (abs_le.mp ha).2
      rw [h] at hh
      linarith [hs, hh]
    · intro h
      apply hd
      rw [h] at hs
      have h' : (v * conj w).re = 1 / 2 := by linarith
      rw [h', abs_of_nonneg (by norm_num)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl
  · exact (hxp rfl).elim
  all_goals
    rcases hy with rfl | rfl | rfl | rfl
    · exact (hyp rfl).elim
  · rw [segment_same] at hq
    exact h₁ ((Set.mem_singleton_iff.mp hq).symm ▸ left_mem_segment ℝ _ _)
  · exact (hdiag hxy).elim
  · exact h₁ hq
  · exact (hdiag (hxy.imp Eq.symm (by intro he; rwa [norm_sub_rev]))).elim
  · rw [segment_same] at hq
    exact h₂ ((Set.mem_singleton_iff.mp hq).symm ▸ left_mem_segment ℝ _ _)
  · exact h₂ hq
  · exact h₁ (segment_symm ℝ (p + v + w) (p + v) ▸ hq)
  · exact h₂ (segment_symm ℝ (p + v + w) (p + w) ▸ hq)
  · rw [segment_same] at hq
    exact h₁ ((Set.mem_singleton_iff.mp hq).symm ▸ right_mem_segment ℝ _ _)

private theorem rhomb_face_separated {z p x y q : ℂ} {i j : Fin 5} (hij : i ≠ j)
    (hp : p ∈ rhombVertices z i j)
    (hx : x ∈ rhombVertices z i j) (hxp : x ≠ p)
    (hy : y ∈ rhombVertices z i j) (hyp : y ≠ p)
    (hxy : x = y ∨ ‖y - x‖ = 1) (hq : q ∈ segment ℝ x y) :
    (1 : ℝ) / 2 ≤ ‖q - p‖ := by
  obtain ⟨ha, hd⟩ := dir_angle_bounds hij
  have hrebased :
      ∃ v w : ℂ, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ |(v * conj w).re| ≤ 5 / 6 ∧
        |(v * conj w).re| ≠ 1 / 2 ∧
        rhombVertices z i j = {p, p + v, p + w, p + v + w} := by
    simp only [rhombVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨dir i, dir j, norm_dir _, norm_dir _, ha, hd, rfl⟩
    · refine ⟨-dir i, dir j, by simp [norm_dir], norm_dir _,
        by simpa only [neg_mul, neg_re, abs_neg] using ha,
        by simpa only [neg_mul, neg_re, abs_neg] using hd, ?_⟩
      ext t
      simp [rhombVertices]
      tauto
    · refine ⟨dir i, -dir j, norm_dir _, by simp [norm_dir],
        by simpa only [map_neg, mul_neg, neg_re, abs_neg] using ha,
        by simpa only [map_neg, mul_neg, neg_re, abs_neg] using hd, ?_⟩
      rw [add_right_comm z (dir j) (dir i)]
      ext t
      simp [rhombVertices]
      tauto
    · refine ⟨-dir i, -dir j, by simp [norm_dir], by simp [norm_dir],
        by simpa only [map_neg, neg_mul_neg] using ha,
        by simpa only [map_neg, neg_mul_neg] using hd, ?_⟩
      have hi : z + dir i + dir j + -dir i = z + dir j := by abel
      ext t
      simp [rhombVertices, hi]
      tauto
  obtain ⟨v, w, hv, hw, ha, hd, he⟩ := hrebased
  rw [he] at hx hy
  exact remaining_corners hv hw ha hd hx hxp hy hyp hxy hq

private theorem common_face_separated {S : Set ℂ} (h : RhombTiling S)
    {p q : ℂ} (hp : p ∈ S) {T U : Set ℂ} (ht : T ∈ rhombTiles S) (hu : U ∈ rhombTiles S)
    (hpT : p ∈ T) (hpU : p ∉ U) (hq : q ∈ T ∩ U) : (1 : ℝ) / 2 ≤ ‖q - p‖ := by
  have hne : T ≠ U := fun he ↦ hpU (he ▸ hpT)
  obtain ⟨z, i, j, hij, hs, rfl⟩ := ht
  have hcorners := h.corners z i j hij hs
  have hcorner {x : ℂ} (hxS : x ∈ S) (hxT : x ∈ gridRhomb z i j) :
      x ∈ rhombVertices z i j := by
    rw [← hcorners]
    exact ⟨hxS, hxT⟩
  rcases h.faces _ ⟨z, i, j, hij, hs, rfl⟩ U hu hne with he | ⟨x, hx, he⟩ | ⟨x, k, hx, hy, he⟩
  · rw [he] at hq
    exact (Set.notMem_empty q hq).elim
  · have hx' : x ∈ gridRhomb z i j ∩ U := by rw [he]; exact Set.mem_singleton x
    rw [he] at hq
    exact rhomb_face_separated hij (hcorner hp hpT) (hcorner hx hx'.1)
      (fun he' ↦ hpU (he' ▸ hx'.2)) (hcorner hx hx'.1) (fun he' ↦ hpU (he' ▸ hx'.2))
      (.inl rfl) (by rwa [segment_same])
  · have hx' : x ∈ gridRhomb z i j ∩ U := by rw [he]; exact left_mem_segment ℝ _ _
    have hy' : x + dir k ∈ gridRhomb z i j ∩ U := by rw [he]; exact right_mem_segment ℝ _ _
    rw [he] at hq
    exact rhomb_face_separated hij (hcorner hp hpT) (hcorner hx hx'.1)
      (fun he' ↦ hpU (he' ▸ hx'.2)) (hcorner hy hy'.1) (fun he' ↦ hpU (he' ▸ hy'.2))
      (.inr (by simp [norm_dir])) hq

/-- The open ball of radius one half at a vertex meets only incident tiles. -/
theorem RhombTiling.separated_from_tile {S : Set ℂ} (h : RhombTiling S)
    {p : ℂ} (hp : p ∈ S) {T : Set ℂ} (ht : T ∈ rhombTiles S) (hn : p ∉ T)
    {q : ℂ} (hq : q ∈ T) : (1 : ℝ) / 2 ≤ ‖q - p‖ := by
  by_contra! hlt
  let B := ball p ((1 : ℝ) / 2)
  let F := {U ∈ rhombTiles S | (U ∩ closedBall 0 (‖p‖ + 1 / 2)).Nonempty}
  let A := {U ∈ F | p ∈ U}
  let C := {U ∈ F | p ∉ U}
  have hF : F.Finite := h.finite _
  have hclosed {U : Set ℂ} (hU : U ∈ F) : IsClosed U := by
    obtain ⟨z, i, j, -, -, rfl⟩ := hU.1
    exact (show (rhombVertices z i j).Finite by simp [rhombVertices]).isClosed_convexHull ℝ
  have hmeet {x : ℂ} (hx : x ∈ B) {U : Set ℂ} (hU : U ∈ rhombTiles S) (hxU : x ∈ U) :
      U ∈ F := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    refine ⟨hU, x, hxU, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_le_norm_sub_add x p]
  have hcover : B ⊆ ⋃₀ A ∪ ⋃₀ C := by
    intro x hx
    obtain ⟨U, hU, hxU⟩ := h.covers x
    by_cases hpU : p ∈ U
    · exact .inl ⟨U, ⟨hmeet hx hU hxU, hpU⟩, hxU⟩
    · exact .inr ⟨U, ⟨hmeet hx hU hxU, hpU⟩, hxU⟩
  have hpB : p ∈ B := mem_ball_self (by norm_num)
  have hqB : q ∈ B := by rwa [Metric.mem_ball, dist_eq_norm]
  have hA : A.Finite := hF.subset (fun _ hx ↦ hx.1)
  have hC : C.Finite := hF.subset (fun _ hx ↦ hx.1)
  obtain ⟨U, hU, hpU⟩ := h.covers p
  obtain ⟨x, hxB, ⟨V, hV, hxV⟩, ⟨W, hW, hxW⟩⟩ :=
    isPreconnected_closed_iff.mp ((convex_ball p ((1 : ℝ) / 2)).isPreconnected)
      (⋃₀ A) (⋃₀ C)
      (hA.isClosed_sUnion (fun _ hx ↦ hclosed hx.1))
      (hC.isClosed_sUnion (fun _ hx ↦ hclosed hx.1))
      hcover ⟨p, hpB, U, ⟨hmeet hpB hU hpU, hpU⟩, hpU⟩
      ⟨q, hqB, T, ⟨hmeet hqB ht hq, hn⟩, hq⟩
  exact (not_lt_of_ge (common_face_separated h hp hV.1.1 hW.1.1 hV.2 hW.2 ⟨hxV, hxW⟩))
    (by simpa [B, Metric.mem_ball, dist_eq_norm] using hxB)

end TDCSG.Five.Label

end
