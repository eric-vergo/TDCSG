/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SegmentCoverScale
public import TDCSG.Family.WordCubeThreshold
import TDCSG.CriticalRadius.FrameTileConverse
import TDCSG.Family.RepeatWord

/-!
# Thin cubes above a radius with an infinite orbit

Center a cube at the seed of a small frame tile. Repeating only the first
translation attains any prescribed length less than twice the radius increase.
The other two displacements remain arbitrarily small, with one word per face.
-/

@[expose] public section

open Metric Set
open TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {R r L ρ ε : ℝ} {p v w d : ℂ}

private theorem exists_frameTile_nonzero_first (hn : n ≠ 0)
    (hp : (orbit n n R R p).Infinite) (hε : 0 < ε) :
    ∃ v w d : ℂ, FrameTile n R p v w d ∧ v ≠ 0 ∧ ‖v‖ < ε ∧ ‖w‖ < ε := by
  obtain ⟨v, w, d, ht, hv, hw⟩ := exists_frameTile_of_infinite_orbit hn hp hε
  by_cases hv0 : v = 0
  · obtain ⟨a, b, ha, hb, hd⟩ := ht.exists_smul_add_smul
    have hw0 : w ≠ 0 := by
      intro h
      exact ht.nat_smul_ne 1 one_pos 0 0 (by simp [hd, hv0, h])
    refine ⟨w, v, d, ⟨ht.shift_w, ht.shift_v, ht.shift_d, ⟨b, a, hb, ha,
      hd.trans (add_comm _ _)⟩, ?_⟩, hw0, hw, hv⟩
    intro k hk i j
    rw [add_comm]
    exact ht.nat_smul_ne k hk j i
  · exact ⟨v, w, d, ht, hv0, hv, hw⟩

private theorem hasWordCover_closedBall_of_frameShift (hv : FrameShift n R p v)
    (hmargin : ρ + ‖v‖ ≤ r - R) : HasWordCover n r 1 (closedBall p ρ) v := by
  classical
  obtain ⟨A, hA⟩ := exists_wordFace_of_frameShift (v := 0) (w := 0) (r := R + ‖v‖)
    hv (by simp)
  refine ⟨{A}, by simp, fun z hz ↦ ⟨A, Finset.mem_singleton_self _, hA.translate, ?_⟩⟩
  have hdist : ‖z - p‖ ≤ ρ := by rw [← dist_eq_norm]; exact mem_closedBall.1 hz
  have hh := (wordValid_add (v := z - p) hA.base).mono (r' := r)
    (by linarith only [hmargin, hdist])
  simpa only [add_sub_cancel] using hh

private theorem exists_multiple_near_length (hv : v ≠ 0) (hL : 0 < L) :
    ∃ N : ℕ, 0 < N ∧ L ≤ ‖N • v‖ ∧ ‖N • v‖ < L + ‖v‖ := by
  have hnv := norm_pos_iff.2 hv
  have hp := div_pos hL hnv
  refine ⟨⌈L / ‖v‖⌉₊, Nat.ceil_pos.2 hp, ?_⟩
  simp only [nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  refine ⟨(div_le_iff₀ hnv).1 (Nat.le_ceil _), ?_⟩
  have hlt := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hp.le) hnv
  rwa [add_mul, div_mul_cancel₀ _ hnv.ne', one_mul] at hlt

private theorem centered_vertex_mem_closedBall (p v w d : ℂ)
    (a b c : ℝ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) :
    p - (1 / 2 : ℝ) • (v + w + d) + a • v + b • w + c • d ∈
      closedBall p ((‖v‖ + ‖w‖ + ‖d‖) / 2) := by
  have hnorm {t : ℝ} (ht : t ∈ Icc 0 1) (u : ℂ) : ‖(t - 1 / 2) • u‖ ≤ ‖u‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, div_eq_mul_one_div ‖u‖, mul_comm ‖u‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact abs_le.2 ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  rw [mem_closedBall, dist_eq_norm,
    show p - (1 / 2 : ℝ) • (v + w + d) + a • v + b • w + c • d - p =
      (a - 1 / 2) • v + (b - 1 / 2) • w + (c - 1 / 2) • d by
        simp only [smul_add, sub_smul]; abel]
  refine norm_add₃_le.trans ?_
  linarith only [hnorm ha v, hnorm hb w, hnorm hc d]

private theorem exists_centered_splitCube {N : ℕ} (ht : FrameTile n R p v w d) (hN : 0 < N)
    (hmargin : (‖N • v‖ + ‖w‖ + ‖d‖) / 2 + max ‖v‖ (max ‖w‖ ‖d‖) ≤ r - R) :
    ∃ a : ℂ, SplitCube n r 1 a (N • v) w d := by
  let ρ := (‖N • v‖ + ‖w‖ + ‖d‖) / 2
  have hcov {u : ℂ} (hu : FrameShift n R p u) (hb : ‖u‖ ≤ max ‖v‖ (max ‖w‖ ‖d‖)) :
      HasWordCover n r 1 (closedBall p ρ) u :=
    hasWordCover_closedBall_of_frameShift hu ((add_le_add le_rfl hb).trans hmargin)
  have hv := hcov ht.shift_v (le_max_left _ _)
  have hw := hcov ht.shift_w (le_max_of_le_right (le_max_left _ _))
  have hd := hcov ht.shift_d (le_max_of_le_right (le_max_right _ _))
  have hspan : ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ d = a • (N • v) + b • w := by
    obtain ⟨a, b, ha, hb, he⟩ := ht.exists_smul_add_smul
    have hn : (0 : ℝ) < N := Nat.cast_pos.2 hN
    refine ⟨a / N, b, ⟨div_nonneg ha.1 hn.le, (div_le_one hn).2
      (ha.2.trans (Nat.one_le_cast.2 hN))⟩, hb, ?_⟩
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ hn.ne']
  have hne (k : ℕ) (hk : 0 < k) (i j : ℤ) : k • d ≠ i • (N • v) + j • w := by
    rw [← natCast_zsmul v N, smul_smul]
    exact ht.nat_smul_ne k hk _ j
  have hc := splitCube_of_repeated_cover hN hv hw hd
    (centered_vertex_mem_closedBall p (N • v) w d) hspan hne
  exact ⟨_, by simpa only [one_pow, max_self] using hc⟩

/-- At any radius above one supporting an infinite two-disk group, every length
less than twice the radius increase is realized by a split cube with one word
per face and arbitrarily short remaining displacements. -/
theorem exists_thin_splitCube_of_infinite_GG {n : ℕ} {R r L η : ℝ}
    (hG : Infinite (GG n n R R)) (hL : 0 < L) (hgap : L < 2 * (r - R))
    (hη : 0 < η) :
    ∃ a v w d : ℂ, L ≤ ‖v‖ ∧ ‖w‖ + ‖d‖ < η ∧ SplitCube n r 1 a v w d := by
  have hn := order_ne_zero_of_nonempty (n := n) ⟨R, hG⟩
  obtain ⟨p, hp⟩ := infinite_GG_iff_exists_infinite_orbit.1 hG
  let ε := min (η / 4) ((2 * (r - R) - L) / 10)
  have hε : 0 < ε := lt_min (by positivity) (by linarith only [hgap])
  have hεη : ε ≤ η / 4 := min_le_left _ _
  have hεr : ε ≤ (2 * (r - R) - L) / 10 := min_le_right _ _
  obtain ⟨v, w, d, ht, hv0, hv, hw⟩ := exists_frameTile_nonzero_first hn hp hε
  obtain ⟨a, b, ha, hb, he⟩ := ht.exists_smul_add_smul
  have hd : ‖d‖ ≤ ‖v‖ + ‖w‖ := by
    rw [he]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_smul_le_of_unit_interval ha _) (norm_smul_le_of_unit_interval hb _))
  obtain ⟨N, hN, hlong, hshort⟩ := exists_multiple_near_length hv0 hL
  have hmax : max ‖v‖ (max ‖w‖ ‖d‖) ≤ 2 * ε := by
    simp only [max_le_iff]
    exact ⟨by linarith only [hv, hε], by linarith only [hw, hε], by linarith only [hd, hv, hw]⟩
  obtain ⟨x, hc⟩ := exists_centered_splitCube (r := r) ht hN
    (by linarith only [hε, hεr, hd, hv, hw, hshort, hmax])
  exact ⟨x, N • v, w, d, hlong, by linarith only [hd, hv, hw, hεη, hη], hc⟩

end TDCSG.Family

end
