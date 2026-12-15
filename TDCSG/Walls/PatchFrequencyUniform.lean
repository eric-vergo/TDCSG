/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PatchFrequencyBasic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Uniform comparison of internal disk crops
-/

public section

open Filter Metric Set MeasureTheory
open TDCSG.Five TDCSG.Five.Label
open scoped Topology

namespace TDCSG.Walls.PatchFrequency

variable {W : Set ℂ} {x y z w : ℂ} {H δ : ℝ}

private theorem physical_near_frontier (hW : IsClosed W) (hx : x ∈ W) (hy : y ∉ W)
    (hxy : dist x y ≤ δ) : x ∈ cthickening δ (frontier W) := by
  let B := closedBall x δ
  have hδ : 0 ≤ δ := dist_nonneg.trans hxy
  have hxB : x ∈ B := mem_closedBall_self hδ
  have hyB : y ∈ B := mem_closedBall.mpr (dist_comm x y ▸ hxy)
  obtain ⟨p, hpB, hpF⟩ : (B ∩ frontier W).Nonempty := by
    by_contra! h
    have hsub : B ⊆ interior W ∪ Wᶜ := by
      intro p hp
      rw [← hW.isOpen_compl.interior_eq, ← compl_frontier_eq_union_interior]
      exact fun hf ↦ (notMem_empty p) (h ▸ ⟨hp, hf⟩)
    rcases IsPreconnected.subset_or_subset isOpen_interior hW.isOpen_compl
      (disjoint_of_subset_left interior_subset disjoint_compl_right) hsub
      (convex_closedBall x δ).isPreconnected with hi | hc
    · exact hy (interior_subset (hi hyB))
    · exact hc hxB hx
  rw [mem_cthickening_iff]
  refine (infEDist_le_edist_of_mem hpF).trans ?_
  rw [edist_comm, edist_dist]
  exact ENNReal.ofReal_le_ofReal (mem_closedBall.mp hpB)

private theorem ncard_sub_le {S T E : Set Label} (hT : T.Finite) (hE : E.Finite)
    (h : S \ T ⊆ E) : (S.ncard : ℝ) - T.ncard ≤ E.ncard := by
  have he := (ncard_le_ncard_sdiff_add_ncard S T hT).trans
    (Nat.add_le_add_right (ncard_le_ncard h hE) _)
  have he' : (S.ncard : ℝ) ≤ E.ncard + T.ncard := by exact_mod_cast he
  linarith

private theorem volumeReal_cthickening_ball_le (hβ : 0 ≤ δ) (hH : 0 ≤ H) :
    volume.real (cthickening δ (closedBall z H)) ≤ (H + δ) ^ 2 * Real.pi := by
  rw [← volumeReal_closedBall z (add_nonneg hH hβ)]
  apply measureReal_mono _ measure_closedBall_lt_top.ne
  rw [(isCompact_closedBall z H).cthickening_eq_biUnion_closedBall hβ]
  intro p hp
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp hp
  have h₁ := mem_closedBall.mp hpq
  have h₂ := mem_closedBall.mp hq
  exact mem_closedBall.mpr (by linarith [dist_triangle p q z])

private theorem small_physical_shift (hW : IsCompact W) (hn : volume (frontier W) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ H : ℝ in atTop, ∀ x y z : ℂ, dist x y ≤ δ →
      |count W x z H - count W y z H| < ε * H ^ 2 := by
  let C := Real.pi ^ 2 / 16
  have hC : 0 < C := by dsimp [C]; positivity
  have hF := hW.of_isClosed_subset isClosed_frontier
    (by simpa [hW.isClosed.closure_eq] using frontier_subset_closure (s := W))
  have ht := tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure ℂ)) hF
  rw [hn] at ht
  have ht' : Tendsto (fun d ↦ volume.real (cthickening d (frontier W))) (𝓝 0) (𝓝 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨η, hη, he⟩ := Metric.eventually_nhds_iff.mp
    (ht'.eventually (gt_mem_nhds (show 0 < ε * C / (4 * Real.pi) by positivity)))
  let δ := η / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hm := he (y := 2 * δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    dsimp [δ]
    linarith)
  let β := 1 / (4 * δ)
  have hβ : 0 < β := by dsimp [β]; positivity
  let E := cthickening δ (frontier W)
  have hE := hF.isBounded.cthickening (δ := δ)
  have hme : volume.real (cthickening δ E) < ε * C / (4 * Real.pi) :=
    (measureReal_mono (by simpa [two_mul, E] using
      cthickening_cthickening_subset hδ.le hδ.le (frontier W))
      (hF.isBounded.cthickening.measure_lt_top.ne)).trans_lt hm
  refine ⟨δ, hδ, (eventually_ge_atTop β).mono fun H hH x y z hxy ↦ ?_⟩
  have hHp := hβ.trans_le hH
  have hupper (u v : ℂ) (huv : dist u v ≤ δ) :
      count W u z H - count W v z H < ε * H ^ 2 := by
    let V := closedBall z H
    have hV := (isCompact_closedBall z H).isBounded
    have hle : count W u z H - count W v z H ≤ (labels E V u).ncard := by
      apply ncard_sub_le (labels_finite hW.isBounded hV) (labels_finite hE hV)
      rintro a ⟨⟨ha, hp, hi⟩, hva⟩
      exact ⟨ha, physical_near_frontier hW.isClosed hp
        (fun h ↦ hva ⟨ha, h, hi⟩) (by rwa [dist_add_right]), hi⟩
    have hp := labels_packing (x := u) hE hV hδ
    have hc : volume.real (cthickening β V) ≤ 4 * Real.pi * H ^ 2 := by
      apply (volumeReal_cthickening_ball_le hβ.le (hβ.le.trans hH)).trans
      calc
        (H + β) ^ 2 * Real.pi ≤ (2 * H) ^ 2 * Real.pi := by
          apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
          exact (sq_le_sq₀ (by positivity) (by positivity)).2 (by linarith)
        _ = 4 * Real.pi * H ^ 2 := by ring
    have hb : (0 : ℝ) < 4 * Real.pi * H ^ 2 := by positivity
    have hp' := hp.trans_lt ((mul_le_mul_of_nonneg_left hc measureReal_nonneg).trans_lt
      (mul_lt_mul_of_pos_right hme hb))
    apply hle.trans_lt
    apply lt_of_mul_lt_mul_right _ hC.le
    convert hp' using 1
    field_simp [Real.pi_ne_zero]
  exact abs_lt.mpr ⟨by linarith [hupper y x (dist_comm x y ▸ hxy)], hupper x y hxy⟩

private theorem shell_area (j k : ℝ) (hk : 0 ≤ k) (hj : k ≤ j) (z : ℂ) :
    volume.real (closedBall z (j + k) \ ball z (j - k)) = 4 * j * k * Real.pi := by
  rw [measureReal_sdiff ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)
    measurableSet_ball measure_closedBall_lt_top.ne,
    volumeReal_closedBall _ (by linarith), volumeReal_ball _ (sub_nonneg.mpr hj)]
  ring

private theorem thickening_shell (d : ℝ) (hd : 0 ≤ d) (z : ℂ) (H D : ℝ) :
    cthickening d (closedBall z H \ ball z (H - D)) ⊆
      closedBall z (H + d) \ ball z (H - D - d) := by
  have hc : IsCompact (closedBall z H \ ball z (H - D)) :=
    (isCompact_closedBall z H).diff isOpen_ball
  rw [hc.cthickening_eq_biUnion_closedBall hd]
  intro p hp
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp hp
  have h₁ := mem_closedBall.mp hpq
  have h₂ := mem_closedBall.mp hq.1
  refine ⟨mem_closedBall.mpr (by linarith [dist_triangle p q z]), fun hi ↦ hq.2 ?_⟩
  have h₃ := mem_ball.mp hi
  have h₄ := dist_triangle q p z
  rw [dist_comm q p] at h₄
  exact mem_ball.mpr (by linarith)

private theorem bounded_internal_shift (hW : Bornology.IsBounded W) (D : ℝ) (hD : 0 ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ x z w : ℂ, dist z w ≤ D →
      |count W x z H - count W x w H| < ε * H ^ 2 := by
  let C := Real.pi ^ 2 / 16
  have hC : 0 < C := by dsimp [C]; positivity
  let M := volume.real (cthickening 1 W) * 4 * (D / 2 + 1 / 4) * Real.pi
  have hM : 0 ≤ M := by dsimp [M]; positivity
  filter_upwards [eventually_ge_atTop (D + 1), eventually_gt_atTop (M / (ε * C))] with
    H hH hH' x z w hzw
  have hHp : 0 < H := by linarith
  have hupper (u v : ℂ) (huv : dist u v ≤ D) :
      count W x u H - count W x v H < ε * H ^ 2 := by
    let V := closedBall u H \ ball u (H - D)
    have hV := (isCompact_closedBall u H).isBounded.subset (sdiff_subset (t := ball u (H - D)))
    have hle : count W x u H - count W x v H ≤ (labels W V x).ncard := by
      apply ncard_sub_le (labels_finite hW (isCompact_closedBall v H).isBounded)
        (labels_finite hW hV)
      rintro a ⟨⟨ha, hp, hi⟩, hva⟩
      exact ⟨ha, hp, hi, fun hb ↦ hva ⟨ha, hp, mem_closedBall.mpr (by
        linarith [dist_triangle (internal a) u v, mem_ball.mp hb])⟩⟩
    have hp := labels_packing (x := x) hW hV zero_lt_one
    norm_num only [mul_one] at hp
    have hme := measureReal_mono (μ := (volume : Measure ℂ))
      (thickening_shell (1 / 4) (by norm_num) u H D)
      (((isCompact_closedBall u (H + 1 / 4)).diff isOpen_ball).measure_lt_top.ne)
    have houter : H + 1 / 4 = (H - D / 2) + (D / 2 + 1 / 4) := by ring
    have hinner : H - D - 1 / 4 = (H - D / 2) - (D / 2 + 1 / 4) := by ring
    rw [houter, hinner, shell_area _ _ (by linarith) (by linarith) u] at hme
    have he : volume.real (cthickening 1 W) * volume.real (cthickening (1 / 4) V) ≤ M * H := by
      apply (mul_le_mul_of_nonneg_left hme measureReal_nonneg).trans
      have hl : 4 * (H - D / 2) * (D / 2 + 1 / 4) * Real.pi ≤
          4 * H * (D / 2 + 1 / 4) * Real.pi := by gcongr; linarith
      have hmeasure : 0 ≤ volume.real (cthickening 1 W) := measureReal_nonneg
      convert mul_le_mul_of_nonneg_left hl hmeasure using 1
      dsimp [M]
      ring
    apply hle.trans_lt
    apply lt_of_mul_lt_mul_right _ hC.le
    refine (hp.trans he).trans_lt ?_
    have hh := (div_lt_iff₀ (mul_pos hε hC)).mp hH'
    nlinarith only [mul_lt_mul_of_pos_right hh hHp]
  exact abs_lt.mpr ⟨by linarith [hupper w z (dist_comm z w ▸ hzw)], hupper z w hzw⟩

private theorem count_translate (a : Label) (ha : weight a = 0) :
    count W (x + 2 * proj a) z H = count W x (z + internal a) H := by
  unfold count
  congr 1
  have hm (b : Label) :
      b ∈ labels W (closedBall z H) (x + 2 * proj a) ↔
        b + a ∈ labels W (closedBall (z + internal a) H) x := by
    change (weight b = 0 ∧ (x + 2 * proj a) + 2 * proj b ∈ W ∧
      dist (internal b) z ≤ H) ↔ _
    simp only [labels, mem_ofPred_eq, map_add, ha, add_zero, mul_add,
      internal_add, mem_closedBall, dist_add_right]
    rw [add_assoc, add_comm (2 * proj a)]
  exact ncard_congr (fun b _ ↦ b + a) (fun b hb ↦ (hm b).mp hb)
    (fun _ _ _ _ h ↦ add_right_cancel h)
    (fun b hb ↦ ⟨b - a, (hm (b - a)).mpr (by simpa using hb), sub_add_cancel ..⟩)

/-- Compact windows with null frontier have the same disk counts up to a
uniform subquadratic error, for arbitrary chart shifts and crop centres. -/
theorem uniform_count_comparison (hW : IsCompact W) (hn : volume (frontier W) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ x y z w : ℂ, |count W x z H - count W y w H| < ε * H ^ 2 := by
  obtain ⟨δ, hδ, hph⟩ := small_physical_shift hW hn (half_pos hε)
  obtain ⟨K, hK, hround⟩ := StarMeter.rounding
  let D := max 1 (K / δ)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left ..)
  have hratio : K / D ≤ δ := by
    rw [div_le_iff₀ hD, mul_comm, ← div_le_iff₀ hδ]
    exact le_max_right ..
  filter_upwards [hph, bounded_internal_shift hW.isBounded D hD.le (half_pos hε)] with
    H hp hi x y z w
  obtain ⟨a, ha, ha₁, ha₂⟩ := hround D (le_max_left ..) (x - y) (w - z)
  have hx : dist x (y + 2 * proj a) ≤ δ := by
    rw [dist_eq_norm, ← sub_sub]
    exact ha₁.trans hratio
  have hz : dist z (w - internal a) ≤ D := by
    rw [dist_comm, dist_eq_norm, sub_right_comm]
    exact ha₂
  rw [← show count W (y + 2 * proj a) (w - internal a) H = count W y w H by
    rw [count_translate a ha, sub_add_cancel]]
  exact (abs_sub_le (count W x z H) (count W (y + 2 * proj a) z H)
    (count W (y + 2 * proj a) (w - internal a) H)).trans_lt
    (by linarith [hp x (y + 2 * proj a) z hx, hi (y + 2 * proj a) z (w - internal a) hz])

/-- A physical window containing a ball has a uniform positive quadratic
lower bound in the internal plane. -/
theorem count_lower (hW : Bornology.IsBounded W) (hn : (interior W).Nonempty) :
    ∃ c > (0 : ℝ), ∀ᶠ H : ℝ in atTop, ∀ x z : ℂ, c * H ^ 2 ≤ count W x z H := by
  obtain ⟨p, hp⟩ := hn
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  obtain ⟨K, hK, hround⟩ := StarMeter.rounding
  let D := max 1 (2 * K / δ)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left ..)
  have hratio : K / D ≤ δ / 2 := by
    rw [div_le_iff₀ hD]
    have h := (div_le_iff₀ hδ).mp (le_max_right 1 (2 * K / δ))
    linarith
  refine ⟨1 / (4 * D ^ 2), by positivity, (eventually_ge_atTop (2 * D)).mono ?_⟩
  intro H hH x z
  let F := labels W (closedBall z H) x
  have hf := labels_finite (x := x) hW (isCompact_closedBall z H).isBounded
  have hcover (v : ℂ) (hv : v ∈ closedBall z (H / 2)) :
      ∃ q ∈ internal '' F, dist v q ≤ D := by
    obtain ⟨a, ha, ha₁, ha₂⟩ := hround D (le_max_left ..) (p - x) v
    have hw : x + 2 * proj a ∈ W := by
      apply interior_subset (hsub (mem_ball.mpr ?_))
      rw [dist_comm, dist_eq_norm, ← sub_sub]
      exact (ha₁.trans hratio).trans_lt (half_lt_self hδ)
    have hv' : dist v (internal a) ≤ D := by rwa [dist_eq_norm]
    have hi : internal a ∈ closedBall z H := by
      apply mem_closedBall.mpr
      have he := dist_triangle (internal a) v z
      rw [dist_comm (internal a) v] at he
      linarith [mem_closedBall.mp hv]
    exact ⟨_, mem_image_of_mem _ ⟨ha, hw, hi⟩, hv'⟩
  have hc := TDCSG.Five.GoldenPair.sq_le_ncard_mul_sq_of_cover (hf.image internal)
    (show 0 ≤ H / 2 by linarith) hD.le hcover
  rw [Set.InjOn.ncard_image (fun _ ha _ hb h ↦ StarModel.eq_of_weight_internal
    ((show _ ∈ F from ha).1.trans (show _ ∈ F from hb).1.symm) h)] at hc
  unfold count
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [hc]

end TDCSG.Walls.PatchFrequency
