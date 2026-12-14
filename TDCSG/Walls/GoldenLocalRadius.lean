/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenLocal
import all TDCSG.Walls.DepthRounding
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Reading the five classes and separating sites in a crop

A bounded patch detects the affine class. Increasing the observation radius linearly
with the crop radius distinguishes all its sites, even for a convex window with
arbitrary boundary decisions. The patches can extend outside the crop.
-/

@[expose] public section

open Set Metric
open scoped ComplexConjugate

namespace TDCSG.Five.GoldenLocal

open Label GoldenPair GoldenCorrelation

/-- The internal projection of the translation module has a uniform net on the
whole plane using offsets of radius proportional to the inverse tolerance. -/
theorem internal_net {b : ℝ} (hb : 0 < b) :
    ∃ C > (0 : ℝ), ∀ t : ℝ, 1 ≤ t → ∀ z : ℂ, ∃ m : Label, weight m = 0 ∧
      ‖2 * proj m‖ ≤ C * t ∧ ‖z - 2 * internal m‖ < b / t := by
  obtain ⟨D, hD, h⟩ := depth_rounding
  let A := D / b + 1
  have hA : 1 ≤ A := by unfold A; linarith [div_pos hD hb]
  have hp : 0 < A := by linarith
  refine ⟨2 * A, by positivity, fun t ht z ↦ ?_⟩
  have ht' : 0 < t := by linarith
  obtain ⟨a, ha, he, hi⟩ := h (A * t) (one_le_mul_of_one_le_of_one_le hA ht) (conj z)
  obtain ⟨m, hm, hmp, hmi⟩ := interchange ha
  refine ⟨m, hm, by rw [hmp, mul_assoc]; exact hi, ?_⟩
  rw [hmi, ← Complex.norm_conj, map_sub, map_mul, map_ofNat, starRingEnd_self_apply]
  apply he.trans_lt
  unfold A
  field_simp
  nlinarith

private theorem endpoint_shift (i : Fin 5) (a m : Label) :
    proj (endpointLabel i (a + m)) = proj (endpointLabel i a) + 2 * proj m ∧
    internal (endpointLabel i (a + m)) = internal (endpointLabel i a) + 2 * internal m := by
  simp only [endpointLabel, map_add, internal_add]
  constructor <;> ring

private theorem support_approx {W : Set ℂ} (hc : Convex ℝ W) {b H : ℝ}
    (hb : ball (0 : ℂ) b ⊆ interior W) (hH : W ⊆ closedBall 0 H)
    {t : ℝ} (ht : 1 ≤ t) {w z : ℂ} (hw : w ∈ W)
    (hz : ‖(1 - t⁻¹) • w - z‖ < b / t) :
    z ∈ interior W ∧ ‖w - z‖ ≤ (H + b) / t := by
  have hp : 0 < t := by linarith
  let u := t • (z - (1 - t⁻¹) • w)
  have hu : u ∈ interior W := by
    apply hb
    rw [mem_ball_zero_iff, show u = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hp,
      norm_sub_rev, mul_comm]
    exact (lt_div_iff₀ hp).mp hz
  constructor
  · have he := hc.combo_closure_interior_mem_interior (subset_closure hw) hu
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)) (inv_pos.mpr hp) (sub_add_cancel ..)
    rwa [show u = _ from rfl, inv_smul_smul₀ hp.ne', add_sub_cancel] at he
  · have he : w - z = t⁻¹ • w + ((1 - t⁻¹) • w - z) := by
      rw [sub_smul, one_smul]
      abel
    rw [he, add_div]
    apply (norm_add_le ..).trans
    apply add_le_add _ hz.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hH hw)) (by positivity)

/-- Even inclusion of one relative patch in the other bounds the difference of
internal coordinates. The constant is uniform in the zoom boundary choices. -/
theorem internal_gap {W : Set ℂ} (hW : IsCompact W) (hc : Convex ℝ W)
    (h₀ : (0 : ℂ) ∈ interior W) :
    ∃ C > (0 : ℝ), ∀ X : Set ℂ, endpointWindow (interior W) ⊆ X → X ⊆ endpointWindow W →
      ∀ t : ℝ, 1 ≤ t → ∀ x y : Label, proj x ∈ X →
        patch X (C * t) (proj x) ⊆ patch X (C * t) (proj y) →
          ‖internal y - internal x‖ < 1 / (2 * t) := by
  obtain ⟨H, hH⟩ := (isBounded_iff_subset_closedBall 0).mp hW.isBounded
  have hH' : 0 ≤ H := by simpa using mem_closedBall_zero_iff.mp (hH (interior_subset h₀))
  obtain ⟨b, hb, hB⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h₀)
  obtain ⟨A, hA, hnet⟩ := internal_net hb
  let K := 2 * (H + b) + 1
  have hK : 1 ≤ K := by unfold K; linarith
  have hK' : 0 < K := by linarith
  refine ⟨A * K, by positivity, fun X hmin hmax t ht x y hx hxy ↦ ?_⟩
  have ht' : 0 < t := by linarith
  have hKt := one_le_mul_of_one_le_of_one_le hK ht
  obtain ⟨g, hg, hg'⟩ := exists_dual_vector' ℝ (internal y - internal x)
  obtain ⟨w, hw, hw'⟩ := hW.exists_isMaxOn ⟨0, interior_subset h₀⟩ g.continuous.continuousOn
  obtain ⟨m, hm, hp, hi⟩ := hnet (K * t) hKt ((1 - (K * t)⁻¹) • w - internal x)
  rw [sub_sub] at hi
  obtain ⟨hz, hz'⟩ := support_approx hc hB hH hKt hw hi
  obtain ⟨i, a, ha, he, _⟩ := hmax hx
  have hxe := (internal_eq_zero_iff_proj_eq_zero (endpointLabel i a - x)).mpr
    (by rw [map_sub, he, sub_self])
  rw [internal_sub, sub_eq_zero] at hxe
  have hmem : proj x + 2 * proj m ∈ X := hmin ⟨i, a + m, by simp [ha, hm],
    by rw [(endpoint_shift i a m).1, he], by rw [(endpoint_shift i a m).2, hxe]; exact hz⟩
  have hy : proj y + 2 * proj m ∈ X := (hxy (show 2 * proj m ∈ patch X (A * K * t)
    (proj x) from ⟨by rwa [mul_assoc], hmem⟩)).2
  obtain ⟨j, c, _, hpe, hwi⟩ := hmax hy
  have hye := (internal_eq_zero_iff_proj_eq_zero (endpointLabel j c - (y + (m + m)))).mpr
    (by rw [map_sub, hpe, map_add, map_add, two_mul, sub_self])
  rw [internal_sub, sub_eq_zero, internal_add, internal_add, ← two_mul] at hye
  rw [hye] at hwi
  have hle : g (internal y + 2 * internal m) ≤ g w := hw' hwi
  have hnorm := g.le_opNorm (w - (internal x + 2 * internal m))
  rw [hg, one_mul, Real.norm_eq_abs] at hnorm
  have hgt := ((le_abs_self _).trans hnorm).trans hz'
  rw [map_sub, map_add] at hgt
  rw [map_add] at hle
  rw [map_sub] at hg'
  change g _ - g _ = ‖internal y - internal x‖ at hg'
  have hlt : (H + b) / (K * t) < 1 / (2 * t) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    unfold K
    linarith
  exact lt_of_le_of_lt (by linarith) hlt

/-- On any crop of radius at least one, a linear observation radius separates every
site. The observer sees the full relative patch, including sites outside the crop. -/
theorem linear_radius {W : Set ℂ} (hW : IsCompact W) (hc : Convex ℝ W)
    (h₀ : (0 : ℂ) ∈ interior W) :
    ∃ C > (0 : ℝ), ∀ X : Set ℂ, endpointWindow (interior W) ⊆ X → X ⊆ endpointWindow W →
      ∀ L : ℝ, 1 ≤ L → ∀ c : ℂ, InjOn (patch X (C * L)) (X ∩ closedBall c L) := by
  obtain ⟨C, hC, h⟩ := internal_gap hW hc h₀
  refine ⟨C, hC, fun X hmin hmax L hL c x hx y hy he ↦ ?_⟩
  obtain ⟨i, a, _, rfl, _⟩ := hmax hx.1
  obtain ⟨j, b, _, rfl, _⟩ := hmax hy.1
  by_contra hn
  have hi := h X hmin hmax L hL _ (endpointLabel j b) hx.1 he.subset
  have hp := norm_product (a := endpointLabel j b - endpointLabel i a)
    (by rw [map_sub]; exact sub_ne_zero.mpr (Ne.symm hn))
  rw [map_sub, internal_sub] at hp
  have hb : ‖proj (endpointLabel j b) - proj (endpointLabel i a)‖ ≤ 2 * L := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ c).trans (by rw [two_mul]; exact add_le_add hy.2 hx.2)
  rw [lt_div_iff₀ (by linarith : 0 < 2 * L), mul_comm] at hi
  exact (hp.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))).not_gt hi

/-- All five coarse endpoint classes can be identified by one fixed patch radius,
even if the boundary choices vary between the two images. -/
theorem visible_class {W : Set ℂ} (h₀ : (0 : ℂ) ∈ interior W) :
    ∃ C > (0 : ℝ), ∀ X Y : Set ℂ, endpointWindow (interior W) ⊆ X →
      Y ⊆ endpointWindow W → ∀ i j : Fin 5, ∀ a b : Label, weight a = 0 → weight b = 0 →
        patch X C (proj (endpointLabel i a)) ⊆ patch Y C (proj (endpointLabel j b)) →
          i = j := by
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h₀)
  obtain ⟨C, hC, h⟩ := internal_net hr
  have finite_test : ∀ i j : Fin 5,
      (∀ k, ∃ l, rootResidue l - rootResidue j = rootResidue k - rootResidue i) → i = j := by
    decide
  refine ⟨2 + C, by positivity, fun X Y hX hY i j a b ha hb hsub ↦ finite_test i j fun k ↦ ?_⟩
  obtain ⟨m, hm, hp, hi⟩ := h 1 le_rfl (-internal (endpointLabel k a))
  rw [div_one, neg_sub_left, norm_neg, add_comm] at hi
  let v := dir k - dir i + 2 * proj m
  have hv : ‖v‖ ≤ 2 + C := by
    rw [mul_one] at hp
    refine (norm_add_le ..).trans (add_le_add ((norm_sub_le ..).trans ?_) hp)
    rw [norm_dir, norm_dir]
    norm_num
  have he : proj (endpointLabel i a) + v ∈ X := by
    refine hX ⟨k, a + m, by simp [ha, hm], ?_, ?_⟩
    · simp only [endpointLabel, map_add, map_sub, proj_basis, v]
      ring
    · rw [(endpoint_shift k a m).2]
      exact hB (mem_ball_zero_iff.mpr hi)
  obtain ⟨l, n, hn, heq, _⟩ := hY (hsub (show v ∈ patch X (2 + C)
    (proj (endpointLabel i a)) from ⟨hv, he⟩)).2
  refine ⟨l, ?_⟩
  have hw : weight (basis k - basis i) = 0 := by simp
  rw [show rootResidue k - rootResidue i = residue (basis k - basis i) from
    (residue_sub _ _).symm]
  apply (class_pair_iff hw j l).mpr
  refine ⟨b + m - n, by simp [hb, hm, hn], ?_⟩
  simp only [endpointLabel, map_add, map_sub, proj_basis, v] at heq ⊢
  linear_combination heq

end TDCSG.Five.GoldenLocal
