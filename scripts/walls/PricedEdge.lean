/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls

/-!
# Downstream checks of the placed-edge cost and depth bounds
-/

open Filter Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Five.EdgeTranscript TDCSG.Five.PricedEdge TDCSG.Scan TDCSG.Tiling.Rhombs
open scoped Topology goldenRatio

namespace PricedEdgeCheck

private theorem bits_zero : bits 5 (5 / 2) [.aInv, .aInv, .b] 0 = [true, true, false] := by
  have hm₀ : (0 : ℂ) ∈ closedBall Letter.aInv.center (5 / 2) := by
    norm_num [mem_closedBall, dist_eq_norm, Letter.center, leftCenter]
  have hm₁ : zeta - 1 ∈ closedBall Letter.aInv.center (5 / 2) := by
    rw [mem_closedBall, dist_eq_norm, Letter.center, leftCenter, sub_neg_eq_add,
      sub_add_cancel, norm_zeta]
    norm_num
  have ht (x : ℂ) (hx : x ∈ closedBall Letter.aInv.center (5 / 2)) :
      Letter.aInv.perm 5 (5 / 2) x = -1 + zeta * (x + 1) := by
    rw [Letter.perm_apply_of_mem hx, Letter.glob, Letter.factor, Letter.center, leftCenter,
      sub_neg_eq_add, Nat.cast_ofNat, exp_two_pi_I_div_five]
  have ht₀ : Letter.aInv.perm 5 (5 / 2) 0 = zeta - 1 := by rw [ht _ hm₀]; ring
  have ht₁ : Letter.aInv.perm 5 (5 / 2) (zeta - 1) = zeta ^ 2 - 1 := by rw [ht _ hm₁]; ring
  have hm₂ : zeta ^ 2 - 1 ∉ closedBall Letter.b.center (5 / 2) := by
    rw [mem_closedBall, dist_eq_norm, Letter.center, rightCenter, sub_sub]
    norm_num only [one_add_one_eq_two]
    have hn := Complex.abs_re_le_norm (zeta ^ 2 - 2)
    rw [Complex.sub_re, re_zeta_sq] at hn
    norm_num at hn
    have hp := neg_le_abs (-φ / 2 - 2)
    linarith [Real.one_lt_goldenRatio]
  simp only [bits, hm₀, ht₀, hm₁, ht₁, hm₂, decide_true, decide_false]

/-- A nonzero nearby seed reproduces a record with a genuinely idle last turn. -/
theorem idle_record : bits 5 (5 / 2) [.aInv, .aInv, .b] ((1 / 10000 : ℝ) : ℂ) =
    [true, true, false] := by
  have hz : (0 : ℂ) ∈ depthImage (5 / 2) 0 := ⟨[], le_rfl, rfl⟩
  have hn : 550 * ((0 : ℝ) + (3 : ℕ) + 1) ^ 2 * dist (0 : ℂ) ((1 / 10000 : ℝ) : ℂ) < 1 := by
    rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [← same_of_depthImage hz hn [.aInv, .aInv, .b] (by decide), bits_zero]

/-- The same genuine side admits competitors with any prescribed bounded
record and transport, while both competitor costs exceed any prescribed cap. -/
theorem placed_side_expensive_competitors (m : ℕ) :
    ∃ (t : rhombTiles (penroseSide m)) (z : ℂ) (i l : Fin 5),
      (0 : ℂ) ∈ (place t : Set ℂ) ∧ i ≠ l ∧ (place t : Set ℂ) = gridRhomb z i l ∧
      PenroseEdge m z (z + dir i) ∧
      ∀ᶠ k : ℕ in atTop,
        let a := chordScale k * z
        let b := chordScale k * (z + dir i)
        let S := (chordScale k * ·) '' penroseSide m
        a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
        ∃ w : List Letter, WordValid 5 (5 / 2) w a a ∧ applyWord 5 (5 / 2) w a = b ∧
          ∀ N B : ℕ, ∀ ε : ℝ, 0 < ε → ∃ j : ℕ,
            let h := chordScale j
            ∃ hc : Collision (5 / 2) (max N w.length) S a b h,
              0 < ‖h‖ ∧ ‖h‖ < ε ∧ (b + h) - (a + h) = b - a ∧
              WordValid 5 (5 / 2) w (a + h) (a + h) ∧ applyWord 5 (5 / 2) w (a + h) = b + h ∧
              B < zeroCost hc.1.1.1 ∧ B < zeroCost hc.2.1.1.1 := by
  obtain ⟨t, z, i, l, ht, hil, heq, he, hscale⟩ := exists_placed_edge m
  refine ⟨t, z, i, l, ht, hil, heq, he, ?_⟩
  filter_upwards [hscale] with k hk
  obtain ⟨ha, hb, w, haS, hbS, hne, hv, hm, hc⟩ := hk
  refine ⟨haS, hbS, hne, w, hv, hm, fun N B ε hε ↦ ?_⟩
  have ha' := mem_ball.mp ha.2
  have hb' := mem_ball.mp hb.2
  rw [dist_zero_right] at ha' hb'
  have hcore := sub_pos.mpr (max_lt ha' hb')
  set L : ℕ := max (zeroCost ha.1) (zeroCost hb.1)
  let D : ℕ := max N w.length
  have hbits := (tendsto_const_nhds.mul tendsto_chordScale.norm :
    Tendsto (fun j ↦ 550 * ((L : ℝ) + D + 1) ^ 2 * ‖chordScale j‖) atTop
      (𝓝 (550 * ((L : ℝ) + D + 1) ^ 2 * ‖(0 : ℂ)‖)))
  have hbound := (tendsto_chordScale.norm.mul_const (longChord * ((L : ℝ) + B))).eventually_lt_const
    (by norm_num : ‖(0 : ℂ)‖ * (longChord * ((L : ℝ) + B)) < 1)
  have hcore' := tendsto_chordScale.norm.eventually_lt_const
    (show ‖(0 : ℂ)‖ < 5 / 2 - criticalRadius 5 -
      max ‖chordScale k * z‖ ‖chordScale k * (z + dir i)‖ by rwa [norm_zero])
  have hbits' := hbits.eventually_lt_const
    (by norm_num : 550 * ((L : ℝ) + D + 1) ^ 2 * ‖(0 : ℂ)‖ < 1)
  have hε' := tendsto_chordScale.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < ε by rwa [norm_zero])
  obtain ⟨j, hj, hjcore, hjbits, hlim, hjε⟩ :=
    ((eventually_ge_atTop (k + 3)).and (hcore'.and (hbits'.and (hbound.and hε')))).exists
  obtain ⟨hcollision, hw, hmove⟩ :=
    hc j N hjcore (golden_clearance_of_index hj) hjbits
  refine ⟨j, hcollision, norm_pos_iff.mpr (chordScale_ne_zero j), hjε, by ring, hw, hmove, ?_, ?_⟩
  · by_contra! h
    have hmin := shifted_zeroCost (mem_depthImage_zeroCost ha.1)
      hcollision.1.1.1 (chordScale_ne_zero j)
    apply hlim.not_ge
    rw [mul_comm]
    refine hmin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ longChord_pos.le)
      (norm_nonneg _))
    exact_mod_cast Nat.add_le_add (le_max_left (zeroCost ha.1) (zeroCost hb.1)) h
  · by_contra! h
    have hmin := shifted_zeroCost (mem_depthImage_zeroCost hb.1)
      hcollision.2.1.1.1 (chordScale_ne_zero j)
    apply hlim.not_ge
    rw [mul_comm]
    refine hmin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ longChord_pos.le)
      (norm_nonneg _))
    exact_mod_cast Nat.add_le_add (le_max_right (zeroCost ha.1) (zeroCost hb.1)) h

end PricedEdgeCheck

#print axioms odd_test_product
#print axioms test_gap
#print axioms same_of_depthImage
#print axioms endpoint_separation
#print axioms exists_depth
#print axioms mem_depthImage_zeroCost
#print axioms zeroCost_le
#print axioms depth_of_not_same
#print axioms norm_chordScale
#print axioms golden_clearance_of_index
#print axioms scaled_penrose_separation
#print axioms collision_at_scale
#print axioms shifted_zeroCost
#print axioms shifted_zeroCost_scale
#print axioms shifted_zeroCost_scale_upper
#print axioms probe_answer_eq_of_same
#print axioms exists_placed_edge
#print axioms PricedEdgeCheck.idle_record
#print axioms PricedEdgeCheck.placed_side_expensive_competitors
