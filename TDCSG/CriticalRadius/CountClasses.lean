/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Basic
import TDCSG.CriticalRadius.FrameFrontier
import TDCSG.CriticalRadius.HeightField
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.SegmentLine

/-!
# Countably many orbit closure classes above the critical radius

At a fixed larger radius, the strict orbit closure of each critical seed with infinite
orbit contains a neighborhood of the seed in the plane or on one of countably many
affine lines. A finite cover by small balls then gives countably many classes.
-/

public section

open Complex Metric Set TDCSG.Family

namespace TDCSG.CriticalRadius

private theorem mem_centered_segment_of_im_div_eq_zero {x y V : ℂ} {r : ℝ}
    (hV : ‖V‖ = 1) (him : ((y - x) / V).im = 0) (hd : dist y x ≤ r) :
    y ∈ segment ℝ (x - r • V) (x + r • V) := by
  let t := ((y - x) / V).re
  have ht : t • V = y - x := by
    have he : (t : ℂ) = (y - x) / V := by
      simpa only [him, ofReal_zero, zero_mul, add_zero] using re_add_im ((y - x) / V)
    rw [real_smul, he, div_mul_cancel₀ _ (norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero))]
  have htr : |t| ≤ r := by
    rwa [dist_eq_norm, ← ht, norm_smul, Real.norm_eq_abs, hV, mul_one] at hd
  rw [mem_segment_iff_sameRay,
    show y - (x - r • V) = (t + r) • V by rw [add_smul, ht]; abel,
    show x + r • V - y = (r - t) • V by rw [sub_smul, ht]; abel]
  obtain ⟨hl, hu⟩ := abs_le.mp htr
  exact sameRay_smul_smul_of_mul_nonneg
    (mul_nonneg (neg_le_iff_add_nonneg.mp hl) (sub_nonneg.mpr hu))

private theorem exists_countable_cover_of_critical_seeds {n : ℕ} {S : ℝ}
    (hn : n ≠ 0) (hS : criticalRadius n < S) :
    ∃ C : Set (Set ℂ), C.Countable ∧
      ∀ x : ℂ, (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite →
        ∃ L ∈ C, x ∈ L ∧
          L ∩ closedBall x (S - criticalRadius n) ⊆ closure (strictOrbit n S x) := by
  obtain ⟨H, hH, hheight⟩ := exists_countable_set_of_critical_slice_heights hn
  let P := ({leftCenter, rightCenter} : Set ℂ)
  let line (v : ℂ × ℂ × ℝ) := {z : ℂ | ((v.2.1 - z) / v.1).im = v.2.2}
  have hP : P.Countable := (countable_singleton _).insert _
  have hlines := ((Algebraic.countable ℚ ℂ).prod (hP.prod hH)).image line
  refine ⟨_, hlines.insert univ, fun x hx ↦ ?_⟩
  by_cases hb : HasSmallFrameBasis n (criticalRadius n) x
  · refine ⟨univ, mem_insert _ _, mem_univ _, inter_subset_right.trans ?_⟩
    exact closedBall_subset_closure_strictOrbit_of_forall_gt_hasSmallFrameBasis hn
      (fun _ ht ↦ hb.mono ht.le) (fun _ _ ↦ subset_closure (mem_orbit_self _ _ _ _ _)) hS
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hx hb
  obtain ⟨a, c, hzero, ha, hc, hactive, hstep, -⟩ :=
    exists_infinite_switch_walk_of_infinite_orbit hn hx
  have hfin := finite_switch_heights hδ hdir hc hactive
    (reachableFrame_of_normalized_switch_walk hn hzero hc hactive hstep)
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV ha hc hstep hfin
  have hY := hheight hV ha hc hactive hstep hfin 0
  rw [hzero] at hY
  let v := (V, c 0, ((c 0 - x) / V).im)
  refine ⟨line v, mem_insert_of_mem _ ⟨v, ⟨hVa, hc 0, hY⟩, rfl⟩, rfl, ?_⟩
  rintro y ⟨hy, hd⟩
  change ((c 0 - y) / V).im = ((c 0 - x) / V).im at hy
  apply segment_subset_closure_strictOrbit_of_direction hn hx hV hδ hdir hS
  apply mem_centered_segment_of_im_div_eq_zero hV _ (mem_closedBall.mp hd)
  rwa [eq_comm, ← sub_eq_zero, ← sub_im, ← sub_div, sub_sub_sub_cancel_left] at hy

/-- On the critical infinite-orbit locus, a map has countable range if it identifies
each seed with every point common to its orbit closures at all radii above `S`. -/
theorem countable_image_of_constant_on_larger_orbit_closures {n : ℕ} {S : ℝ}
    (hS : criticalRadius n < S) {α : Type*}
    (f : {x : ℂ // (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite} → α)
    (hf : ∀ x y, (∀ t > S, y.val ∈ closure (orbit n n t t x.val)) → f x = f y) :
    (Set.range f).Countable := by
  rcases (range f).eq_empty_or_nonempty with he | ⟨_, p, rfl⟩
  · rw [he]
    exact countable_empty
  have hn := order_ne_zero_of_nonempty ⟨criticalRadius n, infinite_GG_of_infinite_orbit p.2⟩
  obtain ⟨C, hC, hL⟩ := exists_countable_cover_of_critical_seeds hn hS
  obtain ⟨B, -, hB, hcover⟩ :=
    (isCompact_setOf_infinite_orbit n (criticalRadius n)).finite_cover_balls
      (half_pos (sub_pos.mpr hS))
  -- Record a covering set and a ball for one representative of each value.
  let x := rangeSplitting f
  choose L hLC hxL hsub using fun i ↦ hL (x i) (x i).2
  choose b hb hxb using fun i ↦ mem_iUnion₂.mp (hcover (x i).2)
  have := hC.to_subtype
  have := hB.countable.to_subtype
  let code (i : range f) : C × B := (⟨L i, hLC i⟩, ⟨b i, hb i⟩)
  suffices Function.Injective code from countable_coe_iff.mp this.countable
  intro i j hij
  have hLe : L i = L j := congrArg (fun v : C × B ↦ v.1.val) hij
  have hbe : b i = b j := congrArg (fun v : C × B ↦ v.2.val) hij
  have hd : dist (x j).val (x i).val ≤ S - criticalRadius n := by
    calc
      _ ≤ dist (x j).val (b j) + dist (x i).val (b j) := dist_triangle_right _ _ _
      _ ≤ (S - criticalRadius n) / 2 + (S - criticalRadius n) / 2 :=
        add_le_add (mem_ball.mp (hxb j)).le (hbe ▸ (mem_ball.mp (hxb i)).le)
      _ = _ := add_halves _
  have hmem := hsub i ⟨hLe.symm ▸ hxL j, mem_closedBall.mpr hd⟩
  apply Subtype.ext
  rw [← apply_rangeSplitting f i, ← apply_rangeSplitting f j]
  exact hf _ _ fun t ht ↦ closure_mono
    ((strictOrbit_subset_orbit n S _).trans (orbit_mono n n ht.le ht.le _)) hmem

end TDCSG.CriticalRadius

end
