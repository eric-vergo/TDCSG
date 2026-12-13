/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameReturnTube
public import TDCSG.CriticalRadius.OddHeight
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TDCSG.CriticalRadius.FrameTileConverse
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.SegmentLine
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Odd-degree heights and points in a single orbit closure

Let `K` be the real algebraic numbers and `R` the critical radius. When an infinite critical
seed lacks independent small shifts at some radius at least `R`, one point of that orbit
closure with both coordinates in a common odd-degree extension of `K(R)` forces `R` to be
algebraic. Projection normal to the short shifts eliminates the unknown position along the
frame line through the point.
-/

public section

open Complex IntermediateField Set TDCSG.CriticalRadius

namespace TDCSG.Family

local notation "K" => (algebraicClosure ℚ ℝ)

variable {n : ℕ} {s δ : ℝ} {x y V : ℂ} {F : IntermediateField K⟮criticalRadius n⟯ ℝ}

private theorem odd_natDegree_of_mem {B : Type*} [Field B] [Algebra B ℝ]
    {E : IntermediateField B ℝ} (hodd : Odd (Module.finrank B E)) {z : ℝ} (hz : z ∈ E) :
    Odd (minpoly B z).natDegree := by
  let := Module.finite_of_finrank_pos hodd.pos
  let w : E := ⟨z, hz⟩
  change Odd (minpoly B (algebraMap E ℝ w)).natDegree
  rw [minpoly.algebraMap_eq (algebraMap E ℝ).injective w]
  exact hodd.of_dvd_nat (minpoly.degree_dvd (Algebra.IsIntegral.isIntegral w))

private theorem mem_of_isAlgebraic {z : ℝ} (hz : IsAlgebraic ℚ z) : z ∈ F := by
  exact F.algebraMap_mem ⟨z, K⟮criticalRadius n⟯.algebraMap_mem
    ⟨z, mem_algebraicClosure_iff.mpr hz⟩⟩

private theorem im_div_mem_of_isAlgebraic (hre : x.re ∈ F) (him : x.im ∈ F)
    (hV : IsAlgebraic ℚ V) : (x / V).im ∈ F := by
  rw [div_eq_mul_inv, mul_im]
  exact F.add_mem (F.mul_mem hre (mem_of_isAlgebraic (isAlgebraic_im hV.inv)))
    (F.mul_mem him (mem_of_isAlgebraic (isAlgebraic_re hV.inv)))

/-- An odd-degree field containing the seed height normal to the short shifts suffices
for algebraicity at an infinite critical seed. -/
theorem isAlgebraic_criticalRadius_of_odd_frame_height
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n (criticalRadius n) x v → ‖v‖ < δ → (v / V).im = 0)
    (hodd : Odd (Module.finrank K⟮criticalRadius n⟯ F)) (hh : (x / V).im ∈ F) :
    IsAlgebraic ℚ (criticalRadius n) := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  obtain ⟨a, c, hzero, ha, hc, hactive, hstep, -⟩ :=
    exists_infinite_switch_walk_of_infinite_orbit hn hx
  have hfin := finite_switch_heights hδ hdir hc hactive
    (reachableFrame_of_normalized_switch_walk hn hzero hc hactive hstep)
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV ha hc hstep hfin
  apply isAlgebraic_criticalRadius_of_odd_slice_height hn hV ha hc hactive hstep hfin 0
  apply odd_natDegree_of_mem hodd
  rw [hzero, sub_div, sub_im, div_eq_mul_inv]
  exact F.sub_mem (mem_of_isAlgebraic
    (isAlgebraic_im ((isAlgebraic_of_mem_centers (hc 0)).mul hVa.inv))) hh

/-- A point in a single orbit closure with both coordinates in a common odd-degree extension
suffices if the seed has no independent small shifts at that radius. -/
theorem isAlgebraic_criticalRadius_of_odd_mem_closure_orbit
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hs : criticalRadius n ≤ s) (hb : ¬ HasSmallFrameBasis n s x)
    (hy : y ∈ closure (orbit n n s s x)) (hodd : Odd (Module.finrank K⟮criticalRadius n⟯ F))
    (hre : y.re ∈ F) (him : y.im ∈ F) : IsAlgebraic ℚ (criticalRadius n) := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hx⟩
  have hx' := hx.mono (orbit_mono n n hs hs x)
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hx' hb
  have hdir' (v : ℂ) (hv : FrameShift n (criticalRadius n) x v) := hdir v (hv.mono hs)
  have hVa := (isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height hx hV hδ hdir').1
  apply isAlgebraic_criticalRadius_of_odd_frame_height hx hV hδ hdir' hodd
  obtain ⟨P, hP, hcover⟩ := exists_frame_lines_of_direction hx' hV hδ hdir
  obtain ⟨f, hf, t, he⟩ := hcover y hy
  have hframe : ReachableFrame n s x f := hP hf
  have hd := hframe.isAlgebraic_snd hn
  have hα := isAlgebraic_of_pow_eq_one hn (hframe.pow_fst_eq_one hn)
  have hnorm := norm_eq_one_of_pow_eq_one (hframe.pow_fst_eq_one hn) hn
  have hα₀ := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hproj : ((y - f.2) / (f.1 * V)).im = (x / V).im := by
    rw [he, add_sub_cancel_right, div_mul_eq_div_div, mul_div_cancel_left₀ _ hα₀, add_div,
      mul_div_cancel_right₀ _ hV₀, add_im, ofReal_im, add_zero]
  rw [← hproj]
  apply im_div_mem_of_isAlgebraic _ _ (hα.mul hVa)
  · exact F.sub_mem hre (mem_of_isAlgebraic (isAlgebraic_re hd))
  · exact F.sub_mem him (mem_of_isAlgebraic (isAlgebraic_im hd))

/-- When an infinite critical seed has both coordinates in a common odd-degree extension,
failure of independent small shifts forces algebraicity of the radius. -/
theorem isAlgebraic_criticalRadius_of_odd_seed_of_not_hasSmallFrameBasis
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hodd : Odd (Module.finrank K⟮criticalRadius n⟯ F)) (hre : x.re ∈ F) (him : x.im ∈ F)
    (hb : ¬ HasSmallFrameBasis n (criticalRadius n) x) : IsAlgebraic ℚ (criticalRadius n) :=
  isAlgebraic_criticalRadius_of_odd_mem_closure_orbit hx le_rfl hb
    (subset_closure (mem_orbit_self _ _ _ _ _)) hodd hre him

/-- The coordinates of one orbit limit may be rational functions of the critical radius
with real algebraic coefficients. -/
theorem isAlgebraic_criticalRadius_of_rational_mem_closure_orbit
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hs : criticalRadius n ≤ s) (hb : ¬ HasSmallFrameBasis n s x)
    (hy : y ∈ closure (orbit n n s s x))
    (hre : y.re ∈ K⟮criticalRadius n⟯) (him : y.im ∈ K⟮criticalRadius n⟯) :
    IsAlgebraic ℚ (criticalRadius n) := by
  refine isAlgebraic_criticalRadius_of_odd_mem_closure_orbit hx hs hb hy (F := ⊥) ?_ ?_ ?_
  · rw [IntermediateField.finrank_bot]
    exact odd_one
  · exact IntermediateField.mem_bot.mpr ⟨⟨_, hre⟩, rfl⟩
  · exact IntermediateField.mem_bot.mpr ⟨⟨_, him⟩, rfl⟩

/-- A point affine in the critical radius in one such closure suffices for algebraicity. -/
theorem isAlgebraic_criticalRadius_of_affine_mem_closure_orbit
    (hx : (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite)
    (hs : criticalRadius n ≤ s) (hb : ¬ HasSmallFrameBasis n s x)
    (hy : y ∈ closure (orbit n n s s x)) {a : ℂ}
    (ha : IsAlgebraic ℚ a) (hb' : IsAlgebraic ℚ (y - (criticalRadius n : ℂ) * a)) :
    IsAlgebraic ℚ (criticalRadius n) := by
  let B := K⟮criticalRadius n⟯
  have hmem {z : ℝ} (hz : IsAlgebraic ℚ z) : z ∈ B :=
    B.algebraMap_mem ⟨z, mem_algebraicClosure_iff.mpr hz⟩
  have hr : criticalRadius n ∈ B := mem_adjoin_simple_self _ _
  have hreal := hmem (isAlgebraic_re hb')
  have him := hmem (isAlgebraic_im hb')
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
    add_zero] at hreal him
  apply isAlgebraic_criticalRadius_of_rational_mem_closure_orbit hx hs hb hy
  · simpa only [sub_add_cancel] using B.add_mem hreal (B.mul_mem hr (hmem (isAlgebraic_re ha)))
  · simpa only [sub_add_cancel] using B.add_mem him (B.mul_mem hr (hmem (isAlgebraic_im ha)))

end TDCSG.Family
