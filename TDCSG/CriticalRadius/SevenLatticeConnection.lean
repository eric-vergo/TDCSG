/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenLatticeLens

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Logic.Relation

/-!
# Connecting the order-seven lattice crossings

In the disk of radius `√2`, an incoming right endpoint of a level-changing edge
can reach an outgoing left endpoint in the same level. Directions `A` and `B`
connect vertices in a column, and direction `C` connects adjacent columns.
-/

@[expose] public section

open Complex Relation

namespace TDCSG.Seven.LatticeWalk

/-- Edges of the normalized switch graph, with `false` on the left and `true` on the right. -/
inductive Step (R : ℝ) : ℂ × Bool → ℂ × Bool → Prop
  | forward {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
      (hdir : y - x ∈ ({1, directionA, directionB, directionC} : Set ℂ)) :
      Step R (x, false) (y, true)
  | reverse {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
      (hdir : y - x ∈ ({1, directionA, directionB, directionC} : Set ℂ)) :
      Step R (y, true) (x, false)

local notation "c" => directionAReal
local notation "s" => directionADepth
local notation "d" => directionCRealMagnitude
local notation "t" => directionCDepth
local notation "w" => columnWidth
local notation "R₀" => Real.sqrt 2

private theorem radius_lt : R₀ < 1.415 := by
  apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem norm_sq_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  ring

private theorem norm_le_of_re_eq_of_abs_im_le {z z' : ℂ} (hre : z.re = z'.re)
    (him : |z.im| ≤ |z'.im|) : ‖z‖ ≤ ‖z'‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_coords, norm_sq_coords, hre]
  exact add_le_add le_rfl (sq_le_sq.mpr him)

private theorem abs_intermediate_le {a b k : ℝ} (ha : |a| ≤ R₀) (hb : |b| ≤ R₀)
    (hab : a - b = 3 * k) (hk : k = s ∨ k = -s) :
    |a - k| ≤ |b| ∧ |b + k| ≤ |a| := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hs : R₀ < 2 * s := by linarith only [radius_lt, directionADepth_bounds.1]
  rcases hk with rfl | rfl
  · rw [abs_of_nonpos (by linarith : b ≤ 0), abs_of_nonneg (by linarith : 0 ≤ a)]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [abs_of_nonneg (by linarith : 0 ≤ b), abs_of_nonpos (by linarith : a ≤ 0)]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem reach_three_steps {x y v u : ℂ} (hy : ‖y‖ ≤ R₀) (hx : ‖x‖ ≤ R₀)
    (hv : v ∈ ({1, directionA, directionB, directionC} : Set ℂ))
    (hu : u ∈ ({1, directionA, directionB, directionC} : Set ℂ))
    (hre : y.re = x.re + v.re) (hvi : v.im = s ∨ v.im = -s) (hui : u.im = -v.im)
    (hyx : y - x = v + v - u) :
    ReflTransGen (Step R₀) (y, true) (x, false) := by
  let a := y - v
  let b := x + v
  have him : y.im - x.im = 3 * v.im := by
    have h := congrArg Complex.im hyx
    simp only [add_im, sub_im, hui] at h
    linarith only [h]
  obtain ⟨ha, hb⟩ := abs_intermediate_le ((abs_im_le_norm _).trans hy)
    ((abs_im_le_norm _).trans hx) him hvi
  have han : ‖a‖ ≤ R₀ := (norm_le_of_re_eq_of_abs_im_le (z' := x)
    (by rw [show a.re = y.re - v.re from sub_re _ _, hre, add_sub_cancel_right])
    (by simpa only [a, sub_im] using ha)).trans hx
  have hbn : ‖b‖ ≤ R₀ := (norm_le_of_re_eq_of_abs_im_le (z' := y)
    (by simpa only [b, add_re] using hre.symm)
    (by simpa only [b, add_im] using hb)).trans hy
  have hya : y - a = v := by dsimp only [a]; abel
  have hba : b - a = u := by
    dsimp only [a, b]
    linear_combination -hyx
  have hbx : b - x = v := by dsimp only [b]; abel
  exact ((ReflTransGen.single (Step.reverse han hy (hya.symm ▸ hv))).tail
    (Step.forward han hbn (hba.symm ▸ hu))).tail (Step.reverse hx hbn (hbx.symm ▸ hv))

private theorem reach_same_column {x y : ℂ} (hy : ‖y‖ ≤ R₀) (hx : ‖x‖ ≤ R₀)
    (hre : y.re = x.re + c) (hlevel : y - x - directionA ∈ lattice) :
    ReflTransGen (Step R₀) (y, true) (x, false) := by
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp hlevel
  have hnr : (n : ℝ) * w = 0 := by
    rw [← lattice_combination_re m n, ← hmn, sub_re, sub_re, directionA_re, hre]
    ring
  have hw : 0 < w := by linarith only [columnWidth_bounds.1]
  have hn : n = 0 := by
    exact_mod_cast (mul_eq_zero.mp hnr).resolve_right hw.ne'
  subst n
  have him : y.im - x.im = (2 * (m : ℝ) - 1) * s := by
    have h := congrArg Complex.im hmn
    simp only [sub_im, directionA_im, lattice_combination_im, Int.cast_zero, zero_mul,
      sub_zero] at h
    linarith only [h]
  have hyim := abs_le.mp ((abs_im_le_norm _).trans hy)
  have hxim := abs_le.mp ((abs_im_le_norm _).trans hx)
  have hs : 0 < s := by linarith only [directionADepth_bounds.1]
  have hmlo : -1 ≤ m := by
    by_contra! hm
    have hm' : (m : ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
    have hle := mul_le_mul_of_nonneg_right hm' hs.le
    linarith only [him, hyim.1, hxim.2, hle, radius_lt, directionADepth_bounds.1]
  have hmhi : m ≤ 2 := by
    by_contra! hm
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
    have hle := mul_le_mul_of_nonneg_right hm' hs.le
    linarith only [him, hyim.2, hxim.1, hle, radius_lt, directionADepth_bounds.1]
  have hA : directionA ∈ ({1, directionA, directionB, directionC} : Set ℂ) := by simp
  have hB : directionB ∈ ({1, directionA, directionB, directionC} : Set ℂ) := by simp
  have hre' : (y - x).re = c := by rw [sub_re, hre, add_sub_cancel_left]
  interval_cases m <;> norm_num at him
  · refine reach_three_steps hy hx hA hB (hre.trans (by rw [directionA_re]))
      (.inr directionA_im) (by rw [directionB_im, directionA_im, neg_neg]) ?_
    apply Complex.ext
    · simp only [hre', sub_re, add_re, directionA_re, directionB_re]
      ring
    · simp only [sub_im, add_im, directionA_im, directionB_im]
      linarith only [him]
  · have hdir : y - x = directionA := Complex.ext (hre'.trans directionA_re.symm)
      (by rw [sub_im, directionA_im]; linarith only [him])
    exact ReflTransGen.single (Step.reverse hx hy (hdir.symm ▸ hA))
  · have hdir : y - x = directionB := Complex.ext (hre'.trans directionB_re.symm)
      (by rw [sub_im, directionB_im]; linarith only [him])
    exact ReflTransGen.single (Step.reverse hx hy (hdir.symm ▸ hB))
  · refine reach_three_steps hy hx hB hA (hre.trans (by rw [directionB_re]))
      (.inl directionB_im) (by rw [directionA_im, directionB_im]) ?_
    apply Complex.ext
    · simp only [hre', sub_re, add_re, directionA_re, directionB_re]
      ring
    · simp only [sub_im, add_im, directionA_im, directionB_im]
      linarith only [him]

private theorem norm_le_of_small_coords {z : ℂ} (hre : |z.re| ≤ 0.8)
    (him : |z.im| ≤ 1) : ‖z‖ ≤ R₀ := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [norm_sq_coords, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hr : z.re ^ 2 ≤ (0.8 : ℝ) ^ 2 := sq_le_sq.mpr (by
    rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.8)])
  have hi : z.im ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using him)
  linarith only [hr, hi]

private theorem reach_adjacent_column {x y : ℂ} (hy : ‖y‖ ≤ R₀) (hx : ‖x‖ ≤ R₀)
    (hre : y.re = x.re + c + w) (hlevel : y - x - directionA ∈ lattice) :
    ReflTransGen (Step R₀) (y, true) (x, false) := by
  have hs : 0 < 2 * s := by linarith only [directionADepth_bounds.1]
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hs (x + directionA).im (-t / 2 - s)
  simp only [Set.mem_Ico, zsmul_eq_mul] at hm
  let r := x + directionA + m • verticalStep
  let l := r - directionC
  have hrre : r.re = x.re + c := by
    have h := lattice_combination_re m 0
    simp only [zero_zsmul, add_zero, Int.cast_zero, zero_mul] at h
    dsimp only [r]
    rw [add_re, h, add_zero, add_re, directionA_re]
  have hrim : r.im = (x + directionA).im + (m : ℝ) * (2 * s) := by
    have h := lattice_combination_im m 0
    simp only [zero_zsmul, add_zero, Int.cast_zero, zero_mul, sub_zero] at h
    dsimp only [r]
    rw [add_im, h]
  have hlre : l.re = r.re + d := by
    dsimp only [l]
    rw [sub_re, directionC_re, sub_neg_eq_add]
  have hlim : l.im = r.im + t := by
    dsimp only [l]
    rw [sub_im, directionC_im, sub_neg_eq_add]
  have hrlo : c - R₀ ≤ r.re := by
    have h := (abs_le.mp ((abs_re_le_norm _).trans hx)).1
    linarith only [h, hrre]
  have hrhi : r.re ≤ R₀ - w := by
    have h := (re_le_norm y).trans hy
    linarith only [h, hrre, hre]
  have hrn : ‖r‖ ≤ R₀ := by
    apply norm_le_of_small_coords
    · exact abs_le.mpr ⟨by linarith only [hrlo, radius_lt, directionAReal_bounds.1],
        by linarith only [hrhi, radius_lt, columnWidth_bounds.1]⟩
    · rw [hrim]
      exact abs_le.mpr
        ⟨by linarith only [hm.1, directionADepth_bounds.2, directionCDepth_bounds.2],
          by linarith only [hm.2, directionADepth_bounds.2, directionCDepth_bounds.1]⟩
  have hln : ‖l‖ ≤ R₀ := by
    apply norm_le_of_small_coords
    · rw [hlre]
      exact abs_le.mpr ⟨by linarith only [hrlo, radius_lt, directionAReal_bounds.1,
          directionCRealMagnitude_bounds.1],
        by
          linarith only [hrhi, radius_lt, columnWidth_bounds.1, directionCRealMagnitude_bounds.2]⟩
    · rw [hlim, hrim]
      exact abs_le.mpr
        ⟨by linarith only [hm.1, directionADepth_bounds.2, directionCDepth_bounds.1],
          by linarith only [hm.2, directionADepth_bounds.2, directionCDepth_bounds.2]⟩
  have hrl : r - l = directionC := by dsimp only [l]; abel
  have hr_level : r - x - directionA ∈ lattice := by
    refine mem_lattice.mpr ⟨m, 0, ?_⟩
    simp only [r, zero_zsmul, add_zero]
    abel
  have hl_level : y - l - directionA ∈ lattice := by
    have hdecomp : y - l - directionA = y - x - directionA - columnStep - m • verticalStep := by
      dsimp only [l, r, columnStep]
      abel
    rw [hdecomp]
    exact lattice.sub_mem (lattice.sub_mem hlevel (mem_lattice.mpr ⟨0, 1, by simp⟩))
      (mem_lattice.mpr ⟨m, 0, by simp⟩)
  have hcol : y.re = l.re + c := by rw [hre, hlre, hrre, columnWidth]; ring
  exact ((reach_same_column hy hln hcol hl_level).tail
    (Step.forward hln hrn (by rw [hrl]; simp))).trans (reach_same_column hrn hx hrre hr_level)

/-- An incoming right endpoint can reach an outgoing left endpoint in the same lattice level. -/
theorem connect_crossings {x y : ℂ} (hy : ‖y‖ ≤ R₀) (hyOne : ‖y - 1‖ ≤ R₀)
    (hx : ‖x‖ ≤ R₀) (hxOne : ‖x + 1‖ ≤ R₀)
    (hlevel : y - x - directionA ∈ lattice) :
    ReflTransGen (Step R₀) (y, true) (x, false) := by
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp hlevel
  have hre := congrArg Complex.re hmn
  simp only [sub_re, directionA_re, lattice_combination_re] at hre
  have hylo := (abs_le.mp ((abs_re_le_norm _).trans hyOne)).1
  have hxhi := (re_le_norm (x + 1)).trans hxOne
  rw [sub_re, one_re] at hylo
  rw [add_re, one_re] at hxhi
  have hw : 0 < w := by linarith only [columnWidth_bounds.1]
  have hnlo : 0 ≤ n := by
    by_contra! hn
    have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hle := mul_le_mul_of_nonneg_right hn' hw.le
    linarith only [hre, hylo, hxhi, hle, radius_lt, directionAReal_bounds.2, columnWidth_bounds.1]
  have hnhi : n ≤ 1 := by
    by_contra! hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hle := mul_le_mul_of_nonneg_right hn' hw.le
    have hyhi := (re_le_norm y).trans hy
    have hxlo := (abs_le.mp ((abs_re_le_norm _).trans hx)).1
    linarith only [hre, hyhi, hxlo, hle, radius_lt, directionAReal_bounds.1, columnWidth_bounds.1]
  interval_cases n <;> norm_num at hre
  · exact reach_same_column hy hx (by linarith only [hre]) hlevel
  · exact reach_adjacent_column hy hx (by linarith only [hre]) hlevel

end TDCSG.Seven.LatticeWalk

end
