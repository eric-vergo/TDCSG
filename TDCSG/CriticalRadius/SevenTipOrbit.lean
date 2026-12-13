/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenTip
import TDCSG.CriticalRadius.LensCycles
import TDCSG.CriticalRadius.SevenClosePair
import TDCSG.CriticalRadius.WidthContacts

/-!
# Order-seven orbit closures avoid both critical crossings

Each intersection of the two critical circles lies within `0.04` of one of the reference
points `tip` and `-tip`. The finite switch certificate at radius `7/4` therefore excludes
infinite orbits whenever the radius plus the distance to either crossing is at most `1.71`.
Closedness of the infinite-orbit locus extends this exclusion to orbit closures.
-/

public section

open Complex Metric Set
open scoped Real ComplexConjugate

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7

variable {s : ℝ} {x p y : ℂ}

/-- The order-seven branching bound gives a squared critical radius strictly above `2.5`. -/
theorem sq_criticalRadius_lower : 2.5 < criticalRadius 7 ^ 2 := by
  let q := Letter.factor 7 .a
  have hq : q.re = (ζ).re := by rw [← FoldedWalk.conj_factor_a, conj_re]
  have hunit : ‖q‖ ^ 2 = 1 := by rw [show ‖q‖ = 1 from Letter.norm_factor 7 .a, one_pow]
  have hlt : ‖2 - q‖ < criticalRadius 7 := norm_two_sub_exp_lt_criticalRadius_seven
  refine lt_trans ?_ ((sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hlt.le)).mpr hlt)
  rw [Complex.sq_norm, normSq_apply] at hunit
  rw [Complex.sq_norm, normSq_apply, sub_re, sub_im]
  norm_num
  linarith only [hunit, hq, Coeffs.zeta_re, Coeffs.theta_bounds.2]

private theorem tip_bounds : tip.re = 0 ∧ 1.249 ≤ tip.im ∧ tip.im ≤ 1.251 := by
  have him : 0 < (ζ).im := by
    have hζ : ζ = exp ((↑(2 * π / 7 : ℝ) : ℂ) * I) := by
      rw [FoldedWalk.zeta_eq_exp]
      push_cast
      ring_nf
    rw [hζ, exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hlo : 0.62348 ≤ (ζ).re := by rw [Coeffs.zeta_re]; linarith only [Coeffs.theta_bounds.1]
  have hhi : (ζ).re ≤ 0.62350 := by rw [Coeffs.zeta_re]; linarith only [Coeffs.theta_bounds.2]
  have hsq := Complex.sq_norm_sub_sq_re ζ
  rw [show ‖ζ‖ = 1 from Letter.norm_factor 7 .aInv] at hsq
  have hslo := pow_le_pow_left₀ (by norm_num) hlo 2
  have hshi := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 0.62348).trans hlo) hhi 2
  have hlow : 0.7818 ≤ (ζ).im :=
    (sq_le_sq₀ (by norm_num) him.le).mp (by linarith only [hsq, hshi])
  have hhigh : (ζ).im ≤ 0.78187 :=
    (sq_le_sq₀ him.le (by norm_num)).mp (by linarith only [hsq, hslo])
  rw [tip, ← Coeffs.conj_zeta, show (4 : ℂ) / 5 = ((4 / 5 : ℝ) : ℂ) by push_cast; rfl]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, conj_re, conj_im,
    sub_self, mul_zero, zero_mul, add_zero]
  exact ⟨trivial, by linarith only [hlow], by linarith only [hhigh]⟩

/-- Both common boundary points of the critical disks lie within `0.04` of their
respective reference points. -/
theorem dist_common_boundary_tip_or_neg_tip_le (hl : dist y leftCenter = criticalRadius 7)
    (hr : dist y rightCenter = criticalRadius 7) :
    dist y tip ≤ 0.04 ∨ dist y (-tip) ≤ 0.04 := by
  have hl' := congrArg (· ^ 2) hl
  have hr' := congrArg (· ^ 2) hr
  norm_num [dist_sq_eq_re_im, leftCenter, rightCenter] at hl' hr'
  have hre : y.re = 0 := by linarith only [hl', hr']
  rw [hre] at hr'
  have hup := pow_le_pow_left₀ (dist_nonneg.trans hl.le) criticalRadius_le_closePair 2
  have hlow : 1.22 ≤ |y.im| := (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp (by
    rw [sq_abs]
    linarith only [hr', sq_criticalRadius_lower])
  have hhigh : |y.im| ≤ 1.28 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    rw [sq_abs]
    linarith only [hr', hup])
  obtain ⟨ht, hlo, hhi⟩ := tip_bounds
  rcases le_total 0 y.im with h | h
  · left
    rw [abs_of_nonneg h] at hlow hhigh
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, hre, ht, sub_self, abs_zero, zero_add, sub_im, abs_le]
    constructor <;> linarith only [hlow, hhigh, hlo, hhi]
  · right
    rw [abs_of_nonpos h] at hlow hhigh
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, hre, neg_re, ht, neg_zero, sub_self, abs_zero, zero_add, sub_im, neg_im, abs_le]
    constructor <;> linarith only [hlow, hhigh, hlo, hhi]

/-- If the disk of possible pulled-back centres fits in either reference disk,
every normalized switch walk has finite range and the physical orbit is finite. -/
theorem finite_orbit_of_add_dist_tip_le
    (h : s + dist p tip ≤ 7 / 4 ∨ s + dist p (-tip) ≤ 7 / 4) : (orbit 7 7 s s p).Finite := by
  apply not_infinite.mp
  intro hp
  obtain ⟨a, c, hinit, ha, hc, hactive, hstep, -⟩ :=
    exists_infinite_switch_walk_of_infinite_orbit (by decide) hp
  have hbound (w : ℂ) (hw : s + dist p w ≤ 7 / 4) (i : ℕ) : dist w (a i) ≤ 7 / 4 := by
    linarith only [dist_triangle_left w (a i) p, hactive i, hw]
  rcases h with h | h
  · exact ha (finite_range_of_dist_tip_le hinit hc (hbound tip h) hstep)
  -- Negation interchanges the physical centres and preserves the switch equation.
  have hc' (i : ℕ) : -c i ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    rcases hc i with hi | hi
    · simp [hi, leftCenter, rightCenter]
    · simp [mem_singleton_iff.mp hi, leftCenter, rightCenter]
  have hfin : (range fun i ↦ -a i).Finite := by
    refine finite_range_of_dist_tip_le (c := fun i ↦ -c i) (congrArg Neg.neg hinit) hc'
      (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [← dist_neg_neg tip (-a i), neg_neg]
      exact hbound (-tip) h i
    · obtain ⟨k, hk⟩ := hstep i
      exact ⟨k, by linear_combination -hk⟩
  refine ha ((hfin.image Neg.neg).subset ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨-a i, mem_range_self i, neg_neg _⟩

/-- An order-seven seed is in a finite orbit whenever its distance to a common critical
boundary point plus the radius is at most `1.71`. -/
theorem finite_orbit_of_add_dist_common_boundary_le (hl : dist y leftCenter = criticalRadius 7)
    (hr : dist y rightCenter = criticalRadius 7) (h : s + dist p y ≤ 1.71) :
    (orbit 7 7 s s p).Finite := by
  have hbound (w : ℂ) (hw : dist y w ≤ 0.04) : s + dist p w ≤ 7 / 4 := by
    linarith only [dist_triangle p y w, h, hw]
  exact finite_orbit_of_add_dist_tip_le
    ((dist_common_boundary_tip_or_neg_tip_le hl hr).imp (hbound tip) (hbound (-tip)))

/-- Up to radius `1.7`, a closed neighbourhood of radius `0.01` about either common
critical boundary point consists entirely of seeds with finite orbits. -/
theorem finite_orbit_of_dist_common_boundary_le (hs : s ≤ 1.7)
    (hl : dist y leftCenter = criticalRadius 7) (hr : dist y rightCenter = criticalRadius 7)
    (hp : dist p y ≤ 0.01) : (orbit 7 7 s s p).Finite :=
  finite_orbit_of_add_dist_common_boundary_le hl hr (by linarith only [hs, hp])

/-- Every point in the closure of an infinite order-seven orbit stays quantitatively
separated from the common critical boundary points at radii up to `1.71`. -/
theorem add_dist_common_boundary_gt_of_mem_closure_orbit (hx : (orbit 7 7 s s x).Infinite)
    (hp : p ∈ closure (orbit 7 7 s s x)) (hl : dist y leftCenter = criticalRadius 7)
    (hr : dist y rightCenter = criticalRadius 7) : 1.71 < s + dist p y :=
  lt_of_not_ge fun h ↦ infinite_orbit_of_mem_closure_orbit hx hp
    (finite_orbit_of_add_dist_common_boundary_le hl hr h)

/-- The closed `0.01`-neighbourhood of either critical crossing misses the closure of
every infinite order-seven orbit at any radius up to `1.7`. -/
theorem disjoint_closedBall_common_boundary_closure_orbit (hx : (orbit 7 7 s s x).Infinite)
    (hs : s ≤ 1.7) (hl : dist y leftCenter = criticalRadius 7)
    (hr : dist y rightCenter = criticalRadius 7) :
    Disjoint (closedBall y 0.01) (closure (orbit 7 7 s s x)) :=
  Set.disjoint_left.mpr fun _ hp hmem ↦ infinite_orbit_of_mem_closure_orbit hx hmem
    (finite_orbit_of_dist_common_boundary_le hs hl hr (mem_closedBall.mp hp))

/-- Neither crossing of the two critical circles belongs to the closure of any infinite
critical orbit at order seven. -/
theorem notMem_closure_orbit_of_common_boundary
    (hx : (orbit 7 7 (criticalRadius 7) (criticalRadius 7) x).Infinite)
    (hl : dist y leftCenter = criticalRadius 7) (hr : dist y rightCenter = criticalRadius 7) :
    y ∉ closure (orbit 7 7 (criticalRadius 7) (criticalRadius 7) x) :=
  Set.disjoint_left.mp (disjoint_closedBall_common_boundary_closure_orbit hx
    (criticalRadius_le_closePair.trans (by norm_num)) hl hr) (mem_closedBall_self (by norm_num))

end TDCSG.Seven
