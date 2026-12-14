/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.LinearCombination

/-!
# A strict circular orbit with a prescribed right-disk test

Clockwise coordinates increase with each use of the left generator. Above radius two
we flag the outside of the right disk. All observation sites avoid both rims.
-/

@[expose] public section

open Real ZMod Metric Filter Topology

namespace TDCSG.Walls.MarkedMean

noncomputable section

variable {N k : ℕ} [NeZero N] {R : ℝ}

/-- One bit from the second disk, with the polarity depending only on the radius. -/
def flag (R : ℝ) (z : ℂ) : Prop :=
  if R ≤ 2 then z ∈ rightDisk R else z ∉ rightDisk R

/-- A strictly legal clockwise orbit with a calibrated interval of accepted sites. -/
structure Placement (N : ℕ) [NeZero N] (R : ℝ) (k : ℕ) where
  site : ZMod N → ℂ
  injective : Function.Injective site
  left : ∀ x, dist (site x) leftCenter < R
  turns : ∀ x (m : ℕ), (genA N R)^[m] (site x) = site (x + (m : ZMod N))
  clear : ∀ x, dist (site x) rightCenter ≠ R
  accepts : ∀ x, flag R (site x) ↔ x.val < k

private def point (v a : ℝ) (x : ZMod N) : ℂ :=
  leftCenter + v * Complex.exp (a * Complex.I) * stdAddChar (-x)

private lemma left_dist (v a : ℝ) (x : ZMod N) :
    dist (point v a x) leftCenter = |v| := by
  simp [point, dist_eq_norm, stdAddChar_apply, Complex.norm_exp_ofReal_mul_I]

private lemma point_turns {v a : ℝ} (hv : |v| < R) (x : ZMod N) (m : ℕ) :
    (genA N R)^[m] (point v a x) = point v a (x + (m : ZMod N)) := by
  have hm : point v a x ∈ closedBall leftCenter R := by
    rw [mem_closedBall, left_dist]
    exact hv.le
  rw [genA, iterate_diskRotation_of_mem hm, iterate_rotation, ← Complex.exp_nat_mul]
  simp only [point, neg_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  rw [stdAddChar_apply (m : ZMod N), toCircle_natCast, ← Complex.exp_neg,
    show (m : ℂ) * -(2 * π * Complex.I / N) = -(2 * π * Complex.I * m / N) by ring]
  ring

private def sqDist (v c : ℝ) := v ^ 2 + 4 - 4 * v * c

private lemma right_dist (v a : ℝ) (x : ZMod N) :
    dist (point v a x) rightCenter ^ 2 =
      sqDist v (cos (2 * x.val * (π / N) - a)) := by
  let b : ℝ := a - 2 * x.val * (π / N)
  have h : point v a x - rightCenter = v * Complex.exp (b * Complex.I) - 2 := by
    rw [point, AddChar.map_neg_eq_inv, stdAddChar_apply, toCircle_apply,
      ← Complex.exp_neg, mul_assoc, ← Complex.exp_add,
      show (a : ℂ) * Complex.I + -(2 * π * Complex.I * x.val / N) =
        b * Complex.I by dsimp [b]; push_cast; ring]
    unfold leftCenter rightCenter
    ring
  rw [dist_eq_norm, h, Complex.sq_norm, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, mul_one, sq_abs, ← Real.cos_neg, neg_sub]
  simp only [Complex.normSq_ofNat, Complex.mul_re, Complex.ofReal_re, Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, Complex.conj_re,
    Complex.re_ofNat, Complex.mul_im, add_zero, Complex.conj_im, Complex.im_ofNat,
    neg_zero, mul_zero]
  unfold b sqDist
  ring

private lemma angle_bounds (hk : 0 < k) (hN : 2 * k ≤ N) (x : ZMod N) :
    let u := π / N
    let a := (k - 1 : ℝ) * u
    let c := cos (2 * x.val * u - a)
    (x.val < k → cos a ≤ c) ∧ (k ≤ x.val → c ≤ cos ((k + 1 : ℝ) * u)) := by
  intro u a c
  have hn : 0 < N := NeZero.pos _
  have hu : 0 < u := by unfold u; positivity
  have huN : N * u = π := mul_div_cancel₀ _ (NeZero.ne (N : ℝ))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN' : (2 : ℝ) * k ≤ N := by exact_mod_cast hN
  have ha : a ≤ π := by
    unfold a
    exact (mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) - 1 ≤ N) hu.le).trans huN.le
  constructor
  · intro hx
    have h : (x.val : ℝ) + 1 ≤ k := by exact_mod_cast hx
    unfold c
    rw [← cos_abs (2 * x.val * u - a)]
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ha
    unfold a
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) x.val]
  · intro hx
    have h : (k : ℝ) ≤ x.val := by exact_mod_cast hx
    have h' : (x.val : ℝ) + 1 ≤ N := by exact_mod_cast x.val_lt
    have hb : (k + 1 : ℝ) * u ≤ 2 * x.val * u - a := by unfold a; nlinarith
    have hd : (k + 1 : ℝ) * u ≤ 2 * π - (2 * x.val * u - a) := by unfold a; nlinarith
    unfold c
    by_cases hπ : 2 * x.val * u - a ≤ π
    · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ hb
    rw [← cos_two_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hd

private def score (R v c : ℝ) := v * (R ^ 2 - sqDist v c)

private lemma score_mono (R v : ℝ) : Monotone (score R v) := by
  intro x y h
  unfold score sqDist
  linear_combination 4 * v ^ 2 * h

private lemma placement_of_score (hR : 1 < R) (hk : 0 < k) (hN : 2 * k ≤ N)
    {v : ℝ} (hv : |v| < R) (hs : R ≤ 2 ↔ 0 < v)
    (hi : 0 < score R v (cos ((k - 1 : ℝ) * (π / N))))
    (ho : score R v (cos ((k + 1 : ℝ) * (π / N))) < 0) :
    Nonempty (Placement N R k) := by
  let a := (k - 1 : ℝ) * (π / N)
  have hv₀ : v ≠ 0 := by
    rintro rfl
    simp [score] at hi
  have hinj : Function.Injective (point v a : ZMod N → ℂ) := by
    intro x y h
    simp only [point, add_right_inj] at h
    exact neg_injective (injective_stdAddChar
      (mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hv₀)
        (Complex.exp_ne_zero _)) h))
  have spec (x : ZMod N) :
      dist (point v a x) rightCenter ≠ R ∧ (flag R (point v a x) ↔ x.val < k) := by
    obtain ⟨h₁, h₂⟩ := angle_bounds hk hN x
    let d := dist (point v a x) rightCenter
    have hd : 0 ≤ d := dist_nonneg
    have ht : v * (R ^ 2 - d ^ 2) =
        score R v (cos (2 * x.val * (π / N) - a)) := by
      unfold d score
      rw [right_dist]
    simp only [flag, rightDisk, mem_closedBall]
    by_cases hx : x.val < k
    · have hp : 0 < v * (R ^ 2 - d ^ 2) := ht.symm ▸ hi.trans_le (score_mono R v (h₁ hx))
      rw [iff_true_intro hx, iff_true]
      split
      · rename_i h
        have : d < R := by nlinarith [pos_of_mul_pos_right hp (hs.mp h).le]
        exact ⟨this.ne, this.le⟩
      · rename_i h
        have : R < d := by nlinarith [neg_of_mul_pos_right hp (not_lt.mp (hs.not.mp h))]
        exact ⟨this.ne', this.not_ge⟩
    · have hp : v * (R ^ 2 - d ^ 2) < 0 := by
        rw [ht]
        exact (score_mono R v (h₂ (not_lt.mp hx))).trans_lt ho
      rw [iff_false_intro hx, iff_false]
      split
      · rename_i h
        have : R < d := by nlinarith [neg_of_mul_neg_right hp (hs.mp h).le]
        exact ⟨this.ne', this.not_ge⟩
      · rename_i h
        have : d < R := by nlinarith [pos_of_mul_neg_right hp (not_lt.mp (hs.not.mp h))]
        exact ⟨this.ne, not_not.mpr this.le⟩
  exact ⟨point v a, hinj, fun x ↦ (left_dist v a x).trans_lt hv,
    point_turns hv, fun x ↦ (spec x).1, fun x ↦ (spec x).2⟩

/-- Off radius two a small displacement from tangency singles out exactly one site. -/
theorem singleton_placement (hN : 3 ≤ N) (hR : 1 < R) (hne : R ≠ 2) :
    Nonempty (Placement N R 1) := by
  let d := 2 - R
  let c := cos ((1 + 1 : ℝ) * (π / N))
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdR : |d| < R := by unfold d; rw [abs_lt]; constructor <;> linarith
  have hc : c < 1 := by
    have h : (3 : ℝ) ≤ N := by exact_mod_cast hN
    rw [← cos_zero]
    apply cos_lt_cos_of_nonneg_of_le_pi le_rfl
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [pi_pos]
    · positivity
  have hneg : score R d c < 0 := by
    rw [show score R d c = -(4 * d ^ 2 * (1 - c)) by unfold score sqDist d; ring]
    exact neg_neg_of_pos (by positivity)
  let v (t : ℝ) := d * (1 + t)
  have hleft : ∀ᶠ t in 𝓝 (0 : ℝ), |v t| < R :=
    (show ContinuousAt (fun t ↦ |v t|) 0 by unfold v; fun_prop).eventually
      (gt_mem_nhds (by simpa [v] using hdR))
  have hout : ∀ᶠ t in 𝓝 (0 : ℝ), score R (v t) c < 0 :=
    (show ContinuousAt (fun t ↦ score R (v t) c) 0 by unfold score sqDist v; fun_prop).eventually
      (gt_mem_nhds (by simpa [v] using hneg))
  obtain ⟨t, ⟨ht, ht'⟩, hp⟩ := ((hleft.and hout).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.and self_mem_nhdsWithin).exists
  change 0 < t at hp
  refine placement_of_score hR (by decide) (by omega) ht ?_ ?_ (by simpa [c] using ht')
  · unfold v d
    rw [mul_pos_iff_of_pos_right (by positivity), sub_pos]
    exact le_iff_lt_or_eq.trans (or_iff_left hne)
  · simp only [Nat.cast_one, sub_self, zero_mul, cos_zero]
    rw [show score R (v t) 1 = d ^ 2 * (1 + t) * t * (2 + R - v t) by
      unfold score sqDist v d; ring]
    have : 0 < 2 + R - v t := by linarith [(abs_lt.mp ht).2]
    positivity

/-- At radius two, centring the arc realizes every shorter width in the available range. -/
theorem two_placement (hk : 0 < k) (hN : 2 * k ≤ N) (ha : N < 3 * (k + 1)) :
    Nonempty (Placement N 2 k) := by
  let u := π / N
  let a := (k - 1 : ℝ) * u
  let b := (k + 1 : ℝ) * u
  have hn : 0 < N := NeZero.pos _
  have hu : 0 < u := by unfold u; positivity
  have huN : N * u = π := mul_div_cancel₀ _ (NeZero.ne (N : ℝ))
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN' : (2 : ℝ) * k ≤ N := by exact_mod_cast hN
  have ha' : (N : ℝ) < 3 * (k + 1 : ℝ) := by exact_mod_cast ha
  have hl : 0 ≤ a := mul_nonneg (by linarith) hu.le
  have hu' : b ≤ π := by unfold b; nlinarith
  have hc : max 0 (cos b) < min (1 / 2) (cos a) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨by norm_num, cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ?_⟩⟩, ?_,
      cos_lt_cos_of_nonneg_of_le_pi hl hu' ?_⟩
    · unfold a; nlinarith
    · rw [← cos_pi_div_three]
      apply cos_lt_cos_of_nonneg_of_le_pi (by positivity) hu'
      unfold b; nlinarith
    · unfold a b; nlinarith
  obtain ⟨c, hc₁, hc₂⟩ := exists_between hc
  obtain ⟨hc₀, ho⟩ := max_lt_iff.mp hc₁
  obtain ⟨hhalf, hi⟩ := lt_min_iff.mp hc₂
  refine placement_of_score (by norm_num) hk hN (v := 4 * c)
    (by rw [abs_of_pos (by positivity)]; linarith) (by simp [hc₀]) ?_ ?_
  · change 0 < score 2 (4 * c) (cos a)
    unfold score sqDist
    linear_combination 64 * c ^ 2 * hi
  · change score 2 (4 * c) (cos b) < 0
    unfold score sqDist
    linear_combination 64 * c ^ 2 * ho

/-- At every overlapping radius the joint event can use a nonempty interval of at most
half the cycle. Away from two the same construction needs only a single flag. -/
theorem exists_placement (hN : 3 ≤ N) (hR : 1 < R) :
    ∃ k, 0 < k ∧ 2 * k ≤ N ∧ (R ≠ 2 → k = 1) ∧ Nonempty (Placement N R k) := by
  by_cases h : R = 2
  · subst R
    exact ⟨N / 2, by omega, by omega, by simp, two_placement (by omega) (by omega) (by omega)⟩
  exact ⟨1, by decide, by omega, fun _ ↦ rfl, singleton_placement hN hR h⟩

end

end TDCSG.Walls.MarkedMean
