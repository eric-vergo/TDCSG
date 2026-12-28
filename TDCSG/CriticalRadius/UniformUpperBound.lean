/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

import Mathlib.NumberTheory.Niven
public import TDCSG.CriticalRadius.FrameTile
public import TDCSG.CriticalRadius.LensBranch

/-!
# A uniform upper bound from four blocks of disk turns

The blocks ABBA and BAAB have a common linear part and opposite displacements. At the
origin, four such blocks give two collinear frame shifts. Their ratio is irrational
for orders at least twenty-five. The disk tests and the frame tile require a radius
margin of order `‖1 - exp (-2πi / n)‖ ^ 4` above the lens branching bound.
-/

@[expose] public section

open Complex Metric Set
open scoped ComplexConjugate Real

namespace TDCSG.CriticalRadius

private def blockDisplacement (q : ℂ) : ℂ := (q ^ 2 - 1) * (1 - q) ^ 2

private def blockEndpoint (q c z : ℂ) : ℂ := q ^ 4 * z - c * blockDisplacement q

local notation "t(" q ")" => ‖(1 : ℂ) - q‖

local notation "g(" q ")" => ‖(2 : ℂ) - q‖

private theorem norm_pow_sub_one_le {q : ℂ} (hq : ‖q‖ = 1) (k : ℕ) :
    ‖q ^ k - 1‖ ≤ k * t(q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show q ^ k * q - 1 = (q ^ k - 1) * q + (q - 1) by ring]
    calc
      _ ≤ ‖(q ^ k - 1) * q‖ + ‖q - 1‖ := norm_add_le _ _
      _ ≤ (k : ℝ) * t(q) + t(q) := by
        rw [norm_mul, hq, mul_one, norm_sub_rev q 1]
        gcongr
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]

private theorem norm_blockDisplacement_le {q : ℂ} (hq : ‖q‖ = 1) :
    ‖blockDisplacement q‖ ≤ 2 * t(q) ^ 3 := by
  have h : ‖q ^ 2 - 1‖ ≤ 2 * t(q) := by
    simpa only [Nat.cast_ofNat] using norm_pow_sub_one_le hq 2
  rw [blockDisplacement, norm_mul, norm_pow]
  calc
    _ ≤ (2 * t(q)) * t(q) ^ 2 := by gcongr
    _ = _ := by ring

private theorem abs_re_blockDisplacement_le {q : ℂ} (hq : ‖q‖ = 1) :
    |(blockDisplacement q).re| ≤ 4 * t(q) ^ 4 := by
  let d := blockDisplacement q
  have hqq : q * conj q = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hq]
    norm_num
  have hq₂ : q ^ 2 * conj q ^ 2 = 1 := by rw [← mul_pow, hqq, one_pow]
  have hc : q ^ 4 * conj d = -d := by
    simp only [d, blockDisplacement, map_mul, map_pow, map_sub, map_one]
    have h₁ : q * (1 - conj q) = q - 1 := by rw [mul_sub, mul_one, hqq]
    have h₂ : q ^ 2 * (conj q ^ 2 - 1) = 1 - q ^ 2 := by rw [mul_sub, mul_one, hq₂]
    calc
      _ = (q ^ 2 * (conj q ^ 2 - 1)) * (q * (1 - conj q)) ^ 2 := by ring
      _ = _ := by rw [h₁, h₂]; ring
  have he : ((1 - q ^ 4) * conj d).re = 2 * d.re := by
    rw [sub_mul, one_mul, hc, sub_neg_eq_add, add_re, conj_re, two_mul]
  have h₄ : ‖q ^ 4 - 1‖ ≤ 4 * t(q) := by
    simpa only [Nat.cast_ofNat] using norm_pow_sub_one_le hq 4
  have hle : 2 * |d.re| ≤ 2 * (4 * t(q) ^ 4) := by
    calc
      2 * |d.re| = |((1 - q ^ 4) * conj d).re| := by
        rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ ‖(1 - q ^ 4) * conj d‖ := abs_re_le_norm _
      _ ≤ (4 * t(q)) * (2 * t(q) ^ 3) := by
        rw [norm_mul, norm_conj, norm_sub_rev 1 (q ^ 4)]
        exact mul_le_mul h₄ (norm_blockDisplacement_le hq) (norm_nonneg _) (by positivity)
      _ = 2 * (4 * t(q) ^ 4) := by ring
  linarith only [hle]

private theorem abs_re_mul_le (q z : ℂ) : |(q * z).re| ≤ |z.re| + ‖q - 1‖ * ‖z‖ := by
  rw [show q * z = z + (q - 1) * z by ring, add_re]
  exact (abs_add_le _ _).trans (add_le_add_right ((abs_re_le_norm _).trans_eq (norm_mul ..)) _)

private theorem blockEndpoint_bounds {q c z : ℂ} {j : ℕ} (hq : ‖q‖ = 1)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hz : ‖z‖ ≤ 2 * j * t(q) ^ 3) (hre : |z.re| ≤ 4 * (j : ℝ) ^ 2 * t(q) ^ 4) :
    ‖blockEndpoint q c z‖ ≤ 2 * (j + 1 : ℕ) * t(q) ^ 3 ∧
      |(blockEndpoint q c z).re| ≤ 4 * ((j + 1 : ℕ) : ℝ) ^ 2 * t(q) ^ 4 := by
  have hdist : ‖q ^ 4 - 1‖ ≤ 4 * t(q) := by
    simpa only [Nat.cast_ofNat] using norm_pow_sub_one_le hq 4
  have hcn : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp [leftCenter, rightCenter]
  constructor
  · calc
      ‖blockEndpoint q c z‖ ≤ ‖q ^ 4 * z‖ + ‖c * blockDisplacement q‖ := norm_sub_le _ _
      _ ≤ 2 * j * t(q) ^ 3 + 2 * t(q) ^ 3 := by
        rw [norm_mul, norm_pow, hq, one_pow, one_mul, norm_mul, hcn, one_mul]
        exact add_le_add hz (norm_blockDisplacement_le hq)
      _ = _ := by push_cast; ring
  · have hc' : |(c * blockDisplacement q).re| = |(blockDisplacement q).re| := by
      rcases hc with rfl | rfl <;> simp [leftCenter, rightCenter]
    have hmul : ‖q ^ 4 - 1‖ * ‖z‖ ≤ (4 * t(q)) * (2 * j * t(q) ^ 3) :=
      mul_le_mul hdist hz (norm_nonneg _) (by positivity)
    calc
      |(blockEndpoint q c z).re| ≤ |(q ^ 4 * z).re| + |(c * blockDisplacement q).re| := by
        rw [blockEndpoint, sub_re]
        exact abs_sub _ _
      _ ≤ (4 * (j : ℝ) ^ 2 * t(q) ^ 4 + (4 * t(q)) * (2 * j * t(q) ^ 3)) +
          4 * t(q) ^ 4 := by
        rw [hc']
        exact add_le_add ((abs_re_mul_le _ _).trans (add_le_add hre hmul))
          (abs_re_blockDisplacement_le hq)
      _ = _ := by push_cast; ring

private theorem one_le_norm_two_sub {q : ℂ} (hq : ‖q‖ = 1) : 1 ≤ g(q) := by
  have h := norm_sub_le ((2 : ℂ) - q) (-q)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, hq, norm_ofNat] at h
  linarith only [h]

private theorem norm_sub_center_sq_le {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (z : ℂ) : ‖z - c‖ ^ 2 ≤ 1 + 2 * |z.re| + ‖z‖ ^ 2 := by
  have h := le_abs_self z.re
  have h' := neg_le_abs z.re
  rcases hc with rfl | rfl <;>
    simp only [leftCenter, rightCenter, Complex.sq_norm, normSq_apply, sub_re, sub_im, neg_re,
      neg_im, one_re, one_im, neg_zero, sub_zero] <;> nlinarith only [h, h']

private theorem norm_middle_sq_le {q c : ℂ} (hq : ‖q‖ = 1)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (z : ℂ) :
    ‖q * z + c * (2 - q)‖ ^ 2 ≤ g(q) ^ 2 + 2 * (|z.re| + 2 * t(q) * ‖z‖) + ‖z‖ ^ 2 := by
  have hqq : q * conj q = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, hq]
    norm_num
  have hcross : q * z * conj (2 - q) = (2 * q - 1) * z := by
    rw [map_sub, map_ofNat]
    linear_combination -z * hqq
  have hre : |((2 * q - 1) * z).re| ≤ |z.re| + 2 * t(q) * ‖z‖ := by
    have h := abs_re_mul_le (2 * q - 1) z
    rwa [show 2 * q - 1 - 1 = 2 * (q - 1) by ring, norm_mul, norm_ofNat, norm_sub_rev q 1] at h
  have hsq (x y : ℂ) :
      ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (x * conj y).re := by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, Complex.mul_re, conj_re, conj_im]
    ring
  have hqz : ‖q * z‖ = ‖z‖ := by rw [norm_mul, hq, one_mul]
  rcases hc with rfl | rfl
  · rw [leftCenter, neg_one_mul, hsq, hqz, norm_neg, map_neg, mul_neg, neg_re, hcross]
    linarith only [hre, neg_le_abs ((2 * q - 1) * z).re]
  · rw [rightCenter, one_mul, hsq, hqz, hcross]
    linarith only [hre, le_abs_self ((2 * q - 1) * z).re]

private theorem sq_norm_le_of_block_bound {q z : ℂ} (hq : ‖q‖ = 1)
    (hz : ‖z‖ ≤ 8 * t(q) ^ 3) :
    ‖z‖ ^ 2 ≤ 256 * t(q) ^ 4 := by
  have ht : t(q) ≤ 2 := by
    simpa only [norm_one, hq, one_add_one_eq_two] using norm_sub_le (1 : ℂ) q
  calc
    _ ≤ (8 * t(q) ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz _
    _ = 64 * t(q) ^ 2 * t(q) ^ 4 := by ring
    _ ≤ 64 * (2 : ℝ) ^ 2 * t(q) ^ 4 := by gcongr
    _ = _ := by norm_num

private theorem norm_le_of_sq_le {q z : ℂ} (hq : ‖q‖ = 1)
    (hz : ‖z‖ ^ 2 ≤ g(q) ^ 2 + 416 * t(q) ^ 4) :
    ‖z‖ ≤ g(q) + 208 * t(q) ^ 4 := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero]
  have h := mul_nonneg (sub_nonneg.mpr (one_le_norm_two_sub hq))
    (pow_nonneg (norm_nonneg ((1 : ℂ) - q)) 4)
  nlinarith only [hz, h, sq_nonneg (t(q) ^ 4)]

private theorem norm_sub_center_le_of_block_bounds {q c z : ℂ} (hq : ‖q‖ = 1)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hz : ‖z‖ ≤ 8 * t(q) ^ 3)
    (hre : |z.re| ≤ 64 * t(q) ^ 4) : ‖z - c‖ ≤ g(q) + 208 * t(q) ^ 4 := by
  apply norm_le_of_sq_le hq
  have hg := one_le_norm_two_sub hq
  have hgs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hg 2
  have ht : 0 ≤ t(q) ^ 4 := by positivity
  linarith only [norm_sub_center_sq_le hc z, sq_norm_le_of_block_bound hq hz, hre, hgs, ht]

private theorem norm_middle_le_of_block_bounds {q c z : ℂ} (hq : ‖q‖ = 1)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (hz : ‖z‖ ≤ 8 * t(q) ^ 3)
    (hre : |z.re| ≤ 64 * t(q) ^ 4) :
    ‖q * z + c * (2 - q)‖ ≤ g(q) + 208 * t(q) ^ 4 := by
  apply norm_le_of_sq_le hq
  have hprod : 2 * t(q) * ‖z‖ ≤ 16 * t(q) ^ 4 := calc
    _ ≤ 2 * t(q) * (8 * t(q) ^ 3) := by gcongr
    _ = _ := by ring
  linarith only [norm_middle_sq_le hq hc z, hprod, sq_norm_le_of_block_bound hq hz, hre]

private theorem ReachableFrame.block {n : ℕ} {u z c : ℂ}
    (hf : ReachableFrame n (g(Letter.factor n .a) + 208 * t(Letter.factor n .a) ^ 4) 0 (u, z))
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hz : ‖z‖ ≤ 8 * t(Letter.factor n .a) ^ 3)
    (hre : |z.re| ≤ 64 * t(Letter.factor n .a) ^ 4)
    (hz' : ‖blockEndpoint (Letter.factor n .a) c z‖ ≤ 8 * t(Letter.factor n .a) ^ 3)
    (hre' : |(blockEndpoint (Letter.factor n .a) c z).re| ≤ 64 * t(Letter.factor n .a) ^ 4) :
    ReachableFrame n (g(Letter.factor n .a) + 208 * t(Letter.factor n .a) ^ 4) 0
      ((Letter.factor n .a) ^ 4 * u, blockEndpoint (Letter.factor n .a) c z) := by
  let q := Letter.factor n .a
  let r := g(q) + 208 * t(q) ^ 4
  let z₁ := c + q * (z - c)
  let z₂ := -c + q * (z₁ - -c)
  let z₃ := -c + q * (z₂ - -c)
  let z₄ := c + q * (z₃ - c)
  have hq : ‖q‖ = 1 := Letter.norm_factor n .a
  have hc' : -c ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    rcases hc with rfl | rfl <;> simp [leftCenter, rightCenter]
  have h₄ : z₄ = blockEndpoint q c z := by
    simp only [z₄, z₃, z₂, z₁, blockEndpoint, blockDisplacement]
    ring
  have h₁mem : z ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]
    exact norm_sub_center_le_of_block_bounds hq hc hz hre
  have h₂mem : z₁ ∈ closedBall (-c) r := by
    rw [mem_closedBall, dist_eq_norm, show z₁ - -c = q * z + c * (2 - q) by dsimp [z₁]; ring]
    exact norm_middle_le_of_block_bounds hq hc hz hre
  have h₃mem : z₂ ∈ closedBall (-c) r := by
    rw [mem_closedBall, dist_eq_norm, show z₂ - -c = q * (z₁ - -c) by dsimp [z₂]; ring,
      norm_mul, hq, one_mul, ← dist_eq_norm, ← mem_closedBall]
    exact h₂mem
  have h₄mem : z₃ ∈ closedBall c r := by
    have he : ‖z₄ - c‖ = ‖z₃ - c‖ := by
      rw [show z₄ - c = q * (z₃ - c) by dsimp [z₄]; ring, norm_mul, hq, one_mul]
    rw [mem_closedBall, dist_eq_norm, ← he, h₄]
    exact norm_sub_center_le_of_block_bounds hq hc hz' hre'
  have h₁ : ReachableFrame n r 0 (q * u, z₁) := hf.step hc (by simpa only [mul_zero, zero_add])
  have h₂ : ReachableFrame n r 0 (q * (q * u), z₂) :=
    h₁.step hc' (by simpa only [mul_zero, zero_add])
  have h₃ : ReachableFrame n r 0 (q * (q * (q * u)), z₃) :=
    h₂.step hc' (by simpa only [mul_zero, zero_add])
  have h₄reach : ReachableFrame n r 0 (q * (q * (q * (q * u))), z₄) :=
    h₃.step hc (by simpa only [mul_zero, zero_add])
  rw [← h₄, ← show q * (q * (q * (q * u))) = q ^ 4 * u by ring]
  exact h₄reach

private theorem reachableFrame_foldr_blockEndpoint (n : ℕ) (cs : List ℂ)
    (hlen : cs.length ≤ 4) (hcenters : ∀ c ∈ cs, c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    let q := Letter.factor n .a
    let z := cs.foldr (blockEndpoint q) 0
    ReachableFrame n (g(q) + 208 * t(q) ^ 4) 0 (q ^ (4 * cs.length), z) ∧
      ‖z‖ ≤ 2 * cs.length * t(q) ^ 3 ∧ |z.re| ≤ 4 * (cs.length : ℝ) ^ 2 * t(q) ^ 4 := by
  let q := Letter.factor n .a
  have hq : ‖q‖ = 1 := Letter.norm_factor n .a
  have hwiden (j : ℕ) (hj : j ≤ 4) {z : ℂ}
      (hz : ‖z‖ ≤ 2 * j * t(q) ^ 3) (hre : |z.re| ≤ 4 * (j : ℝ) ^ 2 * t(q) ^ 4) :
      ‖z‖ ≤ 8 * t(q) ^ 3 ∧ |z.re| ≤ 64 * t(q) ^ 4 := by
    have h : (j : ℝ) ≤ 4 := by exact_mod_cast hj
    constructor
    · refine hz.trans ?_
      calc
        _ ≤ 2 * 4 * t(q) ^ 3 := by gcongr
        _ = _ := by norm_num
    · refine hre.trans ?_
      calc
        _ ≤ 4 * (4 : ℝ) ^ 2 * t(q) ^ 4 := by gcongr
        _ = _ := by norm_num
  induction cs with
  | nil => simpa using (ReachableFrame.one : ReachableFrame n (g(q) + 208 * t(q) ^ 4) 0 (1, 0))
  | cons c cs ih =>
    have hlen' : cs.length ≤ 4 := by simp only [List.length_cons] at hlen; omega
    have hc := hcenters c List.mem_cons_self
    obtain ⟨hf, hz, hre⟩ := ih hlen' fun b hb ↦ hcenters b (List.mem_cons_of_mem c hb)
    obtain ⟨hz', hre'⟩ := blockEndpoint_bounds hq hc hz hre
    obtain ⟨hzn, hzr⟩ := hwiden cs.length hlen' hz hre
    obtain ⟨hzn', hzr'⟩ := hwiden (cs.length + 1) hlen hz' hre'
    simp only [List.length_cons, List.foldr_cons, Nat.mul_add, Nat.mul_one, pow_add]
    exact ⟨by
      rw [mul_comm (q ^ (4 * cs.length)) (q ^ 4)]
      exact hf.block hc hzn hzr hzn' hzr', hz', hre'⟩

private theorem fourBlockShift {n : ℕ} {cs ds : List ℂ}
    (hcs : cs.length = 4) (hds : ds.length = 4)
    (hc : ∀ c ∈ cs, c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hd : ∀ c ∈ ds, c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    let q := Letter.factor n .a
    FrameShift n (g(q) + 208 * t(q) ^ 4) 0
      ((cs.foldr (blockEndpoint q) 0 - ds.foldr (blockEndpoint q) 0) / (q ^ 4) ^ 4) := by
  let q := Letter.factor n .a
  let a := cs.foldr (blockEndpoint q) 0
  let b := ds.foldr (blockEndpoint q) 0
  have hn : ‖(q ^ 4) ^ 4‖ = 1 := by
    rw [norm_pow, norm_pow, Letter.norm_factor n .a, one_pow, one_pow]
  have hne : (q ^ 4) ^ 4 ≠ 0 := by
    exact norm_ne_zero_iff.1 (hn ▸ one_ne_zero)
  have hpow : (q ^ 4) ^ 4 = q ^ (4 * 4) := pow_mul q 4 4 |>.symm
  refine ⟨(q ^ 4) ^ 4, b, ?_, ?_⟩
  · rw [hpow]
    simpa only [hds] using (reachableFrame_foldr_blockEndpoint n ds hds.le hd).1
  · rw [show b + (q ^ 4) ^ 4 * ((a - b) / (q ^ 4) ^ 4) = a by
      rw [mul_div_cancel₀ _ hne, add_sub_cancel], hpow]
    simpa only [hcs] using (reachableFrame_foldr_blockEndpoint n cs hcs.le hc).1

private theorem exists_block_ratio {n : ℕ} (hn : 25 ≤ n) :
    ∃ τ : ℝ, 1 < τ ∧ τ < 2 ∧ Irrational τ ∧
      (τ : ℂ) = (Letter.factor n .a) ^ 4 + ((Letter.factor n .a) ^ 4)⁻¹ := by
  let θ : ℝ := 8 * π / n
  let τ : ℝ := 2 * Real.cos θ
  have hnR : (24 : ℝ) < n := by exact_mod_cast (show 24 < n by omega)
  have hθ₀ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ < π / 3 := by
    calc
      θ < 8 * π / 24 := div_lt_div_of_pos_left (by positivity) (by norm_num) hnR
      _ = _ := by ring
  have hτ₁ : 1 < τ := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hθ₀.le (by linarith [Real.pi_pos]) hθ₁
    rw [Real.cos_pi_div_three] at h
    dsimp [τ]
    linarith only [h]
  have hτ₂ : τ < 2 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
      (hθ₁.le.trans (by linarith [Real.pi_pos])) hθ₀
    rw [Real.cos_zero] at h
    dsimp [τ]
    linarith only [h]
  have hτalg : IsIntegral ℤ τ := by
    have hcast : ((8 / (n : ℚ) : ℚ) : ℝ) * π = θ := by push_cast; dsimp [θ]; ring
    rw [show τ = 2 * Real.cos θ from rfl, ← hcast]
    exact Real.isIntegral_two_mul_cos_rat_mul_pi _
  have hτirr : Irrational τ := by
    intro hrat
    obtain ⟨i, hi⟩ : τ ∈ range (Int.cast : ℤ → ℝ) := hτalg.mem_range_ratCast_iff.1 hrat
    have hi₁ : (1 : ℤ) < i := by exact_mod_cast (show (1 : ℝ) < i from hi.symm ▸ hτ₁)
    have hi₂ : i < (2 : ℤ) := by exact_mod_cast (show (i : ℝ) < 2 from hi.symm ▸ hτ₂)
    omega
  refine ⟨τ, hτ₁, hτ₂, hτirr, ?_⟩
  have he : (Letter.factor n .a) ^ 4 = exp (-((θ : ℂ) * I)) := by
    rw [Letter.factor, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    dsimp [θ]
    push_cast
    ring
  rw [he, Complex.exp_neg, inv_inv]
  simp only [τ, ofReal_mul, ofReal_ofNat, ofReal_cos, Complex.cos]
  rw [neg_mul, Complex.exp_neg]
  ring

private theorem frameTile_of_irrational_ratio {n : ℕ} {r τ : ℝ} {v d : ℂ}
    (hτ : 1 < τ) (hirr : Irrational τ) (hd₀ : d ≠ 0) (he : v = (τ : ℂ) * d)
    (hv : FrameShift n r 0 v) (hd : FrameShift n r 0 d) : FrameTile n r 0 v 0 d := by
  have hτ₀ : 0 < τ := zero_lt_one.trans hτ
  refine ⟨hv, FrameShift.zero .., hd, ?_, ?_⟩
  · refine ⟨τ⁻¹, 0, ⟨by positivity, inv_le_one_of_one_le₀ hτ.le⟩, by simp, ?_⟩
    rw [zero_smul, add_zero, Complex.real_smul, he, ofReal_inv, ← mul_assoc,
      inv_mul_cancel₀ (ofReal_ne_zero.2 hτ₀.ne'), one_mul]
  · intro k hk i j h
    rw [zsmul_zero, add_zero, nsmul_eq_mul, zsmul_eq_mul, he, ← mul_assoc] at h
    have hc : (k : ℂ) = (i : ℂ) * τ := mul_right_cancel₀ hd₀ h
    have hr : (k : ℝ) = (i : ℝ) * τ := by exact_mod_cast hc
    have hi : i ≠ 0 := by
      rintro rfl
      simp [Nat.ne_of_gt hk] at hr
    apply hirr.ne_rational k i
    push_cast
    rw [eq_div_iff (by exact_mod_cast hi : (i : ℝ) ≠ 0), mul_comm]
    exact hr.symm

private theorem exists_fourBlockTile {n : ℕ} (hn : 25 ≤ n) :
    let q := Letter.factor n .a
    ∃ v d, FrameTile n (g(q) + 208 * t(q) ^ 4) 0 v 0 d ∧ ‖v‖ ≤ 32 * t(q) ^ 4 := by
  let q := Letter.factor n .a
  let Z := q ^ 4
  let b := blockDisplacement q
  let v := (2 * b * (Z - 1) * (Z ^ 2 + 1)) / Z ^ 4
  let d := (2 * b * Z * (Z - 1)) / Z ^ 4
  have hq : ‖q‖ = 1 := Letter.norm_factor n .a
  have hZ : ‖Z‖ = 1 := by rw [show Z = q ^ 4 from rfl, norm_pow, hq, one_pow]
  have hZ₀ : Z ≠ 0 := norm_ne_zero_iff.1 (hZ ▸ one_ne_zero)
  obtain ⟨τ, hτ₁, hτ₂, hτirr, hτZ⟩ := exists_block_ratio hn
  change (τ : ℂ) = Z + Z⁻¹ at hτZ
  have hZ₁ : Z ≠ 1 := by
    intro he
    apply hτ₂.ne
    exact_mod_cast (show (τ : ℂ) = 2 by norm_num [hτZ, he])
  have hq₂ : q ^ 2 ≠ 1 := by
    intro he
    exact hZ₁ (by rw [show Z = (q ^ 2) ^ 2 by dsimp [Z]; ring, he, one_pow])
  have hq₁ : 1 - q ≠ 0 := by
    intro he
    exact hq₂ (by rw [← sub_eq_zero.1 he, one_pow])
  have hb₀ : b ≠ 0 := mul_ne_zero (sub_ne_zero.2 hq₂) (pow_ne_zero _ hq₁)
  have hd₀ : d ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb₀) hZ₀) (sub_ne_zero.2 hZ₁))
    (pow_ne_zero _ hZ₀)
  have he : v = (τ : ℂ) * d := by
    rw [hτZ]
    dsimp only [v, d]
    field_simp
  have hcenters (cs : List ℂ) (h : ∀ c ∈ cs, c = -1 ∨ c = 1) :
      ∀ c ∈ cs, c ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    simpa only [mem_insert_iff, mem_singleton_iff, leftCenter, rightCenter] using h
  -- These lists are in reverse application order, since `foldr` applies the last block first.
  have hv : FrameShift n (g(q) + 208 * t(q) ^ 4) 0 v := by
    have h := fourBlockShift (n := n) (cs := [1, -1, 1, -1]) (ds := [-1, 1, -1, 1])
      rfl rfl (hcenters _ (by simp)) (hcenters _ (by simp))
    have hh : ([1, -1, 1, -1] : List ℂ).foldr (blockEndpoint q) 0 -
        ([-1, 1, -1, 1] : List ℂ).foldr (blockEndpoint q) 0 =
        2 * b * (Z - 1) * (Z ^ 2 + 1) := by
      simp only [List.foldr_cons, List.foldr_nil, blockEndpoint, b, Z]
      ring
    change FrameShift n (g(q) + 208 * t(q) ^ 4) 0 (_ / Z ^ 4) at h
    rwa [hh] at h
  have hd : FrameShift n (g(q) + 208 * t(q) ^ 4) 0 d := by
    have h := fourBlockShift (n := n) (cs := [-1, 1, -1, -1]) (ds := [-1, -1, 1, -1])
      rfl rfl (hcenters _ (by simp)) (hcenters _ (by simp))
    have hh : ([-1, 1, -1, -1] : List ℂ).foldr (blockEndpoint q) 0 -
        ([-1, -1, 1, -1] : List ℂ).foldr (blockEndpoint q) 0 =
        2 * b * Z * (Z - 1) := by
      simp only [List.foldr_cons, List.foldr_nil, blockEndpoint, b, Z]
      ring
    change FrameShift n (g(q) + 208 * t(q) ^ 4) 0 (_ / Z ^ 4) at h
    rwa [hh] at h
  refine ⟨v, d, frameTile_of_irrational_ratio hτ₁ hτirr hd₀ he hv hd, ?_⟩
  have h₄ : ‖Z - 1‖ ≤ 4 * t(q) := by simpa only [Nat.cast_ofNat] using norm_pow_sub_one_le hq 4
  have hZ₂ : ‖Z ^ 2 + 1‖ ≤ 2 := by
    have h := norm_add_le (Z ^ 2) 1
    rwa [norm_pow, hZ, one_pow, norm_one, one_add_one_eq_two] at h
  rw [show ‖v‖ = 2 * ‖b‖ * ‖Z - 1‖ * ‖Z ^ 2 + 1‖ by
    simp only [v, norm_div, norm_pow, hZ, one_pow, div_one, norm_mul, norm_ofNat]]
  calc
    _ ≤ 2 * (2 * t(q) ^ 3) * (4 * t(q)) * 2 := by
      gcongr
      exact norm_blockDisplacement_le hq
    _ = _ := by ring

/-- The four-block construction makes the orbit of zero infinite at the uniform
upper bound for every order at least twenty-five. -/
theorem infinite_orbit_zero_norm_two_sub_exp_add {n : ℕ} (hn : 25 ≤ n) :
    let r := g(Letter.factor n .a) + 272 * t(Letter.factor n .a) ^ 4
    (orbit n n r r 0).Infinite := by
  obtain ⟨v, d, htile, hv⟩ := exists_fourBlockTile hn
  exact htile.infinite_orbit (by omega) (by
    simp only [norm_zero, add_zero]
    linarith only [hv])

/-- `infinite_orbit_zero_norm_two_sub_exp_add` with the radius written out: with
`q = exp (-2πi / n)`, the orbit of zero is infinite at the radius `‖2 - q‖ + 272 * ‖1 - q‖ ^ 4`. -/
theorem infinite_orbit_zero_upper_bound {n : ℕ} (hn : 25 ≤ n) :
    (orbit n n (‖(2 : ℂ) - Letter.factor n .a‖ + 272 * ‖(1 : ℂ) - Letter.factor n .a‖ ^ 4)
      (‖(2 : ℂ) - Letter.factor n .a‖ + 272 * ‖(1 : ℂ) - Letter.factor n .a‖ ^ 4) 0).Infinite :=
  infinite_orbit_zero_norm_two_sub_exp_add hn

/-- The lens branching bound plus a uniform fourth-order margin bounds the critical radius
from above for all orders at least twenty-five. -/
theorem criticalRadius_le_norm_two_sub_exp_add {n : ℕ} (hn : 25 ≤ n) :
    criticalRadius n ≤ g(Letter.factor n .a) + 272 * t(Letter.factor n .a) ^ 4 :=
  criticalRadius_le (infinite_GG_of_infinite_orbit (infinite_orbit_zero_norm_two_sub_exp_add hn))

/-- The upper bound `‖2 - q‖ + 272 * ‖1 - q‖ ^ 4` is algebraic for a nonzero rotation order,
where `q = exp (-2πi / n)`. -/
theorem isAlgebraic_norm_two_sub_exp_add {n : ℕ} (hn : n ≠ 0) :
    IsAlgebraic ℚ (g(Letter.factor n .a) + 272 * t(Letter.factor n .a) ^ 4) := by
  have hq : IsAlgebraic ℚ (Letter.factor n .a) :=
    isAlgebraic_of_pow_eq_one hn (exp_rotationAngle_pow_self hn)
  have ht : IsAlgebraic ℚ t(Letter.factor n .a) := by
    rw [← dist_eq_norm]
    exact isAlgebraic_dist isAlgebraic_one hq
  exact (isAlgebraic_norm_two_sub_exp n).add ((isAlgebraic_natCast 272).mul (ht.pow 4))

end TDCSG.CriticalRadius
