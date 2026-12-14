/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.GoldenFrame
public import TDCSG.Walls.StarCode
import TDCSG.Walls.GoldenIsotropyBasic

/-!
# Representatives for the exceptional affine orbits at order ten
-/

@[expose] public section

open scoped Real goldenRatio

namespace TDCSG.Supercritical.GoldenIsotropy

open GoldenBridge Five Five.Label

/-- One representative for each exceptional orbit, grouped by stabilizer order. -/
noncomputable def seed : Fin 6 → ℂ :=
  ![((√5 : ℝ) : ℂ) - 2, 0, 2 - φ, φ - 1, (η - 1) / (η + 1), 3 * ((η - 1) / (η + 1))]

/-- Integer labels for the four seeds with a half-turn return, relative to the right centre. -/
def halfLabel : Fin 4 → Label :=
  ![(basis 1 + basis 4 - basis 0) + (basis 1 + basis 4 - basis 0),
    -basis 0, -(basis 1 + basis 4), basis 1 + basis 4 - basis 0]

/-- Integer labels for the last two seeds after multiplying by (1 + η)/2. -/
def fifthLabel : Fin 2 → Label := ![-basis 0, -basis 3 - (basis 0 + basis 0)]

private theorem mem_overlap_of_norm_bounds {r : ℝ} {z : ℂ}
    (h₁ : ‖z + 1‖ ≤ r) (h₂ : ‖z - 1‖ ≤ r) : z ∈ overlap r := by
  simpa only [overlap, Set.mem_inter_iff, leftDisk, rightDisk, Metric.mem_closedBall,
    dist_eq_norm, leftCenter, rightCenter, sub_neg_eq_add] using And.intro h₁ h₂

private theorem real_mem_overlap {r x : ℝ} (hr : φ ≤ r) (hx : 0 ≤ x) (hx' : x ≤ φ - 1) :
    (x : ℂ) ∈ overlap r := by
  apply mem_overlap_of_norm_bounds
  · rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    linarith
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.one_lt_goldenRatio]

private theorem sq_norm_real_mul_η_sub (a b : ℝ) :
    ‖(a : ℂ) * η - (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 - a * b * φ := by
  have hη : η.re ^ 2 + η.im ^ 2 = 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_η, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination a ^ 2 * hη - 2 * a * b * re_η

private theorem fraction_mem_overlap {r : ℝ} (hr : 41 / 25 ≤ r) :
    let p := (η - 1) / (η + 1)
    p ∈ overlap r ∧ 3 * p ∈ overlap r := by
  let p := (η - 1) / (η + 1)
  change p ∈ overlap r ∧ 3 * p ∈ overlap r
  have hφ : (8 / 5 : ℝ) ≤ φ := by
    rw [Real.goldenRatio]
    linarith only [TenCover.sqrt_five_bounds.1]
  have hden : ‖η + 1‖ ^ 2 = 2 + φ := by
    convert sq_norm_real_mul_η_sub 1 (-1) using 1 <;> norm_num
  have hne : η + 1 ≠ 0 := by simpa only [add_comm η 1] using one_add_ne_zero
  have hshift (a b : ℝ)
      (h : (a - b) ^ 2 + (a + b) ^ 2 - (a - b) * (a + b) * φ ≤ (41 / 25) ^ 2 * (2 + φ)) :
      ‖(a : ℂ) * p - (b : ℂ)‖ ≤ r := by
    have hq : (a : ℂ) * p - (b : ℂ) =
        (((a - b : ℝ) : ℂ) * η - ((a + b : ℝ) : ℂ)) / (η + 1) := by
      dsimp only [p]
      push_cast
      field_simp
      ring
    refine ((sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 41 / 25)).mp ?_).trans hr
    rw [hq, norm_div, div_pow, hden, sq_norm_real_mul_η_sub, div_le_iff₀ (by linarith)]
    exact h
  refine ⟨mem_overlap_of_norm_bounds ?_ ?_, mem_overlap_of_norm_bounds ?_ ?_⟩
  · simpa using hshift 1 (-1) (by norm_num; linarith only [hφ])
  · simpa using hshift 1 1 (by norm_num; linarith only [hφ])
  · simpa using hshift 3 (-1) (by norm_num; linarith only [hφ])
  · simpa using hshift 3 1 (by norm_num; linarith only [hφ])

/-- The six representatives lie in the active core from the closed overlap threshold onward. -/
theorem seed_mem_activeCore {r : ℝ} (hr : overlapSuperRadius 10 10 ≤ r) (i : Fin 6) :
    seed i ∈ activeCore 10 10 r := by
  have hr' : 41 / 25 ≤ r := by
    calc
      41 / 25 = (1.64 : ℝ) := by norm_num
      _ ≤ TenCover.radius := TenCover.radius_bounds.1.le
      _ ≤ r := by simpa only [TenCover.radius, overlapSuperRadius_ten] using hr
  have hφ : φ ≤ r := by
    apply le_trans _ hr'
    rw [Real.goldenRatio]
    linarith only [TenCover.sqrt_five_bounds.2]
  have hs := fraction_mem_overlap hr'
  apply overlap_subset_activeCore
  fin_cases i
  · change ((√5 : ℝ) : ℂ) - 2 ∈ overlap r
    simpa only [Complex.ofReal_sub, Complex.ofReal_ofNat] using
      real_mem_overlap hφ (by linarith only [TenCover.sqrt_five_bounds.1] : 0 ≤ √5 - 2)
        (by rw [Real.goldenRatio]; linarith only [TenCover.sqrt_five_bounds.2])
  · change (0 : ℂ) ∈ overlap r
    simpa only [Complex.ofReal_zero] using
      real_mem_overlap hφ (le_refl 0) (sub_nonneg.mpr Real.one_lt_goldenRatio.le)
  · change 2 - (φ : ℂ) ∈ overlap r
    simpa only [Complex.ofReal_sub, Complex.ofReal_ofNat] using
      real_mem_overlap hφ (sub_nonneg.mpr Real.goldenRatio_lt_two.le)
        (by rw [Real.goldenRatio]; linarith only [TenCover.sqrt_five_bounds.1])
  · change (φ : ℂ) - 1 ∈ overlap r
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      real_mem_overlap hφ (sub_nonneg.mpr Real.one_lt_goldenRatio.le) le_rfl
  · exact hs.1
  · exact hs.2

/-- The first four right-centre offsets have integral fifth-root labels. -/
theorem seed_sub_one_half (i : Fin 4) :
    seed (i.castLE (by decide)) - 1 = proj (halfLabel i) := by
  have hs : ((√5 : ℝ) : ℂ) = 2 * (φ : ℂ) - 1 := by
    rw [Real.goldenRatio]
    push_cast
    ring
  fin_cases i <;> norm_num [seed, halfLabel, Fin.castLE, dir]
  · linear_combination hs - 2 * zeta_add_zeta_pow_four
  · linear_combination zeta_add_zeta_pow_four - hs / 2
  · linear_combination hs / 2 - zeta_add_zeta_pow_four

/-- For the remaining offsets, multiplying by `1 + η` gives twice an integral label. -/
theorem seed_sub_one_fifth (i : Fin 2) :
    (1 + η) * (seed (i.natAdd 4) - 1) = 2 * proj (fifthLabel i) := by
  have hne : η + 1 ≠ 0 := by simpa only [add_comm η 1] using one_add_ne_zero
  have hη : η = -zeta ^ 3 := Ten.exp_two_pi_I_div_ten
  fin_cases i <;> norm_num [seed, fifthLabel, Fin.natAdd, dir] <;> field_simp
  · ring
  · linear_combination (2 * η + 2) * hη

end TDCSG.Supercritical.GoldenIsotropy
