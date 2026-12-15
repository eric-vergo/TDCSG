/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.OrbitRow
public import TDCSG.Walls.OrbitMeterWindow
import all TDCSG.CriticalRadius.Five.Labels
import all TDCSG.Walls.GoldenPairBasic
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-!
# Exact data for six translates of a fivefold chart

The physical steps, occupation tests and internal crop are certified over
the real embedding of the quadratic integer ring.
-/

@[expose] public section

open Metric Set
open TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Five.GoldenPair TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel
open scoped ComplexConjugate goldenRatio

namespace TDCSG.Walls.AdaptiveReadout

private abbrev Quad := Zsqrtd 5

private noncomputable def value : Quad →+* ℝ := Zsqrtd.toReal (by decide)

private theorem value_pair (a b : ℤ) : value ⟨a, b⟩ = a + b * Real.sqrt 5 := by
  change (a : ℝ) + b * Real.sqrt (((5 : ℤ) : ℝ)) = _
  norm_num

private def nonneg (q : Quad) : Bool :=
  if 0 ≤ q.im then decide (0 ≤ q.re ∨ q.re ^ 2 ≤ 5 * q.im ^ 2)
  else decide (0 ≤ q.re ∧ 5 * q.im ^ 2 ≤ q.re ^ 2)

private theorem nonneg_iff (q : Quad) : nonneg q = true ↔ 0 ≤ value q := by
  obtain ⟨a, b⟩ := q
  rw [value_pair]
  have hsq : ((b : ℝ) * Real.sqrt 5) ^ 2 = 5 * (b : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_comm]
  simp only [nonneg]
  split_ifs with hb <;> rw [decide_eq_true_eq]
  · have h : 0 ≤ (b : ℝ) * Real.sqrt 5 :=
      mul_nonneg (by exact_mod_cast hb) (Real.sqrt_nonneg _)
    by_cases ha : 0 ≤ a
    · exact iff_of_true (Or.inl ha) (add_nonneg (by exact_mod_cast ha) h)
    · rw [or_iff_right ha]
      have h' : (a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
      rw [add_comm, ← neg_le_iff_add_nonneg, ← sq_le_sq₀ (neg_nonneg.mpr h'.le) h, neg_sq, hsq]
      norm_cast
  · have h : (b : ℝ) * Real.sqrt 5 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (lt_of_not_ge hb).le) (Real.sqrt_nonneg _)
    by_cases ha : 0 ≤ a
    · rw [and_iff_right ha, ← neg_le_iff_add_nonneg,
        ← sq_le_sq₀ (neg_nonneg.mpr h) (by exact_mod_cast ha : (0 : ℝ) ≤ a), neg_sq, hsq]
      norm_cast
    · have h' : (a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
      exact iff_of_false (fun g ↦ ha g.1) (by linarith)

private def realPart (a : Label) : Quad :=
  ⟨4 * a 0 - a 1 - a 2 - a 3 - a 4, a 1 + a 4 - a 2 - a 3⟩

private theorem realPart_spec (a : Label) : value (realPart a) = 4 * (proj a).re := by
  rw [realPart, value_pair, proj_apply, Complex.re_sum, Fin.sum_univ_five]
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
    dir_zero, Complex.one_re, show dir 1 = zeta by simp [dir], show dir 2 = zeta ^ 2 from rfl,
    show dir 3 = zeta ^ 3 from rfl, show dir 4 = zeta ^ 4 from rfl,
    re_zeta, re_zeta_sq, re_zeta_pow_three, re_zeta_pow_four, Real.goldenRatio]
  push_cast
  ring

private theorem proj_reflect (a : Label) : proj (fun i ↦ a (-i)) = conj (proj a) := by
    rw [proj_apply, proj_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.neg (Fin 5)) _ _ fun j ↦ ?_
    have he : conj (dir (-j)) = dir j := by simpa using dir_mul_conj_dir (-j) 0
    simp [he]

private def physicalSq (a : Label) : Quad := realPart (convolution a fun i ↦ a (-i))

private theorem physicalSq_spec (a : Label) : value (physicalSq a) = 4 * ‖proj a‖ ^ 2 := by
  rw [physicalSq, realPart_spec, proj_convolution, proj_reflect, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]


private def internalSq (a : Label) : Quad :=
  ((10 * ∑ j, a j ^ 2 : ℤ) : Quad) - physicalSq a

private theorem internalSq_spec {a : Label} (ha : weight a = 0) :
    value (internalSq a) = 4 * ‖internal a‖ ^ 2 := by
  have hv := parseval_five a
  rw [ha, Int.cast_zero] at hv
  rw [internalSq, map_sub, map_intCast, physicalSq_spec]
  push_cast
  linarith

/-- The radius of the two closed disks in the experiment. -/
noncomputable def radius : ℝ := Real.sqrt (17 / 2)

theorem necklaceRadius_le_radius : necklaceRadius 5 ≤ radius := by
  rw [radius, necklaceRadius_five]
  have hlo : 2 ≤ Real.sqrt 5 := by norm_num [Real.le_sqrt]
  have hhi : Real.sqrt 5 ≤ 4 := by norm_num [Real.sqrt_le_iff]
  rw [Real.le_sqrt (by positivity) (by norm_num), mul_pow, Real.sq_sqrt (by linarith)]
  linarith

/-- The translation multiples in physical order. -/
def multipliers : Fin 6 → ℤ := ![-2, 0, 2, 4, 5, 6]

/-- The common translation label. -/
def step : Label := ![-16, 13, -5, -5, 13]

/-- The label translating the zero-seed chart to input `i`. -/
def translationLabel (i : Fin 6) : Label := multipliers i • step

theorem weight_translationLabel (i : Fin 6) : weight (translationLabel i) = 0 := by
  rw [translationLabel, map_zsmul, show weight step = 0 by decide +kernel, smul_zero]

/-- The horizontal physical offsets corresponding to the internal translations. -/
noncomputable def offset (i : Fin 6) : ℝ := (multipliers i : ℝ) * (18 * Real.sqrt 5 - 40)

private theorem step_bounds : 0 < 18 * Real.sqrt 5 - 40 ∧ 18 * Real.sqrt 5 - 40 < 1 / 4 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  constructor <;> nlinarith

theorem strictMono_offset : StrictMono offset := by
  have hm : ∀ i j, i < j → multipliers i < multipliers j := by decide +kernel
  exact fun i j hij ↦ mul_lt_mul_of_pos_right (by exact_mod_cast hm i j hij) step_bounds.1

theorem offset_span (i j : Fin 6) : offset i - offset j < 2 := by
  have hm : ∀ i j, multipliers i - multipliers j ≤ 8 := by decide +kernel
  rw [offset, offset, ← sub_mul]
  apply (mul_le_mul_of_nonneg_right
    (show (multipliers i : ℝ) - multipliers j ≤ 8 by exact_mod_cast hm i j)
    step_bounds.1.le).trans_lt
  linarith [step_bounds.2]

/-- The doubled physical projection of each translating label is horizontal. -/
theorem physical_translationLabel (i : Fin 6) : 2 * proj (translationLabel i) = (offset i : ℂ) := by
  have hstep : 2 * proj step = ((18 * Real.sqrt 5 - 40 : ℝ) : ℂ) := by
    have hc : proj step = conj (proj step) := by
      rw [← proj_reflect, show (fun j ↦ step (-j)) = step by
        ext j
        exact (show ∀ k : Fin 5, step (-k) = step k by decide +kernel) j]
    have hs := realPart_spec step
    rw [show realPart step = ⟨-80, 36⟩ by decide +kernel, value_pair] at hs
    norm_num at hs
    apply Complex.ext
    · simp
      linarith
    · have hi := congrArg Complex.im hc
      simp at hi ⊢
      linarith
  rw [translationLabel, map_zsmul, zsmul_eq_mul, mul_left_comm, hstep]
  simp [offset]

/-- Input `i` presents chart zero of the same zero-seed orbit, translated in the internal plane. -/
noncomputable def observation (i : Fin 6) : Set ℂ :=
  (fun u ↦ u + internal (translationLabel i)) '' sample 0 0 radius

theorem observation_eq_row (i : Fin 6) : observation i = row radius (offset i) := by
  have hr := criticalRadius_five_lt_necklaceRadius.trans_le necklaceRadius_le_radius
  rw [observation, sample_eq_row hr (zero_mem_closedSublevel hr.le) _,
    translate_row _ _ (weight_translationLabel i), physical_translationLabel]
  simp

theorem infinite_zero_orbit : (orbit 5 5 radius radius 0).Infinite := by
  have hr := criticalRadius_five_lt_necklaceRadius.le.trans necklaceRadius_le_radius
  exact (infinite_orbit_iff_seedThreshold_le five_radii).mpr (zero_mem_closedSublevel hr)

/-- The six distinct physical offsets give six distinct full internal sets. -/
theorem observation_injective : Function.Injective observation := by
  intro i j he
  have hr := criticalRadius_five_lt_necklaceRadius.trans_le necklaceRadius_le_radius
  rw [observation_eq_row, observation_eq_row] at he
  have h := (eq_of_row_eq hr hr he).2
  exact strictMono_offset.injective (Complex.ofReal_injective h)

/-- A, B, and C in query order. -/
def probeLabel : Fin 3 → Label :=
  ![![1, -1, 2, -2, 0], ![-2, 4, -3, 1, 0], ![-1, 1, 1, -3, 2]]

theorem weight_probeLabel (j : Fin 3) : weight (probeLabel j) = 0 :=
  (show ∀ k, weight (probeLabel k) = 0 by decide +kernel) j

/-- The three sites queried by the adaptive protocol. -/
noncomputable def probe (j : Fin 3) : ℂ := internal (probeLabel j)

private def unionTest (a : Label) : Bool :=
  nonneg (30 - 4 * physicalSq a + 4 * realPart a) ||
    nonneg (30 - 4 * physicalSq a - 4 * realPart a)

private theorem unionTest_iff (a : Label) :
    unionTest a = true ↔ 2 * proj a ∈ closedUnion radius := by
  simp only [unionTest, Bool.or_eq_true, nonneg_iff, map_sub, map_add, map_mul, map_ofNat,
    realPart_spec, physicalSq_spec, closedUnion, diskUnion, mem_union, leftDisk, rightDisk,
    mem_closedBall, dist_eq_norm, leftCenter, rightCenter, radius,
    Real.le_sqrt (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 17 / 2), Complex.sq_norm]
  norm_num [Complex.normSq_apply]
  exact or_comm.trans (or_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith))

/-- Compute the occupation of a weight-zero label in the translated chart. -/
@[no_expose] def occupies (i : Fin 6) (a : Label) : Bool := unionTest (a - translationLabel i)

theorem occupies_iff {a : Label} (ha : weight a = 0) (i : Fin 6) :
    occupies i a = true ↔ internal a ∈ observation i := by
  have hr := criticalRadius_five_lt_necklaceRadius.le.trans necklaceRadius_le_radius
  rw [occupies, unionTest_iff, observation_eq_row, internal_mem_row_iff ha,
    ← physical_translationLabel, map_sub, mul_sub,
    (closedSublevel_eq_closedUnion_iff hr).mpr necklaceRadius_le_radius]

/-- Test occupation in the closed internal disk of radius nine. -/
@[no_expose] def inCrop (i : Fin 6) (a : Label) : Bool :=
  occupies i a && nonneg (324 - internalSq a)

theorem inCrop_iff {a : Label} (ha : weight a = 0) (i : Fin 6) :
    inCrop i a = true ↔ internal a ∈ observation i ∧ ‖internal a‖ ≤ 9 := by
  simp only [inCrop, Bool.and_eq_true, occupies_iff ha, nonneg_iff, map_sub, map_ofNat,
    internalSq_spec ha]
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 9)]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

/-- Every weight-zero label in the radius-nine crop lies in the integer box
`[-5,5]^5`. The weight condition then determines the fifth coordinate. -/
theorem abs_le_five_of_mem_crop {i : Fin 6} {a : Label} (ha : weight a = 0)
    (ho : internal a ∈ observation i) (hi : ‖internal a‖ ≤ 9) (j : Fin 5) : |a j| ≤ 5 := by
  have habs : ∀ k, |multipliers k| ≤ 6 := by decide +kernel
  have hoffset : |offset i| ≤ 3 / 2 := by
    rw [offset, abs_mul, abs_of_pos step_bounds.1]
    apply (mul_le_mul_of_nonneg_right (show |(multipliers i : ℝ)| ≤ 6 by
      exact_mod_cast habs i) step_bounds.1.le).trans
    linarith [step_bounds.2]
  have hr : radius ≤ 3 := by
    rw [radius, Real.sqrt_le_iff]
    norm_num
  rw [observation_eq_row, internal_mem_row_iff ha] at ho
  have hnorm : ‖2 * proj a - (offset i : ℂ)‖ ≤ radius + 1 := norm_le_add_one ho
  have hp : ‖proj a‖ ≤ 11 / 4 := by
    have h := norm_add_le (2 * proj a - (offset i : ℂ)) (offset i : ℂ)
    rw [sub_add_cancel, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs] at h
    linarith
  have hsum := parseval_five a
  rw [ha, Int.cast_zero] at hsum
  have hentry : (a j : ℝ) ^ 2 ≤ ∑ k, (a k : ℝ) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (a k : ℝ)) (Finset.mem_univ j)
  have hlt : |(a j : ℝ)| < 6 := by
    by_contra! h
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hp 2, pow_le_pow_left₀ (norm_nonneg _) hi 2,
      pow_le_pow_left₀ (show (0 : ℝ) ≤ 6 by norm_num) h 2, sq_abs (a j : ℝ)]
  have : |a j| < 6 := by exact_mod_cast hlt
  omega

/-- The three query sites lie strictly inside the radius-nine internal crop. -/
theorem norm_probe_lt_nine (j : Fin 3) : ‖probe j‖ < 9 := by
  have h : ∀ k, nonneg (323 - internalSq (probeLabel k)) = true := by decide +kernel
  have hj := (nonneg_iff _).mp (h j)
  rw [map_sub, map_ofNat, internalSq_spec (weight_probeLabel j)] at hj
  rw [probe, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 9)]
  linarith

/-- The probe answers computed by exact arithmetic. -/
def probeAnswer (j : Fin 3) (i : Fin 6) : Bool := occupies i (probeLabel j)

theorem probeAnswer_iff (j : Fin 3) (i : Fin 6) :
    probeAnswer j i = true ↔ probe j ∈ observation i :=
  occupies_iff (weight_probeLabel j) i

/-- The response to each probe, in order of the six inputs. -/
def answerTable : Fin 3 → Fin 6 → Bool :=
  ![![false, true, true, true, false, false], ![false, false, true, false, false, false],
    ![false, false, false, false, false, true]]

set_option maxHeartbeats 800000 in
-- Kernel reduction checks all eighteen entries in the quadratic integer ring.
theorem probeAnswer_eq_table (j : Fin 3) (i : Fin 6) :
    probeAnswer j i = answerTable j i :=
  (show ∀ k l, probeAnswer k l = answerTable k l by decide +kernel) j i

end TDCSG.Walls.AdaptiveReadout
