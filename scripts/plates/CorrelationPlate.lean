/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-!
# Tip frequencies and two-site area readings

Run with `--plate` to draw the paired plates and `--check` to replay their finite
tests and compare both SVGs byte for byte.
-/

open Filter MeasureTheory Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Supercritical TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel TDCSG.Walls.PatchFrequency
open TDCSG.Physics.LensProjector TDCSG.Five.GoldenPair
open scoped ComplexConjugate goldenRatio

namespace CorrelationPlate

private theorem necklace_le_four : necklaceRadius 5 ≤ 4 := by
  rw [necklaceRadius_five]
  have h : Real.sqrt (4 - Real.sqrt 5) ≤ 2 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.sqrt_nonneg 5]⟩)
  linarith

private theorem closed_window {r : ℝ} (hr : 4 ≤ r) : closedSublevel r = closedUnion r :=
  (closedSublevel_eq_closedUnion_iff (critical_lt_four.le.trans hr)).mpr (necklace_le_four.trans hr)

private theorem strict_window {r : ℝ} (hr : 4 ≤ r) : strictSublevelClosure r = closedUnion r :=
  (strictSublevelClosure_eq_closedUnion_iff (critical_lt_four.trans_le hr)).mpr
    (necklace_le_four.trans hr)

private theorem facing {r p : ℝ} (hr : r < p) :
    {x : ℂ | x - (p : ℂ) ∈ closedUnion r ∧ x + (p : ℂ) ∈ closedUnion r} =
      closedBall (((p - 1 : ℝ) : ℂ)) r ∩ closedBall (((1 - p : ℝ) : ℂ)) r := by
  ext x
  simp only [mem_ofPred_eq, closedUnion, diskUnion, mem_union, leftDisk, rightDisk, leftCenter,
    rightCenter, mem_inter_iff, mem_closedBall, dist_eq_norm, Complex.ofReal_sub, Complex.ofReal_one,
    show x - (p : ℂ) - -1 = x - ((p : ℂ) - 1) by ring,
    show x - (p : ℂ) - 1 = x - ((p : ℂ) + 1) by ring,
    show x + (p : ℂ) - -1 = x - (-1 - (p : ℂ)) by ring,
    show x + (p : ℂ) - 1 = x - (1 - (p : ℂ)) by ring]
  have sep (a b : ℝ) (hab : 2 * r < a - b)
      (ha : ‖x - (a : ℂ)‖ ≤ r) (hb : ‖x - (b : ℂ)‖ ≤ r) : False := by
    have h := norm_sub_le_norm_sub_add_norm_sub (a : ℂ) x (b : ℂ)
    rw [norm_sub_rev (a : ℂ) x, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    linarith [le_abs_self (a - b)]
  constructor
  · rintro ⟨hl | hl, hr' | hr'⟩
    · exact (sep (p - 1) (-1 - p) (by linarith) (by simpa using hl) (by simpa using hr')).elim
    · exact ⟨hl, hr'⟩
    · exact (sep (p + 1) (-1 - p) (by linarith) (by simpa using hl) (by simpa using hr')).elim
    · exact (sep (p + 1) (1 - p) (by linarith) (by simpa using hl) (by simpa using hr')).elim
  · exact fun h ↦ ⟨Or.inl h.1, Or.inr h.2⟩

/-- The full physical acceptance body for the ordered tip marker. -/
theorem marker_body {r : ℝ} (h₁ : 4 ≤ r) (h₂ : r < 5) :
    body r marker = closedBall (1 : ℂ) r ∩ closedBall 9 r := by
  ext x
  have he : x ∈ body r marker ↔ x ∈ closedUnion r ∧ x - 10 ∈ closedUnion r := by
    unfold body marker
    rw [mem_ofPred_eq, forall_mem_insert, forall_mem_singleton, map_zero, map_neg, proj_cosetOffset]
    rw [mul_zero, add_zero, show x + 2 * -5 = x - 10 by ring]
    change (_ ∈ closedSublevel r ∧ _ ∈ closedSublevel r) ↔ _
    rw [closed_window h₁]
  rw [he]
  have hface := Set.ext_iff.mp (facing h₂) (x - 5)
  simp only [mem_ofPred_eq, mem_inter_iff, mem_closedBall, dist_eq_norm, Complex.ofReal_ofNat,
    show (((5 - 1 : ℝ) : ℂ)) = 4 by norm_num,
    show (((1 - 5 : ℝ) : ℂ)) = -4 by norm_num, sub_neg_eq_add, sub_add_cancel,
    show x - 5 - 5 = x - 10 by ring,
    show x - 5 - 4 = x - 9 by ring, show x - 5 + 4 = x - 1 by ring] at hface ⊢
  exact and_comm.trans (hface.trans and_comm)

/-- One occurrence identifies a nonrepetitive radius-four chart. -/
theorem marker_detects {x : ℂ} (hx : seedThreshold 5 x ≤ 4) (i : Fin 5) :
    (labelOccurrences marker (sample x i 4)).Nonempty ↔ ¬ IsRepetitive (sample x i 4) := by
  rw [TDCSG.Walls.StarModel.Four.not_repetitive_iff_pair hx]
  simp only [Set.Nonempty, mem_marker_occurrences]

/-- Every eligible chart at radius four tests for the same physical orbit. -/
theorem marker_orbit {x : ℂ} (hx : seedThreshold 5 x ≤ 4) (i : Fin 5) :
    (labelOccurrences marker (sample x i 4)).Nonempty ↔ orbit 5 5 4 4 x = orbit 5 5 4 4 5 :=
  (marker_detects hx i).trans (TDCSG.Walls.StarModel.Four.not_repetitive_iff_orbit hx i)

/-- The hit at zero has zero limiting frequency, which turns positive under any enlargement. -/
theorem marker_transition :
    labelOccurrences marker (sample 5 0 4) = {0} ∧ frequency 4 marker = 0 ∧
      ∀ s > 4, 0 < frequency s marker :=
  ⟨marker_occurrences_four, marker_frequency_four, fun _ ↦ marker_frequency_pos⟩

/-- The radius-four limit is independent of the eligible seed and crop centre. -/
theorem marker_zero_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ x, seedThreshold 5 x ≤ 4 → ∀ i z,
      |rate (sample x i 4) marker z H| < ε := by
  simpa only [marker_frequency_four, sub_zero] using
    uniform_patch_frequency critical_lt_four marker_finite zero_mem_marker weight_marker hε

/-- Above four the empirical marker fraction eventually exceeds half its positive limit
in every eligible chart, uniformly over crop centres. -/
theorem marker_positive_uniform {r : ℝ} (hr : 4 < r) :
    ∀ᶠ H : ℝ in atTop, ∀ x, seedThreshold 5 x ≤ r → ∀ i z,
      frequency r marker / 2 < rate (sample x i r) marker z H := by
  filter_upwards [uniform_patch_frequency (critical_lt_four.trans hr) marker_finite
    zero_mem_marker weight_marker (half_pos (marker_frequency_pos hr))] with H hH x hx i z
  linarith [(abs_lt.mp (hH x hx i z)).1]

/-- Two weight-zero chords with different physical and internal separations. -/
def nearLabel : Label := ![-2, 4, -3, -3, 4]

def farLabel : Label := ![-14, 14, -7, -7, 14]

noncomputable def near : ℝ := (-5 + 7 * Real.sqrt 5) / 2

noncomputable def far : ℝ := (-35 + 21 * Real.sqrt 5) / 2

private theorem re_dir_sum₁ : dir 1 + dir 4 = ((2 * (zeta : ℂ).re : ℝ) : ℂ) := by
  have hc : dir 4 = conj (dir 1) := by simpa [show (-(1 : Fin 5)) = 4 by decide] using (dir_mul_conj_dir (1 : Fin 5) 0).symm
  rw [hc, show dir 1 = zeta by simp [dir], Complex.add_conj]

private theorem re_dir_sum₂ : dir 2 + dir 3 = ((2 * (zeta ^ 2 : ℂ).re : ℝ) : ℂ) := by
  have hc : dir 3 = conj (dir 2) := by simpa [show (-(2 : Fin 5)) = 3 by decide] using (dir_mul_conj_dir (2 : Fin 5) 0).symm
  rw [hc, show dir 2 = zeta ^ 2 from rfl, Complex.add_conj]

private theorem symmetric_projection (u v w : ℤ) :
    proj (![u, v, w, w, v] : Label) = (((u + v * (Real.sqrt 5 - 1) / 2 -
      w * (Real.sqrt 5 + 1) / 2 : ℝ)) : ℂ) ∧
    internal (![u, v, w, w, v] : Label) = (((u + w * (Real.sqrt 5 - 1) / 2 -
      v * (Real.sqrt 5 + 1) / 2 : ℝ)) : ℂ) := by
  constructor
  · rw [proj_apply, Fin.sum_univ_five]
    change (u : ℂ) * dir 0 + v * dir 1 + w * dir 2 + w * dir 3 + v * dir 4 = _
    rw [dir_zero, mul_one]
    rw [show (u : ℂ) + v * dir 1 + w * dir 2 + w * dir 3 + v * dir 4 =
      u + v * (dir 1 + dir 4) + w * (dir 2 + dir 3) by ring, re_dir_sum₁, re_dir_sum₂,
      re_zeta, re_zeta_sq, Real.goldenRatio]
    push_cast
    ring
  · change (∑ j, ((![u, v, w, w, v] : Label) j : ℂ) * dir j ^ 2) = _
    simp_rw [sq (dir _), ← dir_add]
    rw [Fin.sum_univ_five]
    norm_num [show (3 + 3 : Fin 5) = 1 by decide, show (4 + 4 : Fin 5) = 3 by decide,
      show (2 + 2 : Fin 5) = 4 by decide, show (1 + 1 : Fin 5) = 2 by decide, dir_zero]
    rw [show (u : ℂ) + v * dir 2 + w * dir 4 + w * dir 1 + v * dir 3 =
      u + w * (dir 1 + dir 4) + v * (dir 2 + dir 3) by ring, re_dir_sum₁, re_dir_sum₂,
      re_zeta, re_zeta_sq, Real.goldenRatio]
    push_cast
    ring

/-- Exact coordinates for both checked chords. The translations between physical sites are double
the physical projections. -/
theorem chords :
    weight nearLabel = 0 ∧ weight farLabel = 0 ∧
    proj nearLabel = (near : ℂ) ∧ proj farLabel = (far : ℂ) ∧
    internal nearLabel = (((-5 - 7 * Real.sqrt 5) / 2 : ℝ) : ℂ) ∧
    internal farLabel = (((-35 - 21 * Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  obtain ⟨hn, hni⟩ := symmetric_projection (-2) 4 (-3)
  obtain ⟨hf, hfi⟩ := symmetric_projection (-14) 14 (-7)
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [nearLabel, hn, near, Complex.ofReal_inj]
    norm_num
    ring
  · rw [farLabel, hf, far, Complex.ofReal_inj]
    norm_num
    ring
  · rw [nearLabel, hni, Complex.ofReal_inj]
    norm_num
    ring
  · rw [farLabel, hfi, Complex.ofReal_inj]
    norm_num
    ring

theorem chord_bounds : 5 < near ∧ near < far ∧ 59 / 10 < far ∧ far < 6 := by
  have hl : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hu : Real.sqrt 5 < 2237 / 1000 := by
    rw [Real.sqrt_lt (by norm_num)] <;> norm_num
  dsimp [near, far]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Each two-site mask is the lens between its two facing disks. -/
theorem lens_disks {p r : ℝ} (hr : 4 ≤ r) (hp : r < p) :
    lens r (p : ℂ) =
      closedBall (((p - 1 : ℝ) : ℂ)) r ∩ closedBall (((1 - p : ℝ) : ℂ)) r := by
  simpa only [lens, strict_window hr] using facing hp

private theorem lens_norm_iff {p : ℝ} (hp : 5 < p) (x : ℂ) :
    x ∈ lens 5 (p : ℂ) ↔ ‖x‖ ^ 2 + (p - 1) ^ 2 + 2 * (p - 1) * |x.re| ≤ 25 := by
  rw [lens_disks (by norm_num : (4 : ℝ) ≤ 5) hp, mem_inter_iff, mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5),
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero]
  by_cases h : 0 ≤ x.re
  · rw [abs_of_nonneg h]
    constructor
    · rintro ⟨_, hy⟩
      nlinarith
    · intro hx
      exact ⟨by nlinarith [mul_nonneg (show 0 ≤ p - 1 by linarith) h], by nlinarith⟩
  · rw [abs_of_nonpos (le_of_not_ge h)]
    constructor
    · rintro ⟨hx, _⟩
      nlinarith
    · intro hx
      exact ⟨by nlinarith,
        by nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ p - 1 by linarith) (le_of_not_ge h)]⟩

/-- Moving toward the longest physical chord narrows the positive-area lens.
The smaller sector has an empty lens. -/
theorem lens_shrinks {p q : ℝ} (hp : 5 < p) (hpq : p ≤ q) (hq : q < 6) :
    lens 4 (q : ℂ) = ∅ ∧ lens 5 (q : ℂ) ⊆ lens 5 (p : ℂ) ∧
    0 < volume (lens 5 (q : ℂ)) ∧
    lens 5 (q : ℂ) ⊆ closedBall 0 (Real.sqrt (25 - (q - 1) ^ 2)) := by
  have hq₀ := hp.trans_le hpq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lens_disks le_rfl (by linarith : 4 < q)]
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx, hy⟩
    have h := norm_sub_le_norm_sub_add_norm_sub (((q - 1 : ℝ) : ℂ)) x (((1 - q : ℝ) : ℂ))
    rw [norm_sub_rev (((q - 1 : ℝ) : ℂ)) x, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h
    simp only [mem_closedBall, dist_eq_norm] at hx hy
    linarith [le_abs_self (q - 1 - (1 - q))]
  · intro x hx
    rw [lens_norm_iff hq₀] at hx
    rw [lens_norm_iff hp]
    nlinarith [pow_le_pow_left₀ (show 0 ≤ p - 1 by linarith)
      (show p - 1 ≤ q - 1 by linarith) 2,
      mul_le_mul_of_nonneg_right hpq (abs_nonneg x.re)]
  · have hq₁ : 0 < 6 - q := by linarith
    apply (isOpen_ball.measure_pos volume ⟨(0 : ℂ), mem_ball_self hq₁⟩).trans_le
    apply measure_mono
    rw [lens_disks (by norm_num : (4 : ℝ) ≤ 5) hq₀]
    intro x hx
    have hnorm : ‖x‖ < 6 - q := by simpa using hx
    constructor
    · rw [mem_closedBall, dist_eq_norm]
      have h := norm_sub_le x (((q - 1 : ℝ) : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ q - 1)] at h
      linarith
    · rw [mem_closedBall, dist_eq_norm]
      have h := norm_sub_le x (((1 - q : ℝ) : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : 1 - q ≤ 0)] at h
      linarith
  · intro x hx
    rw [lens_norm_iff hq₀] at hx
    rw [mem_closedBall_zero_iff]
    apply Real.le_sqrt_of_sq_le
    have h := mul_nonneg (show 0 ≤ q - 1 by linarith) (abs_nonneg x.re)
    nlinarith

/-- Only the radius-five sector contributes for the illustrated larger separation. -/
theorem far_reading (f : Bool → ℂ → ℝ) :
    read (TDCSG.Physics.DiffuseWindow.pair 4 5) f (-(far : ℂ)) (far : ℂ) =
      ∫ x in lens 5 (far : ℂ), f true (-x) := by
  obtain ⟨hn, hnf, _, hf⟩ := chord_bounds
  have he := (lens_shrinks hn hnf.le hf).1
  have h (i : Bool) : criticalRadius 5 < TDCSG.Physics.DiffuseWindow.pair 4 5 i := by
    cases i
    · exact critical_lt_four
    · exact critical_lt_four.trans (show (4 : ℝ) < 5 by norm_num)
  simpa [Fintype.sum_bool, TDCSG.Physics.DiffuseWindow.pair, he] using read_lens h f 0 (far : ℂ)

noncomputable def areaBranch (k i : Bool) (x : ℂ) : ℝ :=
  if i = k then (closedBall (0 : ℂ) 3).indicator (fun _ ↦ (9 * Real.pi)⁻¹) x else 0

theorem area_branch_mass (k : Bool) : (∫ x, areaBranch k k x) = 1 := by
  simp only [areaBranch, ite_true]
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
    volumeReal_closedBall _ (by norm_num)]
  rw [show (3 : ℝ) ^ 2 * Real.pi = 9 * Real.pi by ring]
  exact mul_inv_cancel₀ (by positivity)

private theorem far_lens_small : lens 5 (far : ℂ) ⊆ closedBall 0 1 := by
  obtain ⟨hn, hnf, hlf, hf⟩ := chord_bounds
  refine (lens_shrinks hn hnf.le hf).2.2.2.trans ?_
  apply closedBall_subset_closedBall
  apply (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
  nlinarith [sq_nonneg (far - 59 / 10)]

/-- A normalized, uniform area state in the selected sector gives a hit of strictly positive
probability at most one ninth. The other state lives in the smaller sector and gives zero. -/
theorem far_hit :
    read (TDCSG.Physics.DiffuseWindow.pair 4 5) (areaBranch false) (-(far : ℂ)) (far : ℂ) = 0 ∧
    0 < read (TDCSG.Physics.DiffuseWindow.pair 4 5) (areaBranch true) (-(far : ℂ)) (far : ℂ) ∧
    read (TDCSG.Physics.DiffuseWindow.pair 4 5) (areaBranch true) (-(far : ℂ)) (far : ℂ) ≤ 1 / 9 := by
  have he : (∫ x in lens 5 (far : ℂ), areaBranch true true (-x)) =
      volume.real (lens 5 (far : ℂ)) * (9 * Real.pi)⁻¹ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_congr_fun (compact_lens 5 _).measurableSet fun x hx ↦ ?_
    have hball : -x ∈ closedBall (0 : ℂ) 3 := by
      rw [mem_closedBall_zero_iff, norm_neg]
      exact (mem_closedBall_zero_iff.mp (far_lens_small hx)).trans (by norm_num)
    simp [areaBranch, hball]
  simp only [far_reading, show areaBranch false true = 0 by funext x; simp [areaBranch],
    Pi.zero_apply, integral_zero, he, true_and]
  obtain ⟨hn, hnf, _, hf⟩ := chord_bounds
  have hv := (lens_shrinks hn hnf.le hf).2.2.1
  have hvol : 0 < volume.real (lens 5 (far : ℂ)) :=
    ENNReal.toReal_pos hv.ne' (compact_lens 5 _).measure_lt_top.ne
  refine ⟨by positivity, ?_⟩
  have hb := measureReal_mono far_lens_small
    (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne (μ := volume)
  rw [volumeReal_closedBall _ (by norm_num), one_pow, one_mul] at hb
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  calc
    volume.real (lens 5 (far : ℂ)) ≤ Real.pi := hb
    _ = 1 / 9 * (9 * Real.pi) := by ring

/-- With equal priors a hit gives posterior probability one to the selected sector. -/
theorem far_posterior :
    let hit := fun k ↦
      read (TDCSG.Physics.DiffuseWindow.pair 4 5) (areaBranch k) (-(far : ℂ)) (far : ℂ)
    hit true / (hit true + hit false) = 1 := by
  dsimp
  rw [far_hit.1, add_zero, div_self far_hit.2.1.ne']

/-! ## Exact finite crops

The enumeration and quadratic integer comparisons adapt `scripts/plates/WindowPlate.lean`
by Eric Vergo and OpenAI GPT-6.3 Astra.
-/

private def entries (n : ℕ) : List ℤ := (List.range (2 * n + 1)).map fun (k : ℕ) ↦ (k : ℤ) - n

private def labels (n : ℕ) : List Label :=
  (entries n).flatMap fun a ↦ (entries n).flatMap fun b ↦ (entries n).flatMap fun c ↦
    (entries n).map fun d ↦ ![a, b, c, d, -(a + b + c + d)]

private theorem labels_weight {n : ℕ} {a : Label} (ha : a ∈ labels n) : weight a = 0 := by
  simp only [labels, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨u, -, v, -, w, -, z, -, rfl⟩ := ha
  rw [weight_apply, Fin.sum_univ_five]
  simp

private theorem mem_labels {n : ℕ} {a : Label} (ha : weight a = 0) (hb : ∀ j, |a j| ≤ n) :
    a ∈ labels n := by
  have he (j : Fin 5) : a j ∈ entries n := by
    have := abs_le.mp (hb j)
    rw [entries, List.mem_map]
    refine ⟨(a j + n).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega
  simp only [labels, List.mem_flatMap, List.mem_map]
  refine ⟨_, he 0, _, he 1, _, he 2, _, he 3, ?_⟩
  rw [weight_apply, Fin.sum_univ_five] at ha
  funext j
  fin_cases j <;> first | rfl | exact (neg_eq_iff_add_eq_zero.mpr ha)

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

private def physicalSq (a : Label) : Quad := realPart (convolution a fun i ↦ a (-i))

private theorem physicalSq_spec (a : Label) : value (physicalSq a) = 4 * ‖proj a‖ ^ 2 := by
  have hc : proj (fun i ↦ a (-i)) = conj (proj a) := by
    rw [proj_apply, proj_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.neg (Fin 5)) _ _ fun j ↦ ?_
    have he : conj (dir (-j)) = dir j := by simpa using dir_mul_conj_dir (-j) 0
    simp [he]
  rw [physicalSq, realPart_spec, proj_convolution, hc, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private def internalSq (a : Label) : Quad :=
  ((10 * ∑ j, a j ^ 2 : ℤ) : Quad) - physicalSq a

private theorem internalSq_spec {a : Label} (ha : weight a = 0) :
    value (internalSq a) = 4 * ‖internal a‖ ^ 2 := by
  have hv := parseval_five a
  rw [ha, Int.cast_zero] at hv
  rw [internalSq, map_sub, map_intCast, physicalSq_spec]
  push_cast
  linarith

private def cropTest (diameter : ℕ) (offset : Quad) (H : ℕ) (a : Label) : Bool :=
  let sq := physicalSq a
  let re := realPart a
  let fits := fun d : Quad ↦ nonneg ((diameter : Quad) ^ 2 - (d ^ 2 - 2 * d * re + 4 * sq))
  nonneg (4 * (H : Quad) ^ 2 - internalSq a) &&
    (fits (-2 - offset) || fits (2 - offset))

private theorem cropTest_iff {d H : ℕ} (hd : 8 ≤ d) (o : Quad) {a : Label} (ha : weight a = 0)
    (hx : seedThreshold 5 ((value o / 2 : ℝ) : ℂ) ≤ (d : ℝ) / 2) :
    cropTest d o H a = true ↔
      internal a ∈ sample ((value o / 2 : ℝ) : ℂ) 0 ((d : ℝ) / 2) ∧ ‖internal a‖ ≤ H := by
  have hr : 4 ≤ (d : ℝ) / 2 := by
    have : (8 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [internal_mem_sample_iff (critical_lt_four.trans_le hr) hx 0 ha, endpoint_zero_index]
  change cropTest d o H a = true ↔
    ((value o / 2 : ℝ) : ℂ) + 2 * proj a ∈ closedSublevel ((d : ℝ) / 2) ∧ ‖internal a‖ ≤ H
  rw [closed_window hr]
  simp only [cropTest, Bool.and_eq_true, Bool.or_eq_true, nonneg_iff, map_sub, map_pow,
    map_add, map_mul, map_neg, map_ofNat, map_natCast, realPart_spec, physicalSq_spec,
    internalSq_spec ha, closedUnion, diskUnion, mem_union, leftDisk, rightDisk, mem_closedBall,
    dist_eq_norm, leftCenter, rightCenter]
  rw [and_comm, ← sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2),
    ← sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2),
    ← sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ H)]
  simp only [Complex.sq_norm]
  norm_num [Complex.normSq_apply]
  intro _
  exact or_congr (by constructor <;> intro h <;> nlinarith)
    (by constructor <;> intro h <;> nlinarith)

private def candidates := (labels 6).filter fun a ↦ decide ((∑ j, a j ^ 2) ≤ 46)

private def crop (diameter : ℕ) (offset : Quad) (H : ℕ) :=
  candidates.filter (cropTest diameter offset H)

private theorem crop_iff {d H : ℕ} (hd : 8 ≤ d) (hd' : d ≤ 10) (hH : H ≤ 9)
    (o : Quad) (ho : |value o / 2| ≤ 6) (a : Label)
    (hx : seedThreshold 5 ((value o / 2 : ℝ) : ℂ) ≤ (d : ℝ) / 2) :
    a ∈ crop d o H ↔ weight a = 0 ∧
      internal a ∈ sample ((value o / 2 : ℝ) : ℂ) 0 ((d : ℝ) / 2) ∧ ‖internal a‖ ≤ H := by
  simp only [crop, candidates, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha, -⟩, ht⟩
    exact ⟨labels_weight ha, (cropTest_iff hd o (labels_weight ha) hx).mp ht⟩
  · rintro ⟨ha, hm, hi⟩
    have ht := (internal_mem_sample_iff (by
      have hh : (8 : ℝ) ≤ d := by exact_mod_cast hd
      linarith [critical_lt_four]) hx 0 ha).mp hm
    rw [endpoint_zero_index] at ht
    have hphysical := norm_le_add_one ht
    have hs := norm_sub_le (((value o / 2 : ℝ) : ℂ) + 2 * proj a) ((value o / 2 : ℝ) : ℂ)
    rw [add_sub_cancel_left, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs] at hs
    have hp : ‖proj a‖ ≤ 6 := by
      have hd'' : (d : ℝ) ≤ 10 := by exact_mod_cast hd'
      linarith
    have hi' : ‖internal a‖ ≤ 9 := hi.trans (by exact_mod_cast hH)
    have hv := parseval_five a
    rw [ha, Int.cast_zero] at hv
    have hs' : (∑ j, (a j : ℝ) ^ 2) < 47 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) hp 2, pow_le_pow_left₀ (norm_nonneg _) hi' 2]
    have hE : (∑ j, a j ^ 2) < 47 := by exact_mod_cast hs'
    have hbound (j : Fin 5) : |a j| ≤ 6 := by
      have hj := Finset.single_le_sum (f := fun k ↦ a k ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have h : |a j| < 7 := by nlinarith [sq_abs (a j)]
      omega
    exact ⟨⟨mem_labels ha hbound, by omega⟩, (cropTest_iff hd o ha hx).mpr ⟨hm, hi⟩⟩

private def tipCrop (diameter : ℕ) := crop diameter 10 9

/-- All sites displayed in each of the radius-four and radius-nine-halves fields. -/
theorem tip_crop_image {d : ℕ} (hd : 8 ≤ d) (hd' : d ≤ 10) :
    internal '' {a | a ∈ tipCrop d} = sample 5 0 ((d : ℝ) / 2) ∩ closedBall 0 9 := by
  have he : value 10 / 2 = 5 := by rw [map_ofNat]; norm_num
  have hx : seedThreshold 5 ((value 10 / 2 : ℝ) : ℂ) ≤ (d : ℝ) / 2 := by
    rw [he, Complex.ofReal_ofNat, threshold_five]
    have : (8 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h (a : Label) := crop_iff hd hd' (le_rfl : 9 ≤ 9) 10 (by rw [he]; norm_num) a hx
  simp only [he, Complex.ofReal_ofNat] at h
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨((h a).mp ha).2.1, mem_closedBall_zero_iff.mpr ((h a).mp ha).2.2⟩
  · rintro ⟨⟨a, ha, rfl, hm⟩, hi⟩
    exact ⟨a, (h a).mpr ⟨ha, ⟨a, ha, rfl, hm⟩, mem_closedBall_zero_iff.mp hi⟩, rfl⟩

private def farOffset : Quad := ⟨-35, 21⟩

private def probeCrop (plus : Bool) := crop 10 (if plus then farOffset else -farOffset) 5

private theorem offset_far : value farOffset / 2 = far := by
  rw [farOffset, value_pair, far]
  norm_num

private theorem far_seed : seedThreshold 5 (far : ℂ) ≤ 5 := by
  obtain ⟨hn, hnf, _, hf⟩ := chord_bounds
  change (far : ℂ) ∈ closedSublevel 5
  rw [closed_window (by norm_num : (4 : ℝ) ≤ 5)]
  refine Or.inr (mem_closedBall.mpr ?_)
  rw [rightCenter, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-- The two radius-five probe fields are complete crops around sources at physical endpoints
`far` and `-far`. -/
theorem probe_crop_image (plus : Bool) :
    internal '' {a | a ∈ probeCrop plus} =
      sample (if plus then (far : ℂ) else -(far : ℂ)) 0 5 ∩ closedBall 0 5 := by
  let o : Quad := if plus then farOffset else -farOffset
  have he : ((value o / 2 : ℝ) : ℂ) = if plus then (far : ℂ) else -(far : ℂ) := by
    cases plus <;> simp [o, neg_div, offset_far]
  have hx : seedThreshold 5 ((value o / 2 : ℝ) : ℂ) ≤ (10 : ℝ) / 2 := by
    rw [he]
    cases plus <;> simpa [seedThreshold_neg, show (10 : ℝ) / 2 = 5 by norm_num] using far_seed
  have hb : |value o / 2| ≤ 6 := by
    obtain ⟨hn, hnf, _, hf⟩ := chord_bounds
    cases plus <;> simp [o, neg_div, offset_far, abs_of_nonneg (by linarith : 0 ≤ far), hf.le]
  have h a := crop_iff (d := 10) (H := 5) (by decide) le_rfl (by decide) o hb a hx
  simp only [he, Nat.cast_ofNat, show (10 : ℝ) / 2 = 5 by norm_num] at h
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hh := (h a).mp ha
    exact ⟨hh.2.1, mem_closedBall_zero_iff.mpr hh.2.2⟩
  · rintro ⟨⟨a, ha, rfl, hm⟩, hi⟩
    exact ⟨a, (h a).mpr ⟨ha, ⟨a, ha, rfl, hm⟩, mem_closedBall_zero_iff.mp hi⟩, rfl⟩

/-- The two probe fields can be read in a single registered chart. -/
theorem probe_registration {a : Label} (ha : weight a = 0) :
    internal a ∈ sample (-(far : ℂ)) 0 5 ↔
      internal a - internal farLabel ∈ sample (far : ℂ) 0 5 := by
  obtain ⟨_, hw, _, hproj, _, _⟩ := chords
  rw [← internal_sub,
    internal_mem_sample_iff (critical_lt_four.trans (by norm_num))
      (by simpa only [seedThreshold_neg] using far_seed) 0 ha,
    internal_mem_sample_iff (critical_lt_four.trans (by norm_num)) far_seed 0
      (by rw [map_sub, ha, hw, sub_zero]), endpoint_zero_index, endpoint_zero_index, map_sub, hproj]
  ring_nf

/-- The tip marker uses an internal displacement of five and a physical displacement of ten. -/
theorem marker_displacement : internal cosetOffset = 5 ∧ 2 * proj cosetOffset = 10 := by
  have h : internal (cosetOffset - (5 : ℕ) • basis 0) = 0 := by
    rw [internal_eq_zero_iff_proj_eq_zero, map_sub, proj_cosetOffset, map_nsmul, proj_basis]
    norm_num [nsmul_eq_mul]
  rw [internal_sub, internal_nsmul, internal_basis, dir_zero] at h
  norm_num at h
  exact ⟨sub_eq_zero.mp h, by norm_num [proj_cosetOffset]⟩

theorem longest_chord : diam (strictSublevelClosure 5) = 12 := by
  rw [diam_strictSublevelClosure_eq (necklace_le_four.trans (by norm_num : (4 : ℝ) ≤ 5))]
  norm_num

#print axioms marker_body
#print axioms marker_detects
#print axioms marker_orbit
#print axioms marker_transition
#print axioms marker_zero_uniform
#print axioms marker_positive_uniform
#print axioms chords
#print axioms chord_bounds
#print axioms lens_disks
#print axioms lens_shrinks
#print axioms far_reading
#print axioms area_branch_mass
#print axioms far_hit
#print axioms far_posterior
#print axioms tip_crop_image
#print axioms probe_crop_image
#print axioms probe_registration
#print axioms marker_displacement
#print axioms longest_chord
#print axioms TDCSG.Physics.LensProjector.exists_lens
#print axioms TDCSG.Physics.LensProjector.confidence_lub

/-! ## Finite controls and reproducible drawing -/

private def found (c : List Label) (a : Label) : Bool :=
  c.any fun b ↦ List.ofFn a == List.ofFn b

private def paired (c : List Label) : List Label := c.filter fun a ↦ found c (a - cosetOffset)

private def checkData (first second left right : List Label) : IO Unit := do
  let cropped := [first, second, left, right]
  let counts := cropped.map List.length
  unless counts == [295, 363, 139, 139] do
    throw (IO.userError s!"Unexpected crop sizes {counts}")
  for c in cropped do
    unless (c.map List.ofFn).eraseDups.length == c.length do
      throw (IO.userError "Repeated label in crop")
  unless (paired first).map List.ofFn == [List.ofFn (0 : Label)] &&
      (paired second).length == 7 && first.all (found second) do
    throw (IO.userError "Unexpected tip marker placement")
  unless found left 0 && found right 0 && left.all (fun a ↦ found right (-a)) do
    throw (IO.userError "Unexpected probe answers or reflection")
  IO.println s!"Four complete crops {counts}. Displayed marker links 1 and 7. Both probes occupied."

private def navy := "#111e30"
private def ink := "#173049"
private def ice := "#c5d6e6"
private def slate := "#456278"
private def mint := "#77ebd6"
private def gold := "#ffca70"
private def teal := "#006a60"
private def ochre := "#8d4d0d"
private def rule := "#c4d3dc"
private def darkRule := "#395471"

private def txt (x y : ℤ) (s color : String) (size : ℕ := 23) (weight : ℕ := 400)
    (align : String := "start") : String :=
  s!"<text x='{x}' y='{y}' font-size='{size}' fill='{color}' font-weight='{weight}' " ++
    s!"text-anchor='{align}'>{s}</text>\n"

private def mid (x y : ℤ) (s color : String) (size : ℕ := 23) (weight : ℕ := 400) : String :=
  txt x y s color size weight "middle"

private def line (d color : String) (width : ℕ := 2) (attrs : String := "") : String :=
  s!"<path d='{d}' stroke='{color}' stroke-width='{width}' fill='none' {attrs}/>\n"

private def disk (x y radius : ℤ) (fill : String) (attrs : String := "") : String :=
  s!"<circle cx='{x}' cy='{y}' r='{radius}' fill='{fill}' {attrs}/>\n"

private def frame (title desc content : String) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1760' height='1010' " ++
  "viewBox='0 0 1760 1010' font-family='Helvetica,Arial,sans-serif' " ++
  "role='img' aria-labelledby='title desc'>\n" ++
  s!"<title id='title'>{title}</title>\n<desc id='desc'>{desc}</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol -->\n" ++
  "<rect width='1760' height='1010' fill='white'/>\n" ++
  s!"<rect width='830' height='1010' fill='{navy}'/>\n" ++ content ++ "</svg>\n"

private def header (x : ℤ) (tag title sub : String) : String :=
  let light := x > 830
  txt x 60 tag (if light then teal else mint) 19 700 ++
  txt x 120 title (if light then ink else "white") 43 700 ++
  txt x 163 sub (if light then slate else ice) 23

/- Rounded roots and screen coordinates are used only in drawing. -/
private def projected (a : Label) : ℤ × ℤ :=
  (1000000 * a 0 - 809017 * (a 1 + a 4) + 309017 * (a 2 + a 3),
    587785 * (a 1 - a 4) - 951057 * (a 2 - a 3))

private def pos (x y k : ℤ) (a : Label) : ℤ × ℤ :=
  let (u, v) := projected a
  (10 * x + (10 * k * u + 500000) / 1000000, 10 * y + (-10 * k * v + 500000) / 1000000)

private def decimal (n : ℤ) : String := s!"{n / 10}.{n % 10}"

private def point (x y k : ℤ) (a : Label) (fill : String) : String :=
  let (u, v) := pos x y k a
  s!"<circle cx='{decimal u}' cy='{decimal v}' r='2.5' fill='{fill}'/>\n"

private def field (x y k radius : ℤ) (c : List Label) (fill : Label → String) : String :=
  disk x y radius "#14283f" s!"stroke='{darkRule}' stroke-width='1.5'" ++
  line s!"M{x - radius} {y} H{x + radius} M{x} {y - radius} V{y + radius}" darkRule 1
    "stroke-dasharray='3 6'" ++
  String.join (c.map fun a ↦ point x y k a (fill a))

private def drawTipCrop (x : ℤ) (c : List Label) (newSite : Label → Bool) : String :=
  let y := 439
  field x y 19 171 c (fun a ↦ if newSite a then mint else ice) ++
  String.join ((paired c).map fun a ↦
    let (u, v) := pos x y 19 a
    let (u', v') := pos x y 19 (a - cosetOffset)
    line s!"M{decimal u'} {decimal v'} L{decimal u} {decimal v}" gold 2 ++
    s!"<circle cx='{decimal u'}' cy='{decimal v'}' r='4.3' fill='{gold}'/>\n" ++
    s!"<circle cx='{decimal u}' cy='{decimal v}' r='6' fill='{navy}' stroke='{gold}' stroke-width='2.4'/>\n")

private def tipField (first second : List Label) : String :=
  header 48 "ORBIT REGISTER  /  INTERNAL PLANE" "The pair that occurs once"
    "Two radius-nine crops from seed 5, chart 0." ++
  mid 227 235 "r = 4" "white" 29 700 ++
  mid 605 235 "r = 4.5" "white" 29 700 ++
  drawTipCrop 227 first (fun _ ↦ false) ++ drawTipCrop 605 second (fun a ↦ !(found first a)) ++
  mid 227 660 s!"{first.length} sites · 1 drawn link" ice 21 ++
  mid 605 660 s!"{second.length} sites · 7 drawn links" ice 21 ++
  line "M48 708 H781" darkRule ++
  disk 59 752 4 ice ++ txt 77 760 "Occupied at both radii" ice 21 ++
  disk 359 752 4 mint ++ txt 377 760 "Added at r = 4.5" ice 21 ++
  line "M55 810 H94" gold ++ disk 55 810 4 gold ++
  disk 94 810 6 navy s!"stroke='{gold}' stroke-width='2.3'" ++
  txt 114 818 "Pair starts at the ring and extends 5 units left." ice 21 ++
  txt 48 906 "One pair anywhere certifies the exceptional orbit at four." "white" 23 700 ++
  txt 48 945 "A drawn link requires both sites inside the crop." ice 21

private def tipProof : String :=
  header 878 "PATCH FREQUENCY  /  PHYSICAL PLANE" "From a contact to a lens"
    "A physical anchor and its translate by −10 must both fit." ++
  "<defs><clipPath id='tip-overlap'><circle cx='1143' cy='420' r='180'/></clipPath></defs>\n" ++
  disk 1143 420 180 "#daeeeb" s!"stroke='{teal}' stroke-width='2'" ++
  disk 1463 420 180 "#ece7f7" "stroke='#70509c' stroke-width='2'" ++
  "<circle cx='1463' cy='420' r='180' fill='#f6ba53' clip-path='url(#tip-overlap)'/>\n" ++
  disk 1143 420 160 "none" s!"stroke='{teal}' stroke-width='1.8' stroke-dasharray='6 5'" ++
  disk 1463 420 160 "none" "stroke='#70509c' stroke-width='1.8' stroke-dasharray='6 5'" ++
  line "M922 420 H1682" "#8c9eaa" 1 "stroke-dasharray='4 6'" ++
  disk 1143 420 4 teal ++ disk 1463 420 4 "#70509c" ++
  disk 1303 420 5 ochre ++
  mid 1143 464 "Center 1" teal 22 700 ++ mid 1463 464 "Center 9" "#70509c" 22 700 ++
  line "M1303 415 V245" ochre 1 ++ mid 1303 226 "x = 5" ochre 23 700 ++
  line "M894 669 H942" slate 2 "stroke-dasharray='6 5'" ++
  txt 959 677 "r = 4 · the point x = 5" ink 22 ++
  line "M1292 669 H1340" teal 2 ++
  txt 1357 677 "r = 4.5 · the gold lens" ink 22 ++
  line "M878 724 H1710" rule ++
  txt 878 774 "Limiting fraction of occupied anchors" ink 27 700 ++
  txt 878 819 "Area of the overlap ÷ area of the full window" slate 23 ++
  txt 878 885 "r = 4" ochre 23 700 ++ txt 989 885 "Zero in every eligible chart" ink 23 ++
  txt 878 932 "r &gt; 4" teal 23 700 ++ txt 989 932 "Positive in every eligible chart" ink 23

private def tipPlate (first second : List Label) : String :=
  frame "The tip pair and its limiting frequency"
    ("Two exact radius-nine crops in the internal plane. At radius four the marked ordered pair " ++
     "occurs once. At radius four and a half seven pairs have both endpoints in the crop. " ++
     "The proof diagram shows the physical acceptance window changing from a point to a lens.")
    (tipField first second ++ tipProof)

private def probeField (left right : List Label) : String :=
  header 48 "REGISTERED SITES  /  INTERNAL PLANE" "Far apart in one chart"
    "Two radius-five crops around the sites of the longer chord." ++
  field 227 435 33 165 left (fun _ ↦ ice) ++ field 605 435 33 165 right (fun _ ↦ ice) ++
  disk 227 435 8 gold s!"stroke='{navy}' stroke-width='3'" ++
  disk 605 435 8 gold s!"stroke='{navy}' stroke-width='3'" ++
  line "M227 612 V636 H393 M437 636 H605 V612" darkRule 2 ++
  line "M403 645 L415 627 M417 645 L429 627" ice 2 ++
  mid 227 235 "Site at 0" "white" 28 700 ++
  mid 605 235 "Site at ≈ 40.98" "white" 28 700 ++
  mid 227 675 "Physical input +q" ice 21 ++ mid 605 675 "Physical input −q" ice 21 ++
  line "M48 720 H782" darkRule ++
  txt 48 765 "Chord" ice 20 700 ++ txt 267 765 "Physical distance" ice 20 700 ++
  txt 542 765 "Internal distance" ice 20 700 ++
  txt 48 823 "Shorter · 2p" "white" 23 700 ++ txt 267 823 "≈ 10.65" "white" 25 ++
  txt 542 823 "≈ 10.33" "white" 25 ++
  line "M48 850 H782" darkRule 1 ++
  txt 48 903 "Longer · 2q" gold 23 700 ++ txt 267 903 "≈ 11.96" gold 25 ++
  txt 542 903 "≈ 40.98" gold 25 ++
  txt 48 956 "The internal axis is broken between the two crops." ice 21

/- A drawing of the intersection of two disks of radius 5 with centers at ±(p−1).
The origin and scale are chosen independently for the inset. -/
private def drawLens (id : String) (x y center radius : ℤ) (color : String) : String :=
  let pixels (n : ℤ) := s!"{n / 100}.{n % 100 / 10}{n % 10}"
  let lo := pixels (100 * x - center)
  let hi := pixels (100 * x + center)
  s!"<defs><clipPath id='{id}'><circle cx='{lo}' cy='{y}' r='{radius}'/>" ++
  s!"</clipPath></defs>\n" ++
  s!"<circle cx='{hi}' cy='{y}' r='{radius}' fill='{color}' clip-path='url(#{id})'/>\n"

private def lensProof : String :=
  header 878 "JOINT OCCUPATION  /  PHYSICAL OFFSETS" "A shrinking lens selects a sector"
    "Both readings must hit. The longest radius-five chord is 12." ++
  "<rect x='878' y='205' width='832' height='419' rx='12' fill='#f3f7fa'/>\n" ++
  mid 1093 251 "Same scale" slate 21 700 ++
  mid 1513 251 "Longer chord · 4× zoom" slate 21 700 ++
  line "M1293 223 V606" rule 1 ++
  line "M912 424 H1271 M1332 424 H1692" "#99adb9" 1 "stroke-dasharray='4 6'" ++
  line "M1093 282 V570 M1513 282 V570" "#99adb9" 1 "stroke-dasharray='4 6'" ++
  drawLens "near" 1093 424 26823 310 "#65cebd" ++
  drawLens "far" 1093 424 30868 310 "#cf7a17" ++
  drawLens "far-zoom" 1513 424 123472 1240 "#df962e" ++
  line "M1144 342 L1115 359" teal ++ txt 1151 347 "L(p)" teal 22 700 ++
  line "M1144 440 L1097 426" ochre ++ txt 1151 447 "L(q)" ochre 22 700 ++
  mid 1093 598 "Midpoint offset 0" slate 20 ++ mid 1513 598 "Midpoint offset 0" slate 20 ++
  txt 878 672 "Sector r = 4" ochre 24 700 ++ txt 1125 672 "Empty lens at both separations" ink 23 ++
  txt 878 717 "Sector r = 5" teal 24 700 ++ txt 1125 717 "L(q) lies inside L(p) and has positive area" ink 23 ++
  line "M878 753 H1710" rule ++
  txt 878 802 "Example with equal priors and uniform area states" ink 25 700 ++
  txt 878 852 "Joint hit probability" slate 22 ++
  txt 1158 852 "r = 4   ·   0" ochre 23 700 ++ txt 1406 852 "r = 5   ·   0 &lt; P ≤ 1/9" teal 23 700 ++
  txt 878 901 "Confidence on a hit" slate 22 ++ txt 1158 901 "1 for the radius-five state" ink 23 700 ++
  txt 878 949 "The hit rate integrates the state density over the lens." slate 22

private def lensPlate (left right : List Label) : String :=
  frame "Two occupation tests and their shrinking lens"
    ("Two complete crops of one fivefold chart, with probes separated by approximately 40.98 " ++
     "internal units. The longer chord is approximately 11.96 physical units. The white panels " ++
     "show its small lens inside the larger lens of the shorter chord. The radius four sector " ++
     "gives no hits. The normalized radius five example gives a positive but small probability.")
    (probeField left right ++ lensProof)

end CorrelationPlate

open CorrelationPlate in
def main (args : List String) : IO Unit := do
  unless args == ["--check"] || args == ["--plate"] do
    throw (IO.userError "Use --check or --plate")
  let first := tipCrop 8
  let second := tipCrop 9
  let left := probeCrop true
  let right := probeCrop false
  checkData first second left right
  let plates :=
    [("notes/figures/physics/correlation-marker.svg", tipPlate first second),
     ("notes/figures/physics/correlation-lens.svg", lensPlate left right)]
  for (file, svg) in plates do
    if args == ["--plate"] then
      IO.FS.writeFile file svg
    else
      let saved ← IO.FS.readFile file
      unless svg == saved do
        throw (IO.userError s!"{file} differs from the checked rendering")
      IO.println s!"Verified {file}"
