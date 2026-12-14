/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The endpoint-normalized two-harmonic logistic profile

The transition parameter is the squared radius. Positive turning corresponds
to the first orientation, and both orientations have the same fixed locus.
-/

@[expose] public section

namespace TDCSG.Smoothing.FourierOrbit

noncomputable section

/-- The normalized first two odd Fourier harmonics, in the coordinate `x = 2s - 1`. -/
def activation (x : ℝ) : ℝ := 1 / 2 + 3 * x / 2 - x ^ 3

/-- The centered logistic coordinate at squared distance `d` from a center. -/
def logisticCoordinate (a h d : ℝ) : ℝ :=
  2 / (1 + Real.exp ((d - a) / h)) - 1

/-- The two-harmonic radial profile with squared transition radius `a` and width `h`.
True is counterclockwise, and false is clockwise. -/
def turns (a h : ℝ) (n : ℕ) (positive : Bool) (r : ℝ) : ℝ :=
  (if positive then 1 else -1) * activation (logisticCoordinate a h (r ^ 2)) / n

/-- The positive interior solution of `activation x = 1`. -/
def endpointLevel : ℝ := (Real.sqrt 3 - 1) / 2

/-- The finite log odds at the levels zero and one. -/
def endpointLogOdds : ℝ := Real.log (1 + 2 * Real.sqrt 3 / 3)

/-
Statement targets.

* The logistic coordinate lies strictly between -1 and 1, and attains -endpointLevel
  at d = a + h * endpointLogOdds and endpointLevel at d = a - h * endpointLogOdds.
* For positive h and n >= 3 the only noncentral fixed squared radius is
  a + h * endpointLogOdds. The common fixed sites are the intersection of the
  two fixed circles plus the centers exactly when this squared radius is one.
* There is a unique positive finite log odds with activation 3/4, strictly below
  endpointLogOdds. At level one the unique positive finite log odds is endpointLogOdds.
* Explicit injections of Fin 3, Fin 4, Fin 5 and Fin 6 into ℂ give the entire
  forward orbit from every listed site, for each combination of orientations.
-/

@[simp] theorem activation_neg (x : ℝ) : activation (-x) = 1 - activation x := by
  unfold activation
  ring

@[simp] theorem activation_neg_one : activation (-1) = 0 := by norm_num [activation]

@[simp] theorem activation_one : activation 1 = 1 := by norm_num [activation]

theorem endpointLevel_pos : 0 < endpointLevel := by
  unfold endpointLevel
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  nlinarith

theorem endpointLevel_lt_half : endpointLevel < 1 / 2 := by
  unfold endpointLevel
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  nlinarith

theorem activation_sub_one (x : ℝ) :
    activation x - 1 = (1 - x) * (x ^ 2 + x - 1 / 2) := by
  unfold activation
  ring

theorem activation_eq_one_iff {x : ℝ} (hl : -1 < x) (hu : x < 1) :
    activation x = 1 ↔ x = endpointLevel := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hq : x ^ 2 + x - 1 / 2 = (x - endpointLevel) * (x + 1 + endpointLevel) := by
    unfold endpointLevel
    nlinarith
  rw [← sub_eq_zero, activation_sub_one, hq, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro (h | h | h) <;> linarith [endpointLevel_pos]
  · intro h
    exact Or.inr (Or.inl (sub_eq_zero.mpr h))

theorem activation_eq_zero_iff {x : ℝ} (hl : -1 < x) (hu : x < 1) :
    activation x = 0 ↔ x = -endpointLevel := by
  have h := activation_eq_one_iff (x := -x) (by linarith) (by linarith)
  rw [activation_neg] at h
  constructor <;> intro hx
  · have := h.mp (by linarith)
    linarith
  · have := h.mpr (by linarith)
    linarith

theorem activation_bounds {x : ℝ} (hl : -1 < x) (hu : x < 1) :
    -1 / 4 < activation x ∧ activation x < 5 / 4 := by
  have upper (y : ℝ) (hy : 0 ≤ y) : activation y < 5 / 4 := by
    rcases le_or_gt y (1 / 2) with h | h
    · have hcube : 0 ≤ y ^ 3 := by positivity
      rcases h.eq_or_lt with rfl | h
      · norm_num [activation]
      · unfold activation
        linarith
    · have hsq := mul_nonneg (sq_nonneg (y - 3 / 4)) (show 0 ≤ y + 3 / 2 by positivity)
      unfold activation
      nlinarith
  have lower (y : ℝ) (hy : 0 ≤ y) (hy' : y < 1) : 1 / 2 ≤ activation y := by
    have h := mul_nonneg hy (show 0 ≤ (1 - y) * (1 + y) by positivity)
    unfold activation
    nlinarith
  rcases le_total 0 x with hx | hx
  · exact ⟨by linarith [lower x hx hu], upper x hx⟩
  · have h₁ := upper (-x) (by linarith)
    have h₂ := lower (-x) (by linarith) (by linarith)
    rw [activation_neg] at h₁ h₂
    exact ⟨by linarith, by linarith⟩

theorem abs_activation_lt_five_quarters {x : ℝ} (hl : -1 < x) (hu : x < 1) :
    |activation x| < 5 / 4 := by
  rw [abs_lt]
  have hb := activation_bounds hl hu
  exact ⟨by linarith [hb.1], hb.2⟩

theorem logisticCoordinate_mem (a h d : ℝ) :
    -1 < logisticCoordinate a h d ∧ logisticCoordinate a h d < 1 := by
  unfold logisticCoordinate
  have hp := Real.exp_pos ((d - a) / h)
  constructor
  · have : 0 < 2 / (1 + Real.exp ((d - a) / h)) := by positivity
    linarith
  · have : 2 / (1 + Real.exp ((d - a) / h)) < 2 :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith

theorem logisticCoordinate_injective (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (logisticCoordinate a h) := by
  intro b d he
  unfold logisticCoordinate at he
  have hb : 1 + Real.exp ((b - a) / h) ≠ 0 := by positivity
  have hd : 1 + Real.exp ((d - a) / h) ≠ 0 := by positivity
  have hm := (div_eq_div_iff hb hd).mp (sub_left_inj.mp he)
  have hExp : Real.exp ((b - a) / h) = Real.exp ((d - a) / h) := by linarith
  exact sub_left_inj.mp ((div_left_inj₀ hh).mp (Real.exp_injective hExp))

theorem endpointLogOdds_pos : 0 < endpointLogOdds := by
  unfold endpointLogOdds
  apply Real.log_pos
  have : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  linarith

theorem logisticCoordinate_add_endpoint (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    logisticCoordinate a h (a + h * endpointLogOdds) = -endpointLevel := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  rw [logisticCoordinate, add_sub_cancel_left, mul_div_cancel_left₀ _ hh, endpointLogOdds,
    Real.exp_log (by positivity), endpointLevel]
  field_simp
  nlinarith

theorem logisticCoordinate_sub_endpoint (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    logisticCoordinate a h (a - h * endpointLogOdds) = endpointLevel := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  rw [logisticCoordinate, sub_sub_cancel_left, neg_div, mul_div_cancel_left₀ _ hh,
    Real.exp_neg, endpointLogOdds, Real.exp_log (by positivity), endpointLevel]
  field_simp
  nlinarith

theorem activation_logistic_eq_zero_iff {a h d : ℝ} (hh : h ≠ 0) :
    activation (logisticCoordinate a h d) = 0 ↔ d = a + h * endpointLogOdds := by
  rw [activation_eq_zero_iff (logisticCoordinate_mem a h d).1 (logisticCoordinate_mem a h d).2,
    ← logisticCoordinate_add_endpoint a hh, (logisticCoordinate_injective a hh).eq_iff]

theorem activation_logistic_eq_one_iff {a h d : ℝ} (hh : h ≠ 0) :
    activation (logisticCoordinate a h d) = 1 ↔ d = a - h * endpointLogOdds := by
  rw [activation_eq_one_iff (logisticCoordinate_mem a h d).1 (logisticCoordinate_mem a h d).2,
    ← logisticCoordinate_sub_endpoint a hh, (logisticCoordinate_injective a hh).eq_iff]

theorem abs_turns_lt_half {a h r : ℝ} {n : ℕ} (hn : 3 ≤ n) (positive : Bool) :
    |turns a h n positive r| < 1 / 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by positivity
  have hm := logisticCoordinate_mem a h (r ^ 2)
  have ha := abs_activation_lt_five_quarters hm.1 hm.2
  unfold turns
  cases positive <;>
    simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_div, abs_neg,
      abs_of_pos hn₀] <;>
    apply (div_lt_iff₀ hn₀).mpr <;> linarith

/-- At order eight or above, no nonzero turn of this profile has period at most six. -/
theorem phase_pow_ne_one_of_eight_le {a h r : ℝ} {n k : ℕ} (hn : 8 ≤ n) (hk : 0 < k)
    (hk' : k ≤ 6) (positive : Bool) (ha : activation (logisticCoordinate a h (r ^ 2)) ≠ 0) :
    phase (turns a h n positive r) ^ k ≠ 1 := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by positivity
  have hk₀ : (0 : ℝ) < k := by positivity
  have hk₆ : (k : ℝ) ≤ 6 := by exact_mod_cast hk'
  have hm := logisticCoordinate_mem a h (r ^ 2)
  have hb := abs_activation_lt_five_quarters hm.1 hm.2
  have ht : turns a h n positive r ≠ 0 := by
    cases positive <;> simp [turns, ha, hn₀.ne']
  have hbound : |turns a h n positive r| < 1 / 6 := by
    unfold turns
    cases positive <;>
      simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, abs_div, abs_neg,
        abs_of_pos hn₀] <;>
      exact (div_lt_iff₀ hn₀).mpr (by linarith)
  rw [← phase_nat_mul]
  intro he
  have hone := one_le_abs_of_phase_eq_one (mul_ne_zero hk₀.ne' ht) he
  rw [abs_mul, abs_of_pos hk₀] at hone
  linarith [mul_lt_mul_of_pos_left hbound hk₀]

/-- A twist fixes precisely its center and the reversal circle. -/
theorem twist_eq_self_iff {a h : ℝ} {n : ℕ} (hn : 3 ≤ n) (hh : h ≠ 0) (positive : Bool)
    (c z : ℂ) :
    twist c (turns a h n positive) z = z ↔
      z = c ∨ ‖z - c‖ ^ 2 = a + h * endpointLogOdds := by
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have hturn : turns a h n positive ‖z - c‖ = 0 ↔
      ‖z - c‖ ^ 2 = a + h * endpointLogOdds := by
    rw [← activation_logistic_eq_zero_iff hh]
    cases positive <;> simp [turns, hn₀]
  have hp : phase (turns a h n positive ‖z - c‖) = 1 ↔ turns a h n positive ‖z - c‖ = 0 := by
    constructor
    · intro he
      by_contra hne
      linarith [one_le_abs_of_phase_eq_one hne he, abs_turns_lt_half (a := a) (h := h)
        (r := ‖z - c‖) hn positive]
    · intro hz
      rw [hz, phase_zero]
  by_cases hzc : z = c
  · simp [hzc, twist]
  · rw [twist, or_iff_right hzc, ← hturn, ← hp]
    constructor
    · intro he
      apply mul_right_cancel₀ (sub_ne_zero.mpr hzc)
      linear_combination he
    · intro he
      simp [he]

theorem activation_strictMonoOn : StrictMonoOn activation (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x ∧ x ≤ 1 / 2 := hx
  have hy' : 0 ≤ y ∧ y ≤ 1 / 2 := hy
  have hxx := mul_nonneg hx'.1 (sub_nonneg.mpr hx'.2)
  have hyy := mul_nonneg hy'.1 (sub_nonneg.mpr hy'.2)
  have hxy' := mul_nonneg hx'.1 (sub_nonneg.mpr hy'.2)
  have hp : 0 < (y - x) * (3 / 2 - (x ^ 2 + x * y + y ^ 2)) :=
    mul_pos (sub_pos.mpr hxy) (by nlinarith [hx'.2, hy'.2])
  unfold activation
  nlinarith

theorem logOdds_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ Real.log ((1 + x) / (1 - x))) (Set.Ioo (-1) 1) := by
  intro x hx y hy hxy
  have hx' : -1 < x ∧ x < 1 := hx
  have hy' : -1 < y ∧ y < 1 := hy
  have hd₁ : 0 < 1 - x := by linarith
  have hd₂ : 0 < 1 - y := by linarith
  apply Real.strictMonoOn_log
  · exact div_pos (by linarith) hd₁
  · exact div_pos (by linarith) hd₂
  · exact (div_lt_div_iff₀ hd₁ hd₂).mpr (by nlinarith)

theorem endpointLogOdds_eq :
    endpointLogOdds = Real.log ((1 + endpointLevel) / (1 - endpointLevel)) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hb : 1 - endpointLevel ≠ 0 := by linarith [endpointLevel_lt_half]
  unfold endpointLogOdds
  congr 1
  apply (eq_div_iff hb).mpr
  unfold endpointLevel
  nlinarith

theorem logisticCoordinate_sub_logOdds (a : ℝ) {h x : ℝ} (hh : h ≠ 0)
    (hx : x ∈ Set.Ioo (-1) 1) :
    logisticCoordinate a h (a - h * Real.log ((1 + x) / (1 - x))) = x := by
  have hl : -1 < x := hx.1
  have hu : x < 1 := hx.2
  have hd : 0 < 1 - x := by linarith
  have hp : 0 < 1 + x := by linarith
  rw [logisticCoordinate, sub_sub_cancel_left, neg_div, mul_div_cancel_left₀ _ hh,
    Real.exp_neg, Real.exp_log (div_pos hp hd)]
  field_simp
  ring

theorem logisticCoordinate_zero_unit (b : ℝ) :
    logisticCoordinate 0 1 (-b) = 2 / (1 + Real.exp (-b)) - 1 := by
  simp [logisticCoordinate]

theorem logisticCoordinate_logOdds (a : ℝ) {h : ℝ} (hh : h ≠ 0) (b : ℝ) :
    logisticCoordinate a h (a - h * b) = logisticCoordinate 0 1 (-b) := by
  rw [logisticCoordinate, sub_sub_cancel_left, neg_div, mul_div_cancel_left₀ _ hh]
  simp [logisticCoordinate]

theorem logisticCoordinate_zero_unit_strictMono :
    StrictMono (fun b : ℝ ↦ logisticCoordinate 0 1 (-b)) := by
  intro b d hbd
  change logisticCoordinate 0 1 (-b) < logisticCoordinate 0 1 (-d)
  rw [logisticCoordinate_zero_unit, logisticCoordinate_zero_unit, sub_lt_sub_iff_right]
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  have hExp : Real.exp (-d) < Real.exp (-b) := Real.exp_lt_exp.mpr (by linarith)
  exact add_lt_add_right hExp _

/-- Every level strictly above one half and at most one has unique positive finite log odds. -/
theorem existsUnique_logOdds {y : ℝ} (hy : 1 / 2 < y) (hy' : y ≤ 1) :
    ∃! b : ℝ, 0 < b ∧ activation (logisticCoordinate 0 1 (-b)) = y := by
  have hc : Continuous activation := by unfold activation; fun_prop
  have hOne : activation endpointLevel = 1 :=
    (activation_eq_one_iff (by linarith [endpointLevel_pos])
      (by linarith [endpointLevel_lt_half])).mpr rfl
  have hZero : activation 0 = 1 / 2 := by norm_num [activation]
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc endpointLevel_pos.le hc.continuousOn
    (show y ∈ Set.Icc (activation 0) (activation endpointLevel) by
      rw [hZero, hOne]
      exact ⟨hy.le, hy'⟩)
  have hx₀ : 0 < x := by
    have hxne : x ≠ 0 := by rintro rfl; linarith
    exact lt_of_le_of_ne hx.1 hxne.symm
  have hx₁ : x < 1 := hx.2.trans_lt (endpointLevel_lt_half.trans (by norm_num))
  have hInt : x ∈ Set.Ioo (-1) 1 := ⟨by linarith, hx₁⟩
  let b := Real.log ((1 + x) / (1 - x))
  have hb : 0 < b := by
    apply Real.log_pos
    exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hEval : logisticCoordinate 0 1 (-b) = x := by
    simpa [b] using logisticCoordinate_sub_logOdds 0 one_ne_zero hInt
  refine ⟨b, ⟨hb, hEval ▸ hxy⟩, ?_⟩
  intro c hc'
  let v := logisticCoordinate 0 1 (-c)
  have hv₀ : 0 < v := by
    have h := logisticCoordinate_zero_unit_strictMono hc'.1
    norm_num [logisticCoordinate, v] at h ⊢
    linarith
  have hv₁ : v < 1 := (logisticCoordinate_mem _ _ _).2
  have hv : activation v = y := hc'.2
  have hv' : v ≤ endpointLevel := by
    by_contra! h
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hq : v ^ 2 + v - 1 / 2 =
        (v - endpointLevel) * (v + 1 + endpointLevel) := by
      unfold endpointLevel
      nlinarith
    have hh : 0 < (v - endpointLevel) * (v + 1 + endpointLevel) :=
      mul_pos (sub_pos.mpr h) (by linarith [endpointLevel_pos])
    have hprod : 0 < (1 - v) * (v ^ 2 + v - 1 / 2) := by
      rw [hq]
      exact mul_pos (sub_pos.mpr hv₁) hh
    rw [← activation_sub_one, hv] at hprod
    linarith
  have heq : v = x := activation_strictMonoOn.injOn
    ⟨hv₀.le, hv'.trans endpointLevel_lt_half.le⟩
    ⟨hx₀.le, hx.2.trans endpointLevel_lt_half.le⟩ (hv.trans hxy.symm)
  exact logisticCoordinate_zero_unit_strictMono.injective (heq.trans hEval.symm)

theorem exists_threeQuarterLogOdds :
    ∃ b : ℝ, 0 < b ∧ activation (logisticCoordinate 0 1 (-b)) = 3 / 4 :=
  (existsUnique_logOdds (y := 3 / 4) (by norm_num) (by norm_num)).exists

/-- The square at order three uses this log odds magnitude. -/
def threeQuarterLogOdds : ℝ := exists_threeQuarterLogOdds.choose

theorem threeQuarterLogOdds_pos : 0 < threeQuarterLogOdds :=
  exists_threeQuarterLogOdds.choose_spec.1

theorem activation_threeQuarterLogOdds :
    activation (logisticCoordinate 0 1 (-threeQuarterLogOdds)) = 3 / 4 :=
  exists_threeQuarterLogOdds.choose_spec.2

theorem threeQuarterLogOdds_lt_endpointLogOdds : threeQuarterLogOdds < endpointLogOdds := by
  have hx := activation_threeQuarterLogOdds
  have he : logisticCoordinate 0 1 (-endpointLogOdds) = endpointLevel := by
    simpa using logisticCoordinate_sub_endpoint 0 one_ne_zero
  apply logisticCoordinate_zero_unit_strictMono.lt_iff_lt.mp
  rw [he]
  by_contra! hc
  let x := logisticCoordinate 0 1 (-threeQuarterLogOdds)
  have hx₁ : x < 1 := (logisticCoordinate_mem _ _ _).2
  rcases hc.eq_or_lt with h | h
  · rw [← h] at hx
    have hOne : activation endpointLevel = 1 :=
      (activation_eq_one_iff (by linarith [endpointLevel_pos])
        (by linarith [endpointLevel_lt_half])).mpr rfl
    linarith
  · have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hq : x ^ 2 + x - 1 / 2 =
        (x - endpointLevel) * (x + 1 + endpointLevel) := by
      unfold endpointLevel
      nlinarith
    have hp : 0 < (1 - x) * (x ^ 2 + x - 1 / 2) := by
      rw [hq]
      exact mul_pos (sub_pos.mpr hx₁)
        (mul_pos (sub_pos.mpr h) (by linarith [endpointLevel_pos]))
    rw [← activation_sub_one] at hp
    change activation x = 3 / 4 at hx
    linarith

/-- A singleton forward orbit occurs precisely at the common fixed sites. -/
theorem forwardOrbit_eq_singleton_iff {a h : ℝ} {n : ℕ} (hn : 3 ≤ n) (hh : h ≠ 0)
    (left right : Bool) (z : ℂ) :
    forwardOrbit (turns a h n left) (turns a h n right) z = {z} ↔
      ((z = 0 ∨ z = 1) ∧ a + h * endpointLogOdds = 1) ∨
        (z.re = 1 / 2 ∧ z.im ^ 2 = a + h * endpointLogOdds - 1 / 4) := by
  classical
  let f := turns a h n left
  let g := turns a h n right
  have horbit : forwardOrbit f g z = {z} ↔ twist 0 f z = z ∧ twist 1 g z = z := by
    constructor
    · intro he
      have hl : twist 0 f z ∈ forwardOrbit f g z := Reachable.left Reachable.seed
      have hr : twist 1 g z ∈ forwardOrbit f g z := Reachable.right Reachable.seed
      rw [he] at hl hr
      exact ⟨hl, hr⟩
    · rintro ⟨hl, hr⟩
      have hs : Forward f g {z} :=
        ⟨fun _ e ↦ by simp [Set.mem_singleton_iff.mp e, hl],
          fun _ e ↦ by simp [Set.mem_singleton_iff.mp e, hr]⟩
      refine Set.Subset.antisymm (hs.forwardOrbit_subset rfl) ?_
      rintro _ rfl
      exact Reachable.seed
  change forwardOrbit f g z = {z} ↔ _
  rw [horbit, twist_eq_self_iff hn hh, twist_eq_self_iff hn hh]
  by_cases hz₀ : z = 0
  · subst z
    norm_num
    tauto
  by_cases hz₁ : z = 1
  · subst z
    norm_num
    tauto
  simp only [hz₀, hz₁, false_or, false_and, sub_zero]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero]
  constructor
  · rintro ⟨hl, hr⟩
    have hx : z.re = 1 / 2 := by linarith only [show
      z.re * z.re - (z.re - 1) * (z.re - 1) =
        (a + h * endpointLogOdds) - (a + h * endpointLogOdds) by linear_combination hl - hr]
    exact ⟨hx, by rw [hx] at hl; nlinarith⟩
  · rintro ⟨hl, hr⟩
    rw [hl]
    constructor <;> nlinarith

end

end TDCSG.Smoothing.FourierOrbit
