/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.FiniteClock
public import TDCSG.Continuation.ExitWalk
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Finite detection of odd grid support

At scale `L`, use the raw exit transform at the positive multiples of `h`.
The constant reading is supplied by normalization. The Chebyshev recurrence
integrates a product of linear factors directly from this finite list.
Reflected nodes give double roots and a midpoint gives a single root.
-/

@[expose] public section

open Real MeasureTheory TDCSG.Continuation.FiniteClock

namespace TDCSG.Continuation.ReciprocalGrid

noncomputable section

/-- The raw transform of a starting law on the unit interval. -/
def raw (μ : Measure ℝ) (L u : ℝ) : ℝ :=
  ∫ t, profile L ((1 - 2 * t) * L) u ∂μ

/-- The Chebyshev moments obtained by clearing known denominators. -/
def data (μ : Measure ℝ) (L h : ℝ) (j : ℕ) : ℝ :=
  raw μ L (j * h) * cosh (L * (j * h))

/-- The variable on which all the sampling kernels are polynomials. -/
def coord (L h t : ℝ) : ℝ := cosh ((1 - 2 * t) * L * h)

/-- The odd cuts at grid size `M = 2r`, without identifying reflections. -/
def OnGrid (r : ℕ) (t : ℝ) : Prop :=
  ∃ i : ℕ, i < r ∧ t = (2 * (i : ℝ) + 1) / (2 * r)

/-- Both copies of each strict left node, then the midpoint if present. -/
def nodes (r : ℕ) (L h : ℝ) : List ℝ :=
  let left := (List.range (r / 2)).map fun i : ℕ ↦ coord L h ((2 * (i : ℝ) + 1) / (2 * r))
  left ++ left ++ if r % 2 = 1 then [1] else []

/-- A monic polynomial supplied by its roots, with repetitions. -/
def factors (l : List ℝ) (x : ℝ) : ℝ := (l.map fun a ↦ x - a).prod

/-- Integrate the polynomial times the `j`th Chebyshev polynomial.
At zero the two neighboring frequencies coincide. -/
def decode (d : ℕ → ℝ) : List ℝ → ℕ → ℝ
  | [], j => d j
  | a :: l, j =>
    (decode d l (j + 1) + decode d l (if j = 0 then 1 else j - 1)) / 2 - a * decode d l j

/-- Discard all copies of one root for interpolation at that point. -/
def dropRoot (l : List ℝ) (x : ℝ) : List ℝ := l.filter (fun a ↦ decide (a ≠ x))

/-- Recover the mass of a reflected pair, counting a midpoint only once. -/
def recover (d : ℕ → ℝ) (l : List ℝ) (x : ℝ) : ℝ :=
  decode d (dropRoot l x) 0 / factors (dropRoot l x) x

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L h t : ℝ} {r : ℕ}

/-- The point kernel at a rational cut is the marked return reading. -/
theorem raw_dirac {a n : ℕ} (ha : a ≤ n + 1) {w : ℝ} (hw : 0 < w) (u : ℝ) :
    raw (Measure.dirac ((a : ℝ) / (n + 1))) (scale (n + 1) w) u =
      ReturnResolvent.reading n a (w ^ u) := by
  rw [raw, integral_dirac, reading_profile ha hw]
  congr 1
  unfold scale
  push_cast
  field_simp
  ring

@[simp]
theorem data_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (L h : ℝ) :
    data μ L h 0 = 1 := by simp [data, raw, profile]

/-- No index above the length plus the starting frequency is accessed. -/
theorem decode_congr {d e : ℕ → ℝ} {l : List ℝ} {j : ℕ}
    (he : ∀ i ≤ l.length + j, d i = e i) :
    decode d l j = decode e l j := by
  induction l generalizing j with
  | nil => exact he j (by simp)
  | cons a l ih =>
    simp only [List.length_cons] at he
    rw [decode, decode, ih (j := j + 1) (fun i hi ↦ he i (by omega)),
      ih (j := if j = 0 then 1 else j - 1) (fun i hi ↦ he i (by split at hi <;> omega)),
      ih (j := j) (fun i hi ↦ he i (by omega))]

private def mode (L h : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  cosh ((1 - 2 * t) * L * (j * h))

private theorem mode_step (L h t : ℝ) (j : ℕ) :
    coord L h t * mode L h j t =
      (mode L h (j + 1) t + mode L h (if j = 0 then 1 else j - 1) t) / 2 := by
  cases j with
  | zero => simp [mode, coord]
  | succ j =>
    let x := (1 - 2 * t) * L * h
    let y := (1 - 2 * t) * L * (↑(j + 1) * h)
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one]
    have hp : mode L h (j.succ + 1) t = cosh (y + x) := by
      unfold mode y x
      congr 1
      push_cast
      ring
    have hm : mode L h j t = cosh (y - x) := by
      unfold mode y x
      congr 1
      push_cast
      ring
    rw [hp, hm, cosh_add, cosh_sub]
    change cosh x * cosh y = _
    ring

private theorem factors_continuous (l : List ℝ) : Continuous (factors l) := by
  induction l with
  | nil => exact continuous_const (y := (1 : ℝ))
  | cons a l ih =>
    change Continuous (fun x ↦ (x - a) * factors l x)
    fun_prop

private theorem law_integrable (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have hi := hf.continuousOn.integrableOn_compact (μ := μ) (isCompact_Icc (a := 0) (b := 1))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ] at hi

/-- Integrating against all orders in the recurrence. -/
private theorem decode_mode (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (l : List ℝ) (L h : ℝ) (j : ℕ) :
    decode (data μ L h) l j =
      ∫ t, factors l (coord L h t) * mode L h j t ∂μ := by
  induction l generalizing j with
  | nil =>
    simp only [decode, data, raw, profile, integral_div, div_mul_cancel₀ _ (cosh_pos _).ne',
      factors, List.map_nil, List.prod_nil, one_mul, mode]
  | cons a l ih =>
    let f (k : ℕ) (t : ℝ) := factors l (coord L h t) * mode L h k t
    have hi (k : ℕ) : Integrable (f k) μ := by
      apply law_integrable hμ
      have hc := factors_continuous l
      unfold f mode coord
      fun_prop
    let k := if j = 0 then 1 else j - 1
    rw [decode, ih, ih, ih, ← integral_add (hi (j + 1)) (hi k), ← integral_div,
      ← integral_const_mul, ← integral_sub]
    case hf => exact ((hi (j + 1)).add (hi k)).div_const 2
    case hg => exact (hi j).const_mul a
    apply integral_congr_ae
    filter_upwards with t
    change (f (j + 1) t + f k t) / 2 - a * f j t =
      ((coord L h t - a) * factors l (coord L h t)) * mode L h j t
    unfold f k
    linear_combination -factors l (coord L h t) * mode_step L h t j

/-- Evaluate any product of linear factors by the sampling recurrence. -/
theorem decode_eq_integral (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (l : List ℝ) (L h : ℝ) :
    decode (data μ L h) l 0 = ∫ t, factors l (coord L h t) ∂μ := by
  simpa [mode] using decode_mode hμ l L h 0

theorem factors_zero_iff (l : List ℝ) (x : ℝ) : factors l x = 0 ↔ x ∈ l := by
  simp [factors, List.prod_eq_zero_iff]

@[simp]
theorem length_nodes (r : ℕ) (L h : ℝ) : (nodes r L h).length = r := by
  unfold nodes
  split <;> simp <;> omega

/-- The midpoint requires only a single factor because the coordinate is at least one. -/
theorem factors_nonneg (r : ℕ) (L h t : ℝ) : 0 ≤ factors (nodes r L h) (coord L h t) := by
  have h₁ : 1 ≤ coord L h t := one_le_cosh _
  unfold nodes factors
  split
  · simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr h₁)
  · simp only [List.append_nil, List.map_append, List.prod_append]
    exact mul_self_nonneg _

theorem coord_eq_iff (hL : 0 < L) (hh : 0 < h) (t u : ℝ) :
    coord L h t = coord L h u ↔ t = u ∨ t = 1 - u := by
  unfold coord
  rw [le_antisymm_iff, cosh_le_cosh, cosh_le_cosh, ← le_antisymm_iff, abs_eq_abs]
  simp only [← neg_mul, mul_left_inj' hh.ne', mul_left_inj' hL.ne']
  constructor <;> rintro (he | he)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

theorem OnGrid.mem_Icc (ht : OnGrid r t) : t ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨i, hi, rfl⟩ := ht
  have hr : 0 < r := by omega
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast (show 2 * i + 1 ≤ 2 * r by omega)

private theorem mirror {i : ℕ} (hi : i < r) :
    (2 * ((r - 1 - i : ℕ) : ℝ) + 1) / (2 * r) = 1 - (2 * (i : ℝ) + 1) / (2 * r) := by
  have hr : 0 < r := by omega
  rw [Nat.cast_sub (by omega : i ≤ r - 1), Nat.cast_sub hr, Nat.cast_one]
  field_simp
  ring

private theorem middle {i : ℕ} (hi : 2 * i + 1 = r) :
    (2 * (i : ℝ) + 1) / (2 * r) = 1 / 2 := by
  subst r
  push_cast
  field_simp

/-- Exact zero set in the original, unfolded starting coordinate. -/
theorem mem_nodes_iff (hL : 0 < L) (hh : 0 < h) (r : ℕ) (t : ℝ) :
    coord L h t ∈ nodes r L h ↔ OnGrid r t := by
  have hc : coord L h t = 1 ↔ t = 1 / 2 := by
    have he := coord_eq_iff hL hh t (1 / 2)
    rw [show coord L h (1 / 2) = 1 by norm_num [coord], show 1 - 1 / 2 = (1 / 2 : ℝ) by norm_num,
      or_self] at he
    exact he
  simp only [nodes, List.mem_append, or_self, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨i, hi, he⟩ | hm)
    · rcases (coord_eq_iff hL hh _ _).mp he.symm with hu | hu
      · exact ⟨i, by omega, hu⟩
      · exact ⟨r - 1 - i, by omega, hu.trans (mirror (by omega : i < r)).symm⟩
    · split at hm
      · simp only [List.mem_singleton, hc] at hm
        exact ⟨r / 2, by omega, hm.trans (middle (by omega : 2 * (r / 2) + 1 = r)).symm⟩
      · simp at hm
  · rintro ⟨i, hi, rfl⟩
    rcases lt_trichotomy (2 * i + 1) r with hl | he | hg
    · exact Or.inl ⟨i, by omega, rfl⟩
    · right
      rw [ite_eq_left (by omega : r % 2 = 1), List.mem_singleton, hc]
      exact middle he
    · exact Or.inl ⟨r - 1 - i, by omega, (coord_eq_iff hL hh _ _).mpr (Or.inr (mirror hi))⟩

/-- A single linear test on the cleared data detects odd grid support
among arbitrary starting laws, without an atom count assumption. -/
theorem test_iff (hL : 0 < L) (hh : 0 < h) (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (r : ℕ) :
    decode (data μ L h) (nodes r L h) 0 = 0 ↔ ∀ᵐ t ∂μ, OnGrid r t := by
  rw [decode_eq_integral hμ,
    integral_eq_zero_iff_of_nonneg (f := fun t ↦ factors (nodes r L h) (coord L h t))
      (factors_nonneg r L h) (law_integrable hμ ((factors_continuous _).comp
        (show Continuous (coord L h) by unfold coord; fun_prop)))]
  simp only [Filter.EventuallyEq, Pi.zero_apply, factors_zero_iff, mem_nodes_iff hL hh]

private theorem dropRoot_ne_zero (l : List ℝ) (x : ℝ) : factors (dropRoot l x) x ≠ 0 := by
  simp [factors_zero_iff, dropRoot]

/-- Interpolation after the support test. Reflection is the only loss of information. -/
theorem recover_eq (hL : 0 < L) (hh : 0 < h) (hμ : ∀ᵐ t ∂μ, OnGrid r t) (u : ℝ) :
    recover (data μ L h) (nodes r L h) (coord L h u) =
      μ.real {t | t = u ∨ t = 1 - u} := by
  let x := coord L h u
  let l := dropRoot (nodes r L h) x
  let s := {t : ℝ | t = u ∨ t = 1 - u}
  have hs : MeasurableSet s := (measurableSet_singleton u).union
    (measurableSet_singleton (1 - u))
  rw [recover, div_eq_iff (dropRoot_ne_zero _ _),
    decode_eq_integral (hμ.mono fun _ ht ↦ ht.mem_Icc)]
  change (∫ t, factors l (coord L h t) ∂μ) = μ.real s * factors l x
  rw [← smul_eq_mul, ← integral_indicator_const _ hs]
  apply integral_congr_ae
  filter_upwards [hμ] with t ht
  have he : coord L h t = x ↔ t ∈ s := coord_eq_iff hL hh t u
  by_cases ht' : t ∈ s
  · rw [Set.indicator_of_mem ht', he.mpr ht']
  · rw [Set.indicator_of_notMem ht', factors_zero_iff]
    unfold l dropRoot
    rw [List.mem_filter]
    exact ⟨(mem_nodes_iff hL hh r t).mpr ht, decide_eq_true (mt he.mp ht')⟩

/-- Matching just the `r = M/2` positive raw readings of a grid law
determines the folded law among all probability measures on the interval. -/
theorem identify_grid (hL : 0 < L) (hh : 0 < h) (hμ : ∀ᵐ t ∂μ, t ∈ Set.Icc (0 : ℝ) 1)
    (hν : ∀ᵐ t ∂ν, OnGrid r t)
    (he : ∀ j : ℕ, 1 ≤ j → j ≤ r → raw μ L (j * h) = raw ν L (j * h)) :
    (∀ᵐ t ∂μ, OnGrid r t) ∧
      ∀ u, μ.real {t | t = u ∨ t = 1 - u} = ν.real {t | t = u ∨ t = 1 - u} := by
  have hd (l : List ℝ) (hl : l.length ≤ r) :
      decode (data μ L h) l 0 = decode (data ν L h) l 0 := by
    apply decode_congr
    rintro (_ | j) hj
    · simp
    · rw [data, data, he _ (by omega) (by omega)]
  have hg : ∀ᵐ t ∂μ, OnGrid r t := by
    rw [← test_iff hL hh hμ r, hd _ (length_nodes r L h).le]
    exact (test_iff hL hh (hν.mono fun _ ht ↦ ht.mem_Icc) r).mpr hν
  refine ⟨hg, fun u ↦ ?_⟩
  rw [← recover_eq hL hh hg, ← recover_eq hL hh hν, recover, recover, dropRoot,
    hd _ ((List.length_filter_le _ _).trans (length_nodes r L h).le)]

end

end TDCSG.Continuation.ReciprocalGrid
