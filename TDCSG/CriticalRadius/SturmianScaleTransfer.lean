/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianScale
public import TDCSG.CriticalRadius.CubicRankCritical
import TDCSG.CriticalRadius.FrameRateExamples
import TDCSG.Family.FrameChain
import TDCSG.Family.RepeatWord

/-!
# Change of slope at collapsing scale

A rational fractional linear change of the slope preserves the small-placement
property. At sextic orders this relates every pair of real irrational field slopes.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.Scale

open Set Submodule Metric Continuation Family Supercritical QuarticTracks CubicRank

variable {n : ℕ} {a b r s δ : ℝ} {d p : ℂ}

/-- Equal-order shifts, in the seed coordinates of a reachable frame. -/
theorem mem_shifts_iff (hn : n ≠ 0) :
    d ∈ shifts n n r p δ ↔ ‖d‖ ≤ δ ∧ FrameShift n r p d := by
  unfold shifts
  rw [FrameRate.frames_equal hn]
  have ne {u c : ℂ} (h : (u, c) ∈ reachableFrames n r p) : u ≠ 0 := by
    have he : u ^ n = 1 := ReachableFrame.pow_fst_eq_one h hn
    intro h
    rw [h, zero_pow hn] at he
    exact zero_ne_one he
  constructor
  · rintro ⟨hd, ⟨u, c⟩, hf, ⟨v, e⟩, hg, h, he⟩
    change u = v at h
    subst v
    refine ⟨hd, u, e, hg, ?_⟩
    change d = c / u - e / u at he
    rw [he, ← sub_div, mul_div_cancel₀ _ (ne hf), add_sub_cancel]
    exact hf
  rintro ⟨hd, u, c, hf, hg⟩
  refine ⟨hd, (u, c + u * d), hg, (u, c), hf, rfl, ?_⟩
  change d = (c + u * d) / u - c / u
  rw [add_div, mul_comm u d, mul_div_cancel_right₀ d (ne hf)]
  ring

private theorem shift_of_translation (hn : n ≠ 0) {w : List Letter}
    (hw : WordValid n r w p p) (he : ∀ y, globalWord n w y = y + d) :
    FrameShift n r p d := by
  have he' : p + d ∈ frameEndpoints n r p 1 :=
    ⟨w, hw, fun y ↦ by rw [he]; ring⟩
  have h := (mem_frameEndpoints_iff_reachableFrame hn).mp he'
  refine ⟨1, 0, .one, ?_⟩
  simpa using h

/-- Sufficient reserve to use both translations on the full segment.
The sum over a finite set of generators bounds all intermediate excursions. -/
theorem words_of_span (hn : n ≠ 0) (ha : a ∈ Ioo 0 1) {T : Finset ℂ}
    (hT : (T : Set ℂ) ⊆ shifts n n r p δ)
    (hx : d ∈ span ℤ (T : Set ℂ)) (hy : a • d ∈ span ℤ (T : Set ℂ))
    (hs : r + 2 * ‖d‖ + ∑ v ∈ T, ‖v‖ ≤ s) (hs₀ : 0 ≤ s) :
    ∃ w : Bool → List Letter,
      (∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • d) ∧
      selectedCost n w a p d ≤ s := by
  have hN := Nat.lcm_ne_zero hn hn
  have move (b : Bool) : ∃ w : List Letter,
      (∀ y, globalWord n w y = y + (if b then a - 1 else a) • d) ∧
      ∀ v : ℂ, ‖v‖ ≤ ‖d‖ → wordCost n w (p + v) ≤ s := by
    have hm : (if b then a - 1 else a) • d ∈ span ℤ (T : Set ℂ) := by
      cases b
      · exact hy
      · simpa only [↓reduceIte, sub_smul, one_smul] using sub_mem hy hx
    have hc : ‖(if b then a - 1 else a) • d‖ ≤ ‖d‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_of_le_one_left (norm_nonneg _)
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_le] <;>
        constructor <;> linarith [ha.1, ha.2]
    obtain ⟨u, hu, he⟩ := translate_span hN hT hm (s := s - ‖d‖) (by linarith)
    have hex := expand_mixed hN u
    rw [Nat.lcm_self] at hex
    obtain ⟨w, hw, hv⟩ := hex
    exact ⟨w, fun y ↦ (hw y).trans (he y), fun v hl ↦ (wordCost_le_iff hs₀).mpr
      ((wordValid_add (v := v) ((hv _ _).mpr hu)).mono (by linarith))⟩
  choose w hw hv using move
  have hm : ‖(1 - a) • d‖ ≤ ‖d‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha.2.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ha.1])
  refine ⟨w, hw, max_le (max_le ?_ (hv false _ hm))
    (max_le (hv true _ hm) (hv true _ le_rfl))⟩
  simpa using hv false 0 (by simp)

/-- A fractional linear substitution with integer coefficients. No determinant
bound is imposed. The denominator is required to be nonzero. -/
def Related (a b : ℝ) : Prop :=
  ∃ i j k l : ℤ, k * a + l ≠ 0 ∧ b * (k * a + l) = i * a + j

theorem Related.symm (h : Related a b) (hb : Irrational b) : Related b a := by
  obtain ⟨i, j, k, l, hn, he⟩ := h
  refine ⟨-l, j, k, -i, ?_, ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · have hl : (l : ℝ) ≠ 0 := by simpa using hn
      have hi : i ≠ 0 := by
        intro h
        subst i
        simp only [Int.cast_zero, zero_mul, zero_add] at he
        exact hb.ne_rat (j / l) (by push_cast; exact (eq_div_iff hl).mpr he)
      simpa using hi
    exact ((hb.intCast_mul hk).add_intCast _).ne_zero
  push_cast
  linear_combination he

theorem Small.transfer (h : Small n a) (hn : n ≠ 0) (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1) (hab : Related a b) : Small n b := by
  classical
  obtain ⟨i, j, k, l, hq, he⟩ := hab
  let q := (k : ℝ) * a + l
  intro s hs ε hε
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq
  obtain ⟨d, ⟨hd, w, c, hw, hc⟩, hsmall⟩ :=
    h r hr _ (lt_min (div_pos hε hq') (div_pos (sub_pos.mpr hrs)
      (show 0 < 2 * ‖q‖ + 2 by positivity)))
  have hr₀ : 0 ≤ r := le_trans (le_max_of_le_left
    (le_max_of_le_left (wordCost_nonneg _ _ _))) hc
  simp only [selectedCost, max_le_iff, wordCost_le_iff hr₀] at hc
  let T : Finset ℂ := {a • d, (a - 1) • d}
  have hT : (T : Set ℂ) ⊆ shifts n n r (c + (1 - a) • d) ‖d‖ := by
    simp only [T, Finset.coe_insert, Finset.coe_singleton, pair_subset_iff, mem_shifts_iff hn]
    refine ⟨⟨?_, shift_of_translation hn hc.1.2 (hw false)⟩,
      ⟨?_, shift_of_translation hn hc.2.1 (hw true)⟩⟩ <;>
      rw [norm_smul, Real.norm_eq_abs] <;>
      apply mul_le_of_le_one_left (norm_nonneg _) <;> rw [abs_le] <;>
      constructor <;> linarith [ha.1, ha.2]
  have hm : a • d ∈ span ℤ (T : Set ℂ) := subset_span (by simp [T])
  have hmem : d ∈ span ℤ (T : Set ℂ) := by
    have ht : (a - 1) • d ∈ span ℤ (T : Set ℂ) := subset_span (by simp [T])
    simpa only [sub_smul, one_smul, sub_sub_cancel] using sub_mem hm ht
  have lin (u v : ℤ) : ((u : ℝ) * a + v) • d ∈ span ℤ (T : Set ℂ) := by
    rw [add_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact add_mem (smul_mem _ _ hm) (smul_mem _ _ hmem)
  have hsum : ∑ v ∈ T, ‖v‖ ≤ 2 * ‖d‖ := by
    have hcard : T.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    refine (T.sum_le_card_nsmul (fun v ↦ ‖v‖) ‖d‖ (fun _ hv ↦ (hT hv).1)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (norm_nonneg _)
  refine ⟨q • d, ⟨smul_ne_zero hq hd, ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := words_of_span hn hb hT (lin k l) (by
      rw [smul_smul, show b * q = _ from he]
      exact lin i j) (s := s) (by
      rw [norm_smul]
      have hsmall' := (lt_div_iff₀ (show 0 < 2 * ‖q‖ + 2 by positivity)).mp (lt_min_iff.mp hsmall).2
      linarith) (hr₀.trans hrs.le)
    exact ⟨v, _, hv⟩
  · rw [norm_smul, mul_comm]
    exact (lt_div_iff₀ hq').mp (lt_min_iff.mp hsmall).1

theorem small_iff_related (hn : n ≠ 0) (ha' : a ∈ Ioo 0 1)
    (hb : Irrational b) (hb' : b ∈ Ioo 0 1) (hab : Related a b) :
    Small n a ↔ Small n b :=
  ⟨fun h ↦ h.transfer hn ha' hb' hab, fun h ↦ h.transfer hn hb' ha' (hab.symm hb)⟩

private theorem coordinates (hn : 3 ≤ n) (hd : n.totient = 6) (ha : Irrational a)
    (haK : (a : ℂ) ∈ cyclotomicField n) (hbK : (b : ℂ) ∈ cyclotomicField n) :
    ∃ p q r d : ℤ, d ≠ 0 ∧ (d : ℝ) * b = p + q * a + r * a ^ 2 := by
  have hm : (b : ℂ) ∈ (realField n).toSubmodule := ⟨hbK, b, rfl⟩
  rw [realField_eq_span hn hd ha haK] at hm
  obtain ⟨p, q, r, he⟩ := mem_span_triple.mp hm
  have he' : (p : ℝ) + q * a + r * a ^ 2 = b := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [Rat.smul_def, mul_one] using he
  refine ⟨p.num * q.den * r.den, q.num * p.den * r.den, r.num * p.den * q.den,
    (p.den : ℤ) * q.den * r.den, by positivity, ?_⟩
  rw [← he', Rat.cast_def, Rat.cast_def, Rat.cast_def]
  push_cast
  field_simp

/-- Any two real irrational elements of a cubic field of rotations
are related by a rational fractional linear map. -/
theorem related_of_cubic (hn : 3 ≤ n) (hd : n.totient = 6) (ha : Irrational a)
    (haK : (a : ℂ) ∈ cyclotomicField n) (hbK : (b : ℂ) ∈ cyclotomicField n) :
    Related a b := by
  obtain ⟨p, q, r, d, hd₀, he⟩ := coordinates hn hd ha haK hbK
  rcases eq_or_ne r 0 with rfl | hr
  · refine ⟨q, p, 0, d, by simpa using hd₀, ?_⟩
    push_cast at he ⊢
    linear_combination he
  obtain ⟨u, v, w, e, he₀, hf⟩ := coordinates hn hd ha haK (b := a * b)
    (by rw [Complex.ofReal_mul]; exact mul_mem haK hbK)
  refine ⟨r * v - w * q, r * u - w * p, r * e, -(w * d),
    ((ha.intCast_mul (mul_ne_zero hr he₀)).add_intCast _).ne_zero, ?_⟩
  push_cast
  linear_combination (r : ℝ) * hf - (w : ℝ) * he

/-- A missed endpoint at just one slope forces the first-radius infimum
for all real irrational field slopes in the unit interval. -/
theorem placement_of_missed (hn : 3 ≤ n) (hd : n.totient = 6) (ha : Irrational a)
    (ha' : a ∈ Ioo 0 1) (hi : Infimum n a) (hm : ¬ Supports n a (criticalRadius n)) :
    Placement n := by
  have hn₀ : n ≠ 0 := by omega
  have h := ((infimum_iff hn₀ ha ha').mp hi).resolve_left hm
  have hk := ((infimum_iff_above hn₀ ha ha').mp hi _ (lt_add_one _)).slope hn₀ ha ha'
  intro b hb hb' hbK
  rw [firstRadius_eq_criticalRadius]
  exact (infimum_iff hn₀ hb hb').mpr (.inr
    (h.transfer hn₀ ha' hb' (related_of_cubic hn hd ha hk hbK)))

/-- At a nonalgebraic sextic threshold there is a single all-or-none
answer for fixed slopes, even if the approximating words vary. -/
theorem placement_iff (hn : 3 ≤ n) (hd : n.totient = 6)
    (ht : ¬ IsAlgebraic ℚ (criticalRadius n)) (ha : Irrational a) (ha' : a ∈ Ioo 0 1)
    (haK : (a : ℂ) ∈ cyclotomicField n) : Placement n ↔ Infimum n a := by
  have hn₀ : n ≠ 0 := by omega
  refine ⟨fun h ↦ ?_, fun h ↦ placement_of_missed hn hd ha ha' h
    fun he ↦ ht (he.algebraic hn₀ ha ha').1⟩
  have h' := h a ha ha' haK
  rw [firstRadius_eq_criticalRadius] at h'
  exact h'

end TDCSG.CriticalRadius.Sturmian.Scale
