/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.StarTable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Positive equal marginals for a full mechanical phase language -/

@[expose] public noncomputable section

open TDCSG.CriticalRadius.Sturmian TDCSG.Tensor.CrossingPower
open Set MeasureTheory

namespace TDCSG.Tiling.ArcTest

variable {m : ℕ} {T : Fin (2 * m) → Word m} {a : ℝ} {tap : Fin m → ℕ}

/-- Positive probability weights giving every column mean b. -/
def AtMean (T : Fin (2 * m) → Word m) (b : ℝ) : Prop :=
  ∃ w : Fin (2 * m) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
    ∀ j, ∑ i, (if T i j then w i else 0) = b

/-- A positive distribution with equal column means. -/
def Balanced (T : Fin (2 * m) → Word m) : Prop := ∃ b, AtMean T b

/-- One slope and one tap list, with an independent phase for each row. -/
def ReadsAt (T : Fin (2 * m) → Word m) (a : ℝ) (tap : Fin m → ℕ) : Prop :=
  ∀ i, ∃ x, ∀ j, bit a x (tap j) = T i j

private theorem periodic (a x : ℝ) (n : ℕ) : bit a (x + 1) n = bit a x n := by
  simp only [bit, add_right_comm x (1 : ℝ), Int.floor_add_one, add_sub_add_right_eq_sub]

/-- The first read at a tie persists on an interval to its right. -/
private theorem stable (hm : 0 < m) (a x : ℝ) (tap : Fin m → ℕ) :
    ∃ y ∈ Ioc x (x + 1), ∀ u ∈ Ioc x y, ∀ j, bit a u (tap j) = bit a x (tap j) := by
  let gap (n : ℕ) := (⌊x + n * a⌋ : ℝ) + 1 - (x + n * a)
  let g (j : Fin m) := min (gap (tap j)) (gap (tap j + 1))
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_min_image g Finset.univ_nonempty
  have hg (n : ℕ) : 0 < gap n := sub_pos.mpr (Int.lt_floor_add_one _)
  have hp : 0 < min 1 (g k) := by simp [g, lt_min_iff, hg]
  refine ⟨x + min 1 (g k) / 2, ⟨by linarith, by linarith [min_le_left (1 : ℝ) (g k)]⟩, ?_⟩
  rintro u ⟨hu, hu'⟩ j
  have hf (n : ℕ) (hn : g j ≤ gap n) : ⌊u + n * a⌋ = ⌊x + n * a⌋ := by
    have h := (min_le_right (1 : ℝ) _).trans ((hk j (Finset.mem_univ _)).trans hn)
    unfold gap at h
    rw [Int.floor_eq_iff]
    constructor
    · linarith [Int.floor_le (x + n * a)]
    · linarith
  rw [bit, bit, hf _ (min_le_right _ _), hf _ (min_le_left _ _)]

private def phases (a : ℝ) (tap : Fin m → ℕ) (v : Word m) :=
  {x | ∀ j, bit a x (tap j) = v j}

private theorem measurable_phases (v : Word m) : MeasurableSet (phases a tap v) := by
  unfold phases
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have h : MeasurableSet {x | bit a x (tap j) = true} := by
    simp only [bit, decide_eq_true_eq]
    exact measurableSet_eq_fun (((measurable_id.add_const _).floor).sub
      (measurable_id.add_const _).floor) measurable_const
  cases v j
  · simpa only [compl_ofPred, Bool.not_eq_true] using h.compl
  · exact h

private def cell (a : ℝ) (tap : Fin m → ℕ) (v : Word m) : ℝ → ℝ :=
  (phases a tap v).indicator 1

private theorem cell_integrable (v : Word m) : IntervalIntegrable (cell a tap v) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (integrableOn_const (by simp [Real.volume_Ioc])).indicator (measurable_phases v)

private theorem cell_pos (hm : 0 < m) {x : ℝ} {v : Word m} (hx : x ∈ phases a tap v) :
    0 < ∫ u in (0 : ℝ)..1, cell a tap v u := by
  have hp : Function.Periodic (cell a tap v) 1 := by
    intro t
    have ht : t + 1 ∈ phases a tap v ↔ t ∈ phases a tap v := by simp [phases, periodic]
    by_cases h : t ∈ phases a tap v <;> simp [cell, indicator, ht, h]
  obtain ⟨y, hy, hs⟩ := stable hm a x tap
  have he := hp.intervalIntegral_add_eq 0 x
  rw [zero_add] at he
  rw [he, intervalIntegral.integral_of_le (by linarith : x ≤ x + 1), cell,
    integral_indicator_one (measurable_phases _)]
  have hsub : Ioc x y ⊆ phases a tap v := fun u hu j ↦ (hs u hu j).trans (hx j)
  refine lt_of_lt_of_le ?_ (measureReal_mono hsub)
  rw [Measure.real, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right hy.2)]
  change 0 < volume.real (Ioc x y)
  rw [Real.volume_real_Ioc]
  exact lt_max_of_lt_left (sub_pos.mpr hy.1)

private theorem exhaust (hm : 0 < m) (hi : Function.Injective T) (h : ReadsAt T a tap)
    (x : ℝ) : ∃ i, x ∈ phases a tap (T i) := by
  classical
  have he : Finset.univ.image T = PatternSynthesis.language a tap := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i⟩
    · rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
      exact PatternSynthesis.card_language_le hm _ _
  have hit : (fun j ↦ bit a x (tap j)) ∈ Finset.univ.image T := by
    rw [he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, fun _ ↦ rfl⟩
  obtain ⟨i, -, e⟩ := Finset.mem_image.mp hit
  exact ⟨i, fun j ↦ congrFun e.symm j⟩

private def readOne (a x : ℝ) : ℝ := if bit a x 0 then 1 else 0

private theorem readOne_integral (ha : a ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, readOne a x) = a := by
  have h (x : ℝ) : readOne a x = a + (Int.fract x - Int.fract (x + a)) := by
    have hl := Int.floor_mono (show x ≤ x + a by linarith [ha.1])
    have hu := Int.floor_mono (show x + a ≤ x + 1 by linarith [ha.2])
    rw [Int.floor_add_one] at hu
    simp only [readOne, bit, Nat.zero_add, Nat.cast_zero, Nat.cast_one, one_mul, zero_mul, add_zero,
      decide_eq_true_eq, Int.fract]
    split
    · have he : (⌊x + a⌋ : ℝ) = ⌊x⌋ + (1 : ℝ) := by
        exact_mod_cast (show ⌊x + a⌋ = ⌊x⌋ + 1 by omega)
      linarith
    · rw [show ⌊x + a⌋ = ⌊x⌋ by omega]; ring
  have hf (c : ℝ) : IntervalIntegrable (fun x ↦ Int.fract (x + c)) volume 0 1 := by
    have h₁ : Monotone (fun x : ℝ ↦ x + c) := fun _ _ h ↦ add_le_add_left h _
    have h₂ : Monotone (fun x : ℝ ↦ (⌊x + c⌋ : ℝ)) :=
      fun _ _ h ↦ Int.cast_le.mpr (Int.floor_mono (h₁ h))
    exact h₁.intervalIntegrable.sub h₂.intervalIntegrable
  have h₀ : IntervalIntegrable Int.fract volume (0 : ℝ) 1 := by simpa using hf 0
  have hp : Function.Periodic (Int.fract : ℝ → ℝ) 1 := Int.fract_add_one
  simp_rw [h]
  rw [intervalIntegral.integral_add intervalIntegrable_const (h₀.sub (hf a)),
    intervalIntegral.integral_sub h₀ (hf a), intervalIntegral.integral_comp_add_right,
    zero_add, add_comm (1 : ℝ) a, hp.intervalIntegral_add_eq _ 0]
  simp

/-- The weights are the lengths of the phase cells. This uses no order on the
rows and no restriction on the real slope or the taps. -/
private theorem phase_mean (h : ReadsAt T a tap) (hm : 0 < m) (hi : Function.Injective T) :
    AtMean T (∫ x in (0 : ℝ)..1, readOne a x) := by
  have expansion (f : Word m → Bool) :
      (∑ i, if f (T i) then ∫ x in (0 : ℝ)..1, cell a tap (T i) x else 0) =
        ∫ x in (0 : ℝ)..1, (if f (fun j ↦ bit a x (tap j)) then (1 : ℝ) else 0) := by
    let g (i : Fin (2 * m)) := if f (T i) then cell a tap (T i) else 0
    have hg (i) (_ : i ∈ Finset.univ) : IntervalIntegrable (g i) volume 0 1 := by
      unfold g
      split
      · exact cell_integrable _
      · exact intervalIntegrable_const
    trans ∑ i, ∫ x in (0 : ℝ)..1, g i x
    · apply Finset.sum_congr rfl
      intro i _
      unfold g
      split <;> simp
    rw [← intervalIntegral.integral_finsetSum hg]
    apply intervalIntegral.integral_congr
    intro x _
    obtain ⟨k, hk⟩ := exhaust hm hi h x
    dsimp only
    rw [Finset.sum_eq_single k]
    · have e : (fun j ↦ bit a x (tap j)) = T k := funext hk
      cases hf : f (T k) <;> simp [g, cell, e, hf, hk]
    · intro i _ hn
      have hn' : x ∉ phases a tap (T i) := fun hx ↦
        hn (hi (funext fun j ↦ (hx j).symm.trans (hk j)))
      cases hf : f (T i) <;> simp [g, cell, hf, hn']
    · simp
  refine ⟨fun i ↦ ∫ x in (0 : ℝ)..1, cell a tap (T i) x,
    fun i ↦ ?_, ?_, fun j ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h i
    exact cell_pos hm (x := x) hx
  · simpa using expansion (fun _ ↦ true)
  · rw [expansion (fun v ↦ v j)]
    have hp : Function.Periodic (readOne a) 1 := fun x ↦ by simp [readOne, periodic]
    have he (x : ℝ) : bit a x (tap j) = bit a (x + tap j * a) 0 := by
      simpa using PatternSynthesis.bit_shift a x (tap j) 0
    simp_rw [he]
    change (∫ x in (0 : ℝ)..1, readOne a (x + tap j * a)) = _
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ),
      hp.intervalIntegral_add_eq _ 0, zero_add]

theorem ReadsAt.balanced (h : ReadsAt T a tap) (hm : 0 < m) (hi : Function.Injective T) :
    Balanced T := ⟨_, phase_mean h hm hi⟩

theorem ReadsAt.atMean (h : ReadsAt T a tap) (hm : 0 < m) (hi : Function.Injective T)
    (ha : a ∈ Icc (0 : ℝ) 1) : AtMean T a := by
  simpa only [readOne_integral ha] using phase_mean h hm hi

end TDCSG.Tiling.ArcTest
