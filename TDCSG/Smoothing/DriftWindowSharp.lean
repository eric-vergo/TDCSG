/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.DriftWindow

/-!
# Sharpness at three substitutions
-/

@[expose] public noncomputable section

namespace TDCSG.Smoothing.DriftWindow

open Finset CollarTransport SlowResonance DriftIndices Walls.IndexedPulse Walls.PulseDuration

private def lastLength (neg : Bool) : ℕ := if neg then 30 else 29

private def riseTick (b : ℕ) (neg : Bool) : ℕ :=
  if neg then (8 - b) % 8 else 28 - (28 + b) % 8

private def fallTick (b : ℕ) (neg : Bool) : ℕ :=
  if neg then 29 - (29 + b + 5) % 8 else (11 - b) % 8

private def gap (b : ℕ) (neg : Bool) : ℕ :=
  if neg then fallTick b neg - riseTick b neg else riseTick b neg - fallTick b neg

private def mismatchCount (a b : ℕ) (rise neg : Bool) (k : ℕ) (extra : Option ℕ) : ℕ :=
  count (lastLength neg) fun i ↦
    let r := (i + b) % 8
    ((r != 0 && r != 3) || some i == extra) &&
      (shortRow a rise ((i < k) == (rise == neg)) i !=
        (decide (r = 1 ∨ r = 2) || some i == extra))

private theorem tick_spec (b : Fin 8) (neg : Bool) :
    riseTick b neg < lastLength neg ∧ fallTick b neg < lastLength neg ∧
    (riseTick b neg + b) % 8 = 0 ∧ (fallTick b neg + b) % 8 = 3 ∧
    gap b neg + (if neg then riseTick b neg else fallTick b neg) =
      (if neg then fallTick b neg else riseTick b neg) := by
  revert b neg
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Evaluate the finite registration and switch table in the kernel.
private theorem finite_check (a : Fin 4) (b : Fin 8) (rise neg : Bool) (k : Fin 32) :
    7 ≤ mismatchCount a b rise neg k none ∨
      (if neg then 27 else 21) ≤ gap b neg ∧
      7 ≤ mismatchCount a b rise neg k (some (riseTick b neg)) ∧
      7 ≤ mismatchCount a b rise neg k (some (fallTick b neg)) := by
  revert a b rise neg k
  decide +kernel

private theorem longRegistration {d y : ℝ} {L : ℕ} (hd : |d| ≤ 1)
    (hs : ∀ i < L, |(i : ℝ) * d / 8| < 1 / 5) :
    ∃ (b : Fin 8) (f : ℝ), ∀ i < L,
      long d y i = true ↔
        let r := (i + b) % 8
        r = 1 ∨ r = 2 ∨ (r = 0 ∧ 0 ≤ f + i * d / 8) ∨
          (r = 3 ∧ f + i * d / 8 ≤ -(3 / 25)) := by
  obtain ⟨b, f, m, hl, hu, hy⟩ := register (by decide : 0 < 8) y (-1 / 2)
  refine ⟨b, f, fun i hi ↦ ?_⟩
  have hr := Nat.mod_lt (i + b.val) (by decide : 0 < 8)
  have hb : (↑((i + b.val) % 8) : ℝ) ≤ 7 := by
    exact_mod_cast (show (i + b.val) % 8 ≤ 7 by omega)
  have hh := abs_lt.mp (hs i hi)
  rw [long, (logistic (w := 9 / 25) (by norm_num) (by norm_num) hd 0 y).2,
    local_hit (by decide) m hy d i (by norm_num; linarith) (by norm_num; linarith)]
  dsimp only
  interval_cases (i + b.val) % 8 <;> norm_num
  all_goals first
    | (intro hh'; linarith [hh.1, hh.2])
    | (constructor <;> linarith [hh.1, hh.2])
    | (constructor
       · exact fun h ↦ by linarith [h.2]
       · intro h
         exact ⟨by linarith [hh.1], by linarith⟩)

/-- For budget three the signed cutoff first shortens when the two extreme edges meet. -/
theorem sharp_three {d : ℝ} (hs : (31 : ℝ) * |d| / 8 < 1 / 5)
    (he : 3 / 25 ≤ edgeSpan 3 d * |d| / 8) :
    ¬ ambiguous (9 / 25) d (if d < 0 then 30 else 29) 3 := by
  have hd : |d| ≤ 1 := by linarith
  let neg := decide (d < 0)
  let L := lastLength neg
  have hL : L = (if d < 0 then 30 else 29) := by simp [L, lastLength, neg]
  rw [← hL]
  have hL' : L ≤ 31 := by unfold L lastLength; split <;> decide
  have hw : ∀ i < L, |(i : ℝ) * d / 8| < 1 / 5 := by
    intro i hi
    have hi' : (i : ℝ) ≤ 31 := by exact_mod_cast (show i ≤ 31 by omega)
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [mul_le_mul_of_nonneg_right hi' (abs_nonneg d)]
  rintro ⟨x, y, z, hx, hy⟩
  have h : errors L (short d x) (long d y) ≤ 6 := common_record_iff.mp ⟨z, hx, hy⟩
  obtain ⟨a, r, k, ha⟩ := short_rows hd hw x
  obtain ⟨b, f, hb⟩ := longRegistration (y := y) hd hw
  have hcompare (extra : Option ℕ) (hextra : ∀ i, some i = extra → long d y i = true) :
      mismatchCount a b r neg k extra ≤ errors L (short d x) (long d y) := by
    unfold mismatchCount count errors
    apply card_le_card
    intro i hi
    obtain ⟨hi, hm⟩ := mem_filter.mp hi
    have hi' : i < L := mem_range.mp hi
    change _ = true at hm
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hm
    refine mem_filter.mpr ⟨hi, ?_⟩
    rw [ha i hi']
    convert hm.2 using 1
    apply Bool.eq_iff_iff.mpr
    rw [hb i hi']
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    rcases hm.1 with hs|hs
    · constructor
      · rintro (hr|hr|hr|hr)
        · exact .inl (.inl hr)
        · exact .inl (.inr hr)
        · exact (hs.1 hr.1).elim
        · exact (hs.2 hr.1).elim
      · rintro ((hr|hr)|hr)
        · exact .inl hr
        · exact .inr (.inl hr)
        · exact (hb i hi').mp (hextra i hr)
    · exact iff_of_true ((hb i hi').mp (hextra i hs)) (.inr hs)
  let u := riseTick b neg
  let v := fallTick b neg
  have ht := tick_spec b neg
  have hu : u < L := ht.1
  have hv : v < L := ht.2.1
  have hstep : (gap b neg : ℝ) * |d| / 8 ≤
      ((u : ℝ) - v) * d / 8 := by
    rcases lt_or_ge d 0 with hn|hn
    · have hg : (gap b neg : ℝ) + u = v := by
        exact_mod_cast (show gap b neg + u = v by simpa [neg, hn, u, v] using ht.2.2.2.2)
      rw [abs_of_neg hn]
      nlinarith
    have hg : (gap b neg : ℝ) + v = u := by
      exact_mod_cast (show gap b neg + v = u by simpa [neg, hn.not_gt, u, v] using ht.2.2.2.2)
    rw [abs_of_nonneg hn]
    nlinarith
  rcases finite_check a b r neg ⟨k, by omega⟩ with hc|hc
  · have hh := hcompare none (by simp)
    have hc' : 7 ≤ mismatchCount a b r neg k none := hc
    omega
  have hspan : edgeSpan 3 d ≤ (gap b neg : ℝ) := by
    unfold edgeSpan
    by_cases hn : d < 0
    · norm_num [neg, hn] at hc ⊢
      exact_mod_cast hc.1
    · norm_num [neg, hn] at hc ⊢
      exact_mod_cast hc.1
  have hgap : (3 / 25 : ℝ) ≤ ((u : ℝ) - v) * d / 8 :=
    he.trans ((by gcongr : edgeSpan 3 d * |d| / 8 ≤ (gap b neg : ℝ) * |d| / 8).trans hstep)
  by_cases hz : 0 ≤ f + u * d / 8
  · have hhit : long d y u = true := (hb u hu).mpr (.inr (.inr (.inl ⟨ht.2.2.1, hz⟩)))
    have hh := hcompare (some u) (by simpa)
    have hh' : 7 ≤ mismatchCount a b r neg k (some u) := hc.2.1
    omega
  have hhit : long d y v = true := (hb v hv).mpr (.inr (.inr (.inr ⟨ht.2.2.2.1, by linarith⟩)))
  have hh := hcompare (some v) (by simpa)
  have hh' : 7 ≤ mismatchCount a b r neg k (some v) := hc.2.2
  omega


set_option maxRecDepth 2048 in
private theorem thresholdWitness {d : ℝ} (hd : d = -8 / 225 ∨ d = 8 / 175) :
    ambiguous (9 / 25) d (if d < 0 then 29 else 28) 3 := by
  rcases hd with rfl | rfl
  · have hneg : (-8 / 225 : ℝ) < 0 := by norm_num
    rw [ite_eq_left hneg]
    refine ⟨2 / 225, 76 / 75, common_record_iff.mpr ?_⟩
    change errors 29 (short (-8 / 225) (2 / 225)) (long (-8 / 225) (76 / 75)) ≤ 6
    rw [short, long,
      (logistic (w := 9 / 25) (by norm_num) (by norm_num) (by norm_num)
        (2 / 225) (76 / 75)).1,
      (logistic (w := 9 / 25) (by norm_num) (by norm_num) (by norm_num)
        (2 / 225) (76 / 75)).2]
    have hset : {i ∈ range 29 | signal (9 / 25) (2 / 225) (-8 / 225) 4 i ≠
        signal (9 / 25) (76 / 75) (-8 / 225) 8 i} = ({5, 8, 13, 16, 21, 24} : Finset ℕ) := by
      ext i
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      by_cases hi : i < 29
      · interval_cases i <;> norm_num [signal, bit, Int.fract]
      omega
    unfold errors
    rw [hset]
    decide
  · have hpos : ¬ (8 / 175 : ℝ) < 0 := by norm_num
    rw [ite_eq_right hpos]
    refine ⟨74 / 175, 324 / 175, common_record_iff.mpr ?_⟩
    change errors 28 (short (8 / 175) (74 / 175)) (long (8 / 175) (324 / 175)) ≤ 6
    rw [short, long,
      (logistic (w := 9 / 25) (by norm_num) (by norm_num) (by norm_num)
        (74 / 175) (324 / 175)).1,
      (logistic (w := 9 / 25) (by norm_num) (by norm_num) (by norm_num)
        (74 / 175) (324 / 175)).2]
    have hset : {i ∈ range 28 | signal (9 / 25) (74 / 175) (8 / 175) 4 i ≠
        signal (9 / 25) (324 / 175) (8 / 175) 8 i} = ({4, 7, 12, 15, 20, 23} : Finset ℕ) := by
      ext i
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      by_cases hi : i < 28
      · interval_cases i <;> norm_num [signal, bit, Int.fract]
      omega
    unfold errors
    rw [hset]
    decide

/-- At the first breakdown the sufficient length falls by two, for either sign. -/
theorem cutoff_at_breakdown_three {d : ℝ} {L : ℕ} (hd : d = -8 / 225 ∨ d = 8 / 175) :
    ambiguous (9 / 25) d L 3 ↔ L < (if d < 0 then 30 else 29) := by
  have hs : (31 : ℝ) * |d| / 8 < 1 / 5 := by rcases hd with rfl | rfl <;> norm_num
  have he : 3 / 25 ≤ edgeSpan 3 d * |d| / 8 := by
    rcases hd with rfl | rfl <;> norm_num [edgeSpan]
  constructor
  · rintro ⟨x, y, z, hx, hy⟩
    by_contra! hbad
    refine sharp_three hs he ⟨x, y, z, ?_, ?_⟩
    · exact (errors_mono hbad _ _).trans hx
    exact (errors_mono hbad _ _).trans hy
  intro hl
  obtain ⟨x, y, z, hx, hy⟩ := thresholdWitness hd
  have hle : L ≤ (if d < 0 then 29 else 28) := by split_ifs at hl ⊢ <;> omega
  exact ⟨x, y, z, (errors_mono hle _ _).trans hx, (errors_mono hle _ _).trans hy⟩


set_option maxRecDepth 2048 in
/-- The original long phase acquires an extra disagreement before the independent optimum
does, for either sign. -/
theorem old_registration_three :
    indices (-6 / 175) (earlyRise 30 (-6 / 175)) (middleOffset 30 (-6 / 175)) =
      {1, 6, 7, 14, 15, 22, 23} ∧
    changes 30 (short (12 / 275) (earlyRise 30 (12 / 275)))
      (long (12 / 275) (middleOffset 30 (12 / 275))) = {4, 6, 7, 14, 15, 22, 23} := by
  constructor
  · unfold indices changes short long
    rw [(logistic (w := 9 / 25) (by norm_num) (by norm_num) (by norm_num)
        (earlyRise 30 (-6 / 175)) (middleOffset 30 (-6 / 175))).1,
      (logistic (w := 9 / 25) (by norm_num) (by norm_num) (by norm_num)
        (earlyRise 30 (-6 / 175)) (middleOffset 30 (-6 / 175))).2]
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    by_cases hi : i < 31
    · interval_cases i <;> norm_num [signal, bit, Int.fract, earlyRise, middleOffset, min_def]
    omega
  · unfold changes short long
    rw [(logistic (w := 9 / 25) (by norm_num) (by norm_num) (by norm_num)
        (earlyRise 30 (12 / 275)) (middleOffset 30 (12 / 275))).1,
      (logistic (w := 9 / 25) (by norm_num) (by norm_num) (by norm_num)
        (earlyRise 30 (12 / 275)) (middleOffset 30 (12 / 275))).2]
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    by_cases hi : i < 30
    · interval_cases i <;> norm_num [signal, bit, Int.fract, earlyRise, middleOffset, min_def]
    omega

end TDCSG.Smoothing.DriftWindow
