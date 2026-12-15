/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.DriftIndices

/-!
# A wider signed drift window for independent phases
-/

@[expose] public noncomputable section

namespace TDCSG.Smoothing.DriftWindow

open Finset CollarTransport SlowResonance DriftIndices
  Walls.EdgeCrossover Walls.IndexedPulse Walls.PulseDuration

/-- The two long edges can first interfere at different separations for the two signs. -/
def edgeSpan (t : ℕ) (d : ℝ) : ℝ := if d < 0 then 8 * t + 3 else 8 * t - 3

/-- Center the long phase between the two relevant extreme ticks. -/
def edgePhase (t : ℕ) (d : ℝ) : ℝ := 347 / 50 - (8 * t + 5) * d / 16

private theorem shortFlags {d : ℝ} {J i : ℕ} (hJ : J % 8 = 6)
    (hd : |d| ≤ 1) (hs : (J : ℝ) * |d| / 8 < 1 / 5) (hi : i ≤ J) :
    short d (earlyRise J d) i = (pulse 4 2 2 i && !decide (d < 0 ∧ i = J)) := by
  rw [short, (logistic (w := 9 / 25) (by norm_num) (by norm_num) hd (earlyRise J d) 0).1]
  have hi' : (i : ℝ) ≤ J := by exact_mod_cast hi
  have hJ' : (6 : ℝ) ≤ J := by exact_mod_cast (show 6 ≤ J by omega)
  have h₀ := Nat.cast_nonneg (α := ℝ) i
  have he := mul_le_mul_of_nonneg_right hi' (abs_nonneg d)
  apply short_witness hJ
  · unfold earlyRise
    rcases lt_or_ge d 0 with hn|hn
    · rw [abs_of_neg hn] at he hs
      rw [min_eq_left hn.le]
      linarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ J - 1 / 2 by linarith) hn.le]
    rw [min_eq_right hn]
    linarith [mul_nonneg h₀ hn]
  · unfold earlyRise
    rcases lt_or_ge d 0 with hn|hn
    · rw [abs_of_neg hn] at hs
      rw [min_eq_left hn.le]
      linarith [mul_nonpos_of_nonneg_of_nonpos h₀ hn.le]
    rw [min_eq_right hn, abs_of_nonneg hn] at *
    linarith
  unfold earlyRise
  rcases lt_or_ge d 0 with hn|hn
  · rw [min_eq_left hn.le, and_iff_right hn]
    by_cases heq : i = J
    · simp only [heq, iff_true]
      linarith
    have : (i : ℝ) + 1 ≤ J := by exact_mod_cast (show i + 1 ≤ J by omega)
    simp only [heq, iff_false]
    intro hbad
    linarith [mul_le_mul_of_nonpos_right this hn.le]
  simp only [min_eq_right hn, hn.not_gt, false_and, iff_false]
  intro hbad
  linarith [mul_nonneg h₀ hn]

private theorem longFlags {t i : ℕ} {d : ℝ} (hd : |d| ≤ 1)
    (hs : (8 * t + 7 : ℝ) * |d| / 8 < 1 / 5)
    (he : edgeSpan t d * |d| / 8 < 3 / 25) (hi : i < 8 * t + 7) :
    long d (edgePhase t d) i = pulse 8 2 6 i := by
  rw [long, (logistic (w := 9 / 25) (by norm_num) (by norm_num) hd 0 (edgePhase t d)).2]
  let f := edgePhase t d - 7
  have h₀ := Nat.cast_nonneg (α := ℝ) i
  have hi' : (i : ℝ) ≤ 8 * t + 6 := by exact_mod_cast (show i ≤ 8 * t + 6 by omega)
  have hbound : |(i : ℝ) - (8 * t + 5) / 2| ≤ 8 * t + 7 := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) t]
  have hm := mul_le_mul_of_nonneg_right hbound (abs_nonneg d)
  rw [← abs_mul] at hm
  have h := abs_le.mp hm
  have hf : f + i * d / 8 = -3 / 50 + ((i : ℝ) - (8 * t + 5) / 2) * d / 8 := by
    dsimp [f, edgePhase]
    ring
  have hr := Nat.mod_lt (i + 7) (by decide : 0 < 8)
  have hb : (↑((i + 7) % 8) : ℝ) ≤ 7 := by exact_mod_cast (show (i + 7) % 8 ≤ 7 by omega)
  apply Bool.eq_iff_iff.mpr
  rw [local_hit (a := 7) (f := f) (by decide) 0 (by dsimp [f]; ring) d i
      (by norm_num; linarith [h.1]) (by linarith [h.2]),
    show pulse 8 2 6 i = decide ((i + 7) % 8 = 1 ∨ (i + 7) % 8 = 2) by
      simp only [pulse, decide_eq_decide]; omega]
  interval_cases hmod : (i + 7) % 8 <;> norm_num
  · have hlo : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    have hhi : (i : ℝ) ≤ 8 * t + 1 := by exact_mod_cast (show i ≤ 8 * t + 1 by omega)
    suffices f + i * d / 8 < 0 by intro hbad; linarith
    rw [hf]
    rcases lt_or_ge d 0 with hn|hn
    · simp [edgeSpan, hn, abs_of_neg hn] at he
      linarith [mul_le_mul_of_nonpos_right hlo hn.le]
    simp [edgeSpan, hn.not_gt, abs_of_nonneg hn] at he
    linarith [mul_le_mul_of_nonneg_right hhi hn]
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have hlo : (4 : ℝ) ≤ i := by exact_mod_cast (show 4 ≤ i by omega)
    have hhi : (i : ℝ) ≤ 8 * t + 4 := by exact_mod_cast (show i ≤ 8 * t + 4 by omega)
    suffices -(3 / 25) < f + i * d / 8 by intro hbad; linarith
    rw [hf]
    rcases lt_or_ge d 0 with hn|hn
    · simp [edgeSpan, hn, abs_of_neg hn] at he
      linarith [mul_le_mul_of_nonpos_right hhi hn.le]
    simp [edgeSpan, hn.not_gt, abs_of_nonneg hn] at he
    linarith [mul_le_mul_of_nonneg_right hlo hn]
  all_goals intro hbad; linarith [h.1]


/-- The phase adjustment attains the signed minimum at the resonant length. -/
theorem minimum_blocks {t : ℕ} {d : ℝ}
    (hs : (8 * t + 7 : ℝ) * |d| / 8 < 1 / 5)
    (he : edgeSpan t d * |d| / 8 < 3 / 25) :
    IsLeast (Set.range fun p : ℝ × ℝ ↦ errors (8 * t + 7) (short d p.1) (long d p.2))
      (2 * t + if d < 0 then 0 else 1) := by
  let J := 8 * t + 6
  have hJ : J % 8 = 6 := by unfold J; omega
  have h₀ := Nat.cast_nonneg (α := ℝ) t
  have hd : |d| ≤ 1 := by nlinarith [abs_nonneg d]
  have hj : (J : ℝ) * |d| / 8 < 1 / 5 := by
    unfold J
    push_cast
    linarith [abs_nonneg d]
  constructor
  · refine ⟨(earlyRise J d, edgePhase t d), ?_⟩
    have hset :
        changes (J + 1) (short d (earlyRise J d)) (long d (edgePhase t d)) =
          changes (if d < 0 then J else J + 1) (pulse 4 2 2) (pulse 8 2 6) := by
      ext i
      by_cases hi : i ≤ J
      · simp only [changes, mem_filter, mem_range, shortFlags hJ hd hj hi,
          longFlags (i := i) hd hs he (by unfold J at hi; omega), show i < J + 1 by omega, true_and]
        by_cases heq : i = J
        · by_cases hn : d < 0 <;> simp [heq, hn, pulse, show (J + 6) % 8 = 4 by omega]
        by_cases hn : d < 0 <;> simp [hn, heq, hi, show i < J by omega]
      simp only [changes, mem_filter, mem_range]
      split_ifs <;> omega
    have h := congrArg Finset.card hset
    change errors (J + 1) (short d (earlyRise J d)) (long d (edgePhase t d)) =
      errors _ _ _ at h
    change errors (J + 1) (short d (earlyRise J d)) (long d (edgePhase t d)) = _
    rw [h, four_eight_witness]
    unfold J
    split_ifs <;> omega
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have hw : ∀ i < 8 * t + 7, |(i : ℝ) * d / 8| < 1 / 5 := by
    intro i hi
    have hi' : (i : ℝ) ≤ 8 * t + 7 := by exact_mod_cast (show i ≤ 8 * t + 7 by omega)
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [mul_le_mul_of_nonneg_right hi' (abs_nonneg d)]
  simpa using lower_blocks (.inl rfl) hd hw x y

/-- The signed cutoff persists while the long phase fits between the two extreme edges. -/
theorem signed_cutoff {t L : ℕ} {d : ℝ}
    (hs : (8 * t + 7 : ℝ) * |d| / 8 < 1 / 5)
    (he : edgeSpan t d * |d| / 8 < 3 / 25) :
    ambiguous (9 / 25) d L t ↔ L < 8 * t + (if d < 0 then 8 else 7) := by
  let J := 8 * t + 6
  have hJ : J % 8 = 6 := by unfold J; omega
  have h₀ : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd : |d| ≤ 1 := by nlinarith [abs_nonneg d]
  have hj : (J : ℝ) * |d| / 8 < 1 / 5 := by
    unfold J
    push_cast
    linarith [abs_nonneg d]
  constructor
  · rintro ⟨x, y, z, hx, hy⟩
    have h : errors L (short d x) (long d y) ≤ 2 * t := common_record_iff.mp ⟨z, hx, hy⟩
    let R : ℕ := if d < 0 then 8 else 7
    have hR : R = 7 ∨ R = 8 := by unfold R; split <;> simp
    have hw : ∀ i < 8 * t + R, |(i : ℝ) * d / 8| < 1 / 5 := by
      intro i hi
      have hi' : (i : ℝ) ≤ 8 * t + 7 := by exact_mod_cast (show i ≤ 8 * t + 7 by omega)
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith [mul_le_mul_of_nonneg_right hi' (abs_nonneg d)]
    by_contra! hbad
    have hm := (lower_blocks hR hd hw x y).trans ((errors_mono hbad _ _).trans h)
    unfold R at hm
    by_cases hn : d < 0 <;> simp [hn] at hm
  intro hl
  refine ⟨earlyRise J d, edgePhase t d, common_record_iff.mpr ?_⟩
  apply le_trans _ (show errors J (pulse 4 2 2) (pulse 8 2 6) ≤ 2 * t by
    rw [four_eight_witness]; unfold J; omega)
  apply card_le_card
  intro i hi
  obtain ⟨hi, he'⟩ := mem_filter.mp hi
  rw [mem_range] at hi
  have hi' : i ≤ J := by unfold J; split_ifs at hl <;> omega
  change short d (earlyRise J d) i ≠ long d (edgePhase t d) i at he'
  rw [shortFlags hJ hd hj hi', longFlags hd hs he (by unfold J at hi'; omega)] at he'
  by_cases heq : i = J
  · have hn : d < 0 := by
      by_contra h
      rw [ite_eq_right h] at hl
      unfold J at heq
      omega
    simp [hn, heq, pulse, show (J + 6) % 8 = 4 by omega] at he'
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa [heq] using he'⟩

/-- The previous strict sweep bound also gives the cutoff at equality. -/
theorem signed_cutoff_endpoint {t L : ℕ} {d : ℝ}
    (he : (8 * t + 6 : ℝ) * |d| / 8 = 3 / 25) :
    ambiguous (9 / 25) d L t ↔ L < 8 * t + (if d < 0 then 8 else 7) := by
  have h₀ : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd : |d| ≤ 4 / 25 := by nlinarith [abs_nonneg d]
  have hd' : 0 < |d| := by
    by_contra! h
    have hz : |d| = 0 := le_antisymm h (abs_nonneg d)
    norm_num [hz] at he
  apply signed_cutoff
  · linarith
  unfold edgeSpan
  split_ifs <;> linarith

end TDCSG.Smoothing.DriftWindow
