/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Smoothing.DriftIndicesBlocks
public import TDCSG.Walls.IndexedPulse

/-!
# Sharp signed drift cutoff for the calibrated three/six pair
-/

@[expose] public noncomputable section

namespace TDCSG.Smoothing.DriftIndices

open Finset CollarTransport SlowResonance Walls.EdgeCrossover Walls.IndexedPulse Walls.PulseDuration

variable {d x y f : ℝ} {a b i p : ℕ}

/-- Register a real phase by a residue and an offset in a chosen unit interval. -/
theorem register (hp : 0 < p) (x c : ℝ) :
    ∃ (a : Fin p) (f : ℝ) (m : ℤ), c ≤ f ∧ f < c + 1 ∧
      x = a.val + f + (p : ℝ) * m := by
  let n := ⌊x - c⌋
  have hn := Int.emod_nonneg n (show (p : ℤ) ≠ 0 by omega)
  have hn' := Int.emod_lt_of_pos n (show (0 : ℤ) < p by omega)
  refine ⟨⟨(n % p).toNat, by omega⟩, x - n, n / p, ?_, ?_, ?_⟩
  · linarith [show (n : ℝ) ≤ x - c from Int.floor_le _]
  · linarith [show x - c < n + 1 from Int.lt_floor_add_one _]
  have he : ((n % p).toNat : ℝ) + p * (↑(n / p) : ℝ) = n := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
    exact_mod_cast Int.emod_add_mul_ediv n (↑p)
  dsimp
  linarith

/-- Read a closed-arc hit from its registered local coordinate. -/
theorem local_hit (hp : 0 < p) (m : ℤ)
    (hx : x = a + f + p * (m : ℝ)) (d : ℝ) (i : ℕ)
    (hl : -(p : ℝ) / 2 < f + i * d / 8)
    (hu : ↑((i + a) % p) + (f + i * d / 8) < p) :
    signal (9 / 25) x d p i = true ↔
      0 ≤ ↑((i + a) % p) + (f + i * d / 8) ∧
        ↑((i + a) % p) + (f + i * d / 8) ≤ p * (9 / 25 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have he : (i : ℝ) + a = ↑((i + a) % p) + p * (↑((i + a) / p) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div (i + a) p).symm
  let u := ↑((i + a) % p) + (f + i * d / 8)
  simp only [signal, bit, decide_eq_true_eq]
  rw [show (x + i * (1 + d / 8)) / p = u / p + ↑(m + ↑((i + a) / p) : ℤ) by
    unfold u; rw [Int.cast_add, Int.cast_natCast]; field_simp; linarith, Int.fract_add_intCast]
  by_cases hu' : 0 ≤ u
  · rw [Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hp').mpr hu⟩,
      div_le_iff₀ hp', mul_comm (9 / 25 : ℝ), and_iff_right hu']
  have hn : -(1 / 2 : ℝ) < u / p := by
    rw [lt_div_iff₀ hp']
    unfold u
    linarith [Nat.cast_nonneg (α := ℝ) ((i + a) % p)]
  have hm := div_neg_of_neg_of_pos (lt_of_not_ge hu') hp'
  rw [← Int.fract_add_one, Int.fract_eq_self.mpr (by constructor <;> linarith)]
  exact iff_of_false (by linarith) (fun h ↦ hu' h.1)

private theorem displacement (hd : |d| < 4 / 125) (hi : i < 31) :
    |(i : ℝ) * d / 8| < 3 / 25 := by
  have hi' : (i : ℝ) ≤ 30 := by exact_mod_cast (show i ≤ 30 by omega)
  rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  nlinarith [abs_nonneg d]

private theorem calibrated (hd : |d| < 4 / 125) (x y : ℝ) :
    short d x = signal (9 / 25) x d 4 ∧ long d y = signal (9 / 25) y d 8 :=
  logistic (by norm_num) (by norm_num) (by linarith) x y

private theorem near_rise (m : ℤ) (hx : x = a + f + 4 * (m : ℝ))
    (hl : -1 / 2 < f + i * d / 8) (hu : f + i * d / 8 ≤ 11 / 25) :
    signal (9 / 25) x d 4 i = shortRow a true (decide (0 ≤ f + i * d / 8)) i := by
  have hr := Nat.mod_lt (i + a) (by decide : 0 < 4)
  have h := local_hit (a := a) (p := 4) (by decide) m
    (f := f) (x := x) (by norm_num; exact hx) d i
    (by norm_num; linarith) (by
      have : (↑((i + a) % 4) : ℝ) ≤ 3 := by exact_mod_cast (show (i + a) % 4 ≤ 3 by omega)
      norm_num; linarith)
  apply Bool.eq_iff_iff.mpr
  rw [h]
  unfold shortRow
  interval_cases (i + a) % 4 <;> norm_num <;> try constructor
  all_goals intros
  all_goals linarith

private theorem near_fall (m : ℤ) (hx : x = a + f + 4 * (m : ℝ))
    (hl : 0 < f + i * d / 8) (hu : f + i * d / 8 < 1) :
    signal (9 / 25) x d 4 i = shortRow a false (decide (f + i * d / 8 ≤ 11 / 25)) i := by
  have hr := Nat.mod_lt (i + a) (by decide : 0 < 4)
  have h := local_hit (a := a) (p := 4) (by decide) m
    (f := f) (x := x) (by norm_num; exact hx) d i
    (by norm_num; linarith) (by
      have : (↑((i + a) % 4) : ℝ) ≤ 3 := by exact_mod_cast (show (i + a) % 4 ≤ 3 by omega)
      norm_num; linarith)
  apply Bool.eq_iff_iff.mpr
  rw [h]
  unfold shortRow
  interval_cases (i + a) % 4 <;> norm_num <;> try constructor
  all_goals intros; try constructor
  all_goals linarith

private theorem long_rows {L : ℕ} (hd : |d| ≤ 1)
    (hsweep : ∀ i < L, |(i : ℝ) * d / 8| < 1 / 5) (y : ℝ) :
    ∃ b : Fin 8, ∀ i < L, (i + b.val) % 8 % 4 < 2 →
      long d y i = decide ((i + b.val) % 8 < 2) := by
  obtain ⟨b, f, m, hl, hu, hx⟩ := register (by decide : 0 < 8) y (1 / 5)
  refine ⟨b, fun i hi hr ↦ ?_⟩
  have hs : (i + b.val) % 8 ≤ 5 := by omega
  have hs' : (↑((i + b.val) % 8) : ℝ) ≤ 5 := by exact_mod_cast hs
  have h := abs_lt.mp (hsweep i hi)
  unfold long
  rw [(logistic (w := 9 / 25) (by norm_num) (by norm_num) hd 0 y).2]
  apply Bool.eq_iff_iff.mpr
  rw [local_hit (by decide : 0 < 8) m hx d i (by norm_num; linarith)
    (by norm_num; linarith), decide_eq_true_eq]
  have he : ((i + b.val) % 8 < 2) ∨ 4 ≤ (i + b.val) % 8 := by omega
  rcases he with he|he
  · have : (↑((i + b.val) % 8) : ℝ) ≤ 1 := by exact_mod_cast (show (i + b.val) % 8 ≤ 1 by omega)
    have := Nat.cast_nonneg (α := ℝ) ((i + b.val) % 8)
    rw [iff_true_intro he]
    norm_num
    constructor <;> linarith
  have : (4 : ℝ) ≤ ↑((i + b.val) % 8) := by exact_mod_cast he
  norm_num
  constructor
  · intro h'
    exfalso
    linarith
  · omega

private theorem one_cut (L : ℕ) (g : ℕ → Bool) (v : Bool)
    (hm : ∀ i j : ℕ, i ≤ j → g j = v → g i = v) :
    ∃ k : Fin (L + 1), ∀ i < L, g i = ((i < k.val) == v) := by
  have h : ∃ i, L ≤ i ∨ g i ≠ v := ⟨L, .inl le_rfl⟩
  have hk := Nat.find_min' h (m := L) (.inl le_rfl)
  refine ⟨⟨Nat.find h, by omega⟩, fun i hi ↦ ?_⟩
  by_cases he : i < Nat.find h
  · have he' : g i = v := by by_contra hn; exact Nat.find_min h he (.inr hn)
    simp [he, he']
  have he' : g i ≠ v := by
    intro h'
    exact (Nat.find_spec h).elim (by omega) (fun hn ↦ hn (hm _ _ (by omega) h'))
  simp [he]
  cases v <;> cases heq : g i <;> simp_all

/-- In a small sweep, the short record has a single possible edge crossing. -/
theorem short_rows {L : ℕ} (hd : |d| ≤ 1)
    (hsweep : ∀ i < L, |(i : ℝ) * d / 8| < 1 / 5) (x : ℝ) :
    ∃ (a : Fin 4) (rise : Bool) (k : Fin (L + 1)), ∀ i < L,
      short d x i = shortRow a rise ((i < k.val) == (rise == decide (d < 0))) i := by
  obtain ⟨a, f, m, hl, hu, hx⟩ := register (by decide : 0 < 4) x (-1 / 5)
  norm_num at hx
  unfold short
  rw [(logistic (w := 9 / 25) (by norm_num) (by norm_num) hd x 0).1]
  rcases le_or_gt f (1 / 5) with hs|hs
  · obtain ⟨k, hk⟩ := one_cut L (fun i ↦ decide (0 ≤ f + i * d / 8)) (true == decide (d < 0)) (by
      intro i j hij
      have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      by_cases hn : d < 0
      · simp only [hn, decide_true, Bool.true_beq, decide_eq_true_eq]
        intro h
        linarith [mul_le_mul_of_nonpos_right hij' hn.le]
      simp only [hn, decide_false, Bool.true_beq, decide_eq_false_iff_not]
      intro h
      linarith [mul_le_mul_of_nonneg_right hij' (le_of_not_gt hn)])
    refine ⟨a, true, k, fun i hi ↦ ?_⟩
    have h := abs_lt.mp (hsweep i hi)
    rw [← hk i hi, near_rise m hx (by linarith) (by linarith)]
  obtain ⟨k, hk⟩ := one_cut L (fun i ↦ decide (f + i * d / 8 ≤ 11 / 25))
    (false == decide (d < 0)) (by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    by_cases hn : d < 0
    · simp only [hn, decide_true, Bool.false_beq, Bool.not_true, decide_eq_false_iff_not]
      intro h
      linarith [mul_le_mul_of_nonpos_right hij' hn.le]
    simp only [hn, decide_false, Bool.false_beq, Bool.not_false, decide_eq_true_eq]
    intro h
    linarith [mul_le_mul_of_nonneg_right hij' (le_of_not_gt hn)])
  refine ⟨a, false, k, fun i hi ↦ ?_⟩
  have h := abs_lt.mp (hsweep i hi)
  rw [← hk i hi, near_fall m hx (by linarith) (by linarith)]

/-- Forced disagreements throughout a bounded sweep. -/
theorem lower_blocks {t L : ℕ} (hL : L = 7 ∨ L = 8) (hd : |d| ≤ 1)
    (hsweep : ∀ i < 8 * t + L, |(i : ℝ) * d / 8| < 1 / 5) (x y : ℝ) :
    2 * t + (if d < 0 ∧ L = 7 then 0 else 1) ≤
      errors (8 * t + L) (short d x) (long d y) := by
  obtain ⟨a, r, k, hx⟩ := short_rows hd hsweep x
  obtain ⟨b, hy⟩ := long_rows hd hsweep y
  have h := peel a b r (decide (d < 0)) t k L hL
  simp only [decide_eq_true_eq] at h
  apply h.trans
  unfold tally count errors
  apply card_le_card
  intro i hi
  obtain ⟨hi, hg⟩ := mem_filter.mp hi
  simp only [forced, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hg
  refine mem_filter.mpr ⟨hi, ?_⟩
  rw [hx i (mem_range.mp hi), hy i (mem_range.mp hi) hg.1]
  exact hg.2

/-- The sign matters even with independent, unrestricted starting angles. -/
theorem lower (hd : |d| < 4 / 125) (x y : ℝ) :
    (if d < 0 then 6 else 7) ≤ #(indices d x y) := by
  have h := lower_blocks (d := d) (t := 3) (L := 7) (.inl rfl) (by linarith)
    (fun i hi ↦ (displacement hd hi).trans (by norm_num)) x y
  change (if d < 0 then 6 else 7) ≤ errors (8 * 3 + 7) (short d x) (long d y)
  by_cases hn : d < 0 <;> simpa [hn] using h

private theorem long_witness (hy : -(3 / 25) < y - 7 + i * d / 8) (hy' : y - 7 + i * d / 8 < 0) :
    signal (9 / 25) y d 8 i = pulse 8 2 6 i := by
  have hr := Nat.mod_lt (i + 7) (by decide : 0 < 8)
  have h := local_hit (a := 7) (p := 8) (by decide) 0
    (f := y - 7) (x := y) (by norm_num) d i
    (by norm_num; linarith) (by
      have : (↑((i + 7) % 8) : ℝ) ≤ 7 := by exact_mod_cast (show (i + 7) % 8 ≤ 7 by omega)
      norm_num; linarith)
  apply Bool.eq_iff_iff.mpr
  rw [h, show pulse 8 2 6 i = decide ((i + 7) % 8 = 1 ∨ (i + 7) % 8 = 2) by
    simp only [pulse, decide_eq_decide]; omega]
  interval_cases (i + 7) % 8 <;> norm_num <;> try constructor
  all_goals intros; linarith

/-- The registered short row loses its terminal hit exactly when the terminal offset is negative. -/
theorem short_witness {J : ℕ} (hJ : J % 8 = 6)
    (hl : -1 / 2 < x - 2 + i * d / 8) (hu : x - 2 + i * d / 8 ≤ 11 / 25)
    (hz : x - 2 + i * d / 8 < 0 ↔ d < 0 ∧ i = J) :
    signal (9 / 25) x d 4 i = (pulse 4 2 2 i && !decide (d < 0 ∧ i = J)) := by
  rw [near_rise (a := 2) (f := x - 2) 0 (by norm_num) hl hu]
  by_cases hi : d < 0 ∧ i = J
  · simp [shortRow, pulse, hi.2, hi.1, show (J + 2) % 4 = 0 by omega]
    simpa [hi.2] using hz.mpr hi
  apply Bool.eq_iff_iff.mpr
  simp [shortRow, le_of_not_gt (mt hz.mp hi), hi, pulse]
  omega

/-- Witness phases up to the terminal even tick. -/
def earlyRise (J : ℕ) (d : ℝ) := 2 - (J - 1 / 2 : ℝ) * min d 0 / 8

def middleOffset (J : ℕ) (d : ℝ) := 347 / 50 - J * d / 16

variable {J : ℕ}

private theorem speed_bound (hJ : J % 8 = 6) (hd : J * |d| / 8 < 3 / 25) :
    |d| < 4 / 25 := by
  have : (6 : ℝ) ≤ J := by exact_mod_cast (show 6 ≤ J by omega)
  nlinarith [abs_nonneg d]

theorem terminal_flags (hJ : J % 8 = 6) (hd : J * |d| / 8 < 3 / 25) (hi : i ≤ J) :
    short d (earlyRise J d) i = (pulse 4 2 2 i && !decide (d < 0 ∧ i = J)) ∧
    long d (middleOffset J d) i = pulse 8 2 6 i := by
  have hv := speed_bound hJ hd
  have hp := logistic (w := 9 / 25) (d := d) (by norm_num) (by norm_num)
    (by linarith) (earlyRise J d) (middleOffset J d)
  unfold short long
  rw [hp.1, hp.2]
  have hi' : (i : ℝ) ≤ J := by exact_mod_cast hi
  have h₀ := Nat.cast_nonneg (α := ℝ) i
  have hj : (6 : ℝ) ≤ J := by exact_mod_cast (show 6 ≤ J by omega)
  have h : |(i : ℝ) * d / 8| < 3 / 25 := by
    rw [abs_div, abs_mul, abs_of_nonneg h₀, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    exact lt_of_le_of_lt (by gcongr) hd
  have h' := abs_lt.mp h
  constructor
  · apply short_witness hJ
    · unfold earlyRise
      linarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ J - 1 / 2 by linarith)
        (min_le_right d 0)]
    · unfold earlyRise
      rcases lt_or_ge d 0 with hn|hn
      · rw [min_eq_left hn.le]
        rw [abs_of_neg hn] at hd
        linarith
      rw [min_eq_right hn]
      linarith
    unfold earlyRise
    rcases lt_or_ge d 0 with hn|hn
    · rw [min_eq_left hn.le, and_iff_right hn]
      by_cases he : i = J
      · simp only [he, iff_true]
        linarith
      have : (i : ℝ) + 1 ≤ J := by exact_mod_cast (show i + 1 ≤ J by omega)
      simp only [he, iff_false]
      intro hbad
      linarith [mul_le_mul_of_nonpos_right this hn.le]
    simp only [min_eq_right hn, hn.not_gt, false_and, iff_false]
    intro hbad
    linarith [mul_nonneg h₀ hn]
  have he : |((i : ℝ) - J / 2) * d| < 12 / 25 := by
    rw [abs_mul]
    have : |(i : ℝ) - J / 2| ≤ J / 2 := by
      rw [abs_le]
      constructor <;> linarith
    linarith [mul_le_mul_of_nonneg_right this (abs_nonneg d)]
  rw [abs_lt] at he
  apply long_witness <;> unfold middleOffset <;> linarith


/-- The entire discrepancy set at the resonant cutoff, with the original labels. -/
theorem terminal_indices (hJ : J % 8 = 6) (hd : J * |d| / 8 < 3 / 25) :
    changes (J + 1) (short d (earlyRise J d)) (long d (middleOffset J d)) =
      changes (if d < 0 then J else J + 1) (pulse 4 2 2) (pulse 8 2 6) := by
  ext i
  by_cases hi : i ≤ J
  · simp only [changes, mem_filter, mem_range, (terminal_flags hJ hd hi).1,
      (terminal_flags hJ hd hi).2, show i < J + 1 by omega, true_and]
    by_cases he : i = J
    · by_cases hn : d < 0 <;> simp [he, hn, pulse, show (J + 6) % 8 = 4 by omega]
    by_cases hn : d < 0 <;> simp [hn, he, hi, show i < J by omega]
  simp only [changes, mem_filter, mem_range]
  split_ifs <;> omega

/-- The exact minimum at the resonant length for every budget. -/
theorem minimum_blocks {t : ℕ} (hd : (8 * t + 6 : ℝ) * |d| / 8 < 3 / 25) :
    IsLeast (Set.range fun p : ℝ × ℝ ↦ errors (8 * t + 7) (short d p.1) (long d p.2))
      (2 * t + if d < 0 then 0 else 1) := by
  let J := 8 * t + 6
  have hJ : J % 8 = 6 := by unfold J; omega
  have hd' : J * |d| / 8 < 3 / 25 := by unfold J; push_cast; exact hd
  constructor
  · refine ⟨(earlyRise J d, middleOffset J d), ?_⟩
    have he := congrArg Finset.card (terminal_indices hJ hd')
    change errors (J + 1) (short d (earlyRise J d)) (long d (middleOffset J d)) =
      errors _ _ _ at he
    dsimp only
    rw [he, four_eight_witness]
    unfold J
    split_ifs <;> omega
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have hs : ∀ i < 8 * t + 7, |(i : ℝ) * d / 8| < 1 / 5 := by
    intro i hi
    have hi' : (i : ℝ) ≤ J := by exact_mod_cast (show i ≤ J by unfold J; omega)
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [mul_le_mul_of_nonneg_right hi' (abs_nonneg d)]
  simpa using lower_blocks (.inl rfl) (by linarith [speed_bound hJ hd'] : |d| ≤ 1) hs x y

/-- First sufficient length for every substitution budget in a short signed sweep. -/
theorem signed_cutoff {t L : ℕ} (hd : (8 * t + 6 : ℝ) * |d| / 8 < 3 / 25) :
    ambiguous (9 / 25) d L t ↔ L < 8 * t + (if d < 0 then 8 else 7) := by
  let J := 8 * t + 6
  have hJ : J % 8 = 6 := by unfold J; omega
  have hd' : J * |d| / 8 < 3 / 25 := by unfold J; push_cast; exact hd
  have hv := speed_bound hJ hd'
  constructor
  · rintro ⟨x, y, z, hx, hy⟩
    have h : errors L (short d x) (long d y) ≤ 2 * t := common_record_iff.mp ⟨z, hx, hy⟩
    let R : ℕ := if d < 0 then 8 else 7
    have hR : R = 7 ∨ R = 8 := by unfold R; split <;> simp
    have hs : ∀ i < 8 * t + R, |(i : ℝ) * d / 8| < 1 / 5 := by
      intro i hi
      have hi' : (i : ℝ) ≤ J + 1 := by
        exact_mod_cast (show i ≤ J + 1 by unfold J; omega)
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith [mul_le_mul_of_nonneg_right hi' (abs_nonneg d)]
    by_contra! hbad
    have hm := (lower_blocks hR (by linarith : |d| ≤ 1) hs x y).trans
      ((errors_mono hbad _ _).trans h)
    unfold R at hm
    by_cases hn : d < 0 <;> simp [hn] at hm
  intro hl
  refine ⟨earlyRise J d, middleOffset J d, common_record_iff.mpr ?_⟩
  apply le_trans _ (show errors J (pulse 4 2 2) (pulse 8 2 6) ≤ 2 * t by
    rw [four_eight_witness]; unfold J; omega)
  apply card_le_card
  intro i hi
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  rw [mem_range] at hi
  have hi' : i ≤ J := by unfold J; split_ifs at hl <;> omega
  change short d (earlyRise J d) i ≠ long d (middleOffset J d) i at he
  rw [(terminal_flags hJ hd' hi').1, (terminal_flags hJ hd' hi').2] at he
  by_cases he' : i = J
  · have hn : d < 0 := by
      by_contra h
      rw [ite_eq_right h] at hl
      unfold J at he'
      omega
    simp [hn, he', pulse, show (J + 6) % 8 = 4 by omega] at he
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa [he'] using he⟩

/-- Place the short rise just before the last even tick under a slowdown. -/
def phaseThree (d : ℝ) := 2 - 59 / 16 * min d 0

/-- Centre the long offset on the interval avoiding both adjacent edges. -/
def phaseSix (d : ℝ) := 347 / 50 - 15 * d / 8

theorem registered_flags (hd : |d| < 4 / 125) (hi : i < 31) :
    short d (phaseThree d) i = (pulse 4 2 2 i && !decide (d < 0 ∧ i = 30)) ∧
    long d (phaseSix d) i = pulse 8 2 6 i := by
  have h := terminal_flags (J := 30) (d := d) (i := i) (by decide)
    (by norm_num; linarith) (by omega)
  have hx : earlyRise 30 d = phaseThree d := by unfold earlyRise phaseThree; push_cast; ring
  have hy : middleOffset 30 d = phaseSix d := by unfold middleOffset phaseSix; push_cast; ring
  rwa [hx, hy] at h

/-- The match to the hard four/eight pair is exact except for a single terminal change. -/
theorem registered (hd : |d| < 4 / 125) :
    indices d (phaseThree d) (phaseSix d) =
      changes 31 (pulse 4 2 2) (pulse 8 2 6) \ (if d < 0 then {30} else ∅) := by
  ext i
  by_cases hi : i < 31
  · simp only [indices, changes, mem_filter, mem_sdiff, mem_range, hi, true_and,
      (registered_flags hd hi).1, (registered_flags hd hi).2]
    by_cases he : i = 30
    · by_cases hn : d < 0 <;> simp [he, pulse, hn]
    by_cases hn : d < 0 <;> simp [he, hn]
  simp [indices, changes, hi]

theorem exact_indices (hd : |d| < 4 / 125) :
    indices d (phaseThree d) (phaseSix d) =
      if d < 0 then {6, 7, 14, 15, 22, 23} else {6, 7, 14, 15, 22, 23, 30} := by
  rw [registered hd, four_eight_changes]
  split_ifs <;> decide +kernel

/-- The minimum is achieved, with the same formula throughout the signed drift interval. -/
theorem minimum (hd : |d| < 4 / 125) :
    IsLeast (Set.range fun p : ℝ × ℝ ↦ #(indices d p.1 p.2)) (if d < 0 then 6 else 7) := by
  constructor
  · refine ⟨(phaseThree d, phaseSix d), ?_⟩
    dsimp
    rw [exact_indices hd]
    split_ifs <;> decide
  rintro _ ⟨⟨x, y⟩,rfl⟩
  exact lower hd x y

/-- Common records for equal per-candidate substitution budgets. -/
theorem ambiguity (hd : |d| < 4 / 125) (t : ℕ) :
    ambiguous (9 / 25) d 31 t ↔ (if d < 0 then 6 else 7) ≤ 2 * t := by
  constructor
  · rintro ⟨x, y, z, hx, hy⟩
    exact (lower hd x y).trans (common_record_iff.mp ⟨z, hx, hy⟩)
  intro h
  obtain ⟨⟨x, y⟩,he⟩ := (minimum hd).1
  exact ⟨x, y, common_record_iff.mpr (le_trans (le_of_eq he) h)⟩

/-- Moving the window by one while keeping the same seeds drops agreement at tick zero
and acquires a disagreement at tick 31. Labels remain on the original clock. -/
theorem shifted (hd : |d| < 4 / 125) :
    {i ∈ Icc 1 31 | short d (phaseThree d) i ≠ long d (phaseSix d) i} =
      insert 31 (indices d (phaseThree d) (phaseSix d)) := by
  have hz := registered_flags hd (i := 0) (by decide)
  have hd' := abs_lt.mp hd
  have hs : short d (phaseThree d) 31 = true := by
    rw [(calibrated hd _ 0).1, near_rise (a := 2) (f := phaseThree d - 2) 0 (by norm_num)
      (by unfold phaseThree; norm_num; linarith [min_le_right d 0])
      (by unfold phaseThree; norm_num; rcases min_choice d 0 with h|h <;> linarith)]
    simp [shortRow]
  have hl : long d (phaseSix d) 31 ≠ true := by
    rw [(calibrated hd 0 _).2, Ne, local_hit (a := 7) (p := 8) (by decide) 0
      (f := phaseSix d - 7) (by norm_num) d 31 (by unfold phaseSix; norm_num; linarith)
      (by unfold phaseSix; norm_num; linarith)]
    unfold phaseSix
    norm_num
    intros
    linarith
  ext i
  simp only [mem_filter, mem_Icc, indices, changes, mem_insert, mem_range]
  by_cases hi : i = 0
  · simp [hi, hz.1, hz.2, pulse]
  by_cases hi' : i = 31
  · simp [hi', hs, Ne.symm hl]
  simp only [hi', false_or, show 1 ≤ i by omega, true_and, show i ≤ 31 ↔ i < 31 by omega]

/-- Four completed blocks have the same curve value for the two signs. This comparison
uses the 32-tick normalization of the curve, before deleting the terminal tick. -/
theorem flat_curve (hd : |d| ≤ 3 / 100) (hn : d ≠ 0) :
    curve (8 * (9 / 25)) (4 * |d|) / |d| = 8 := by
  have he : ⌊4 * |d|⌋ = 0 := Int.floor_eq_iff.mpr (by
    norm_num
    linarith [abs_nonneg d])
  norm_num [curve, Int.fract, he]
  rw [max_eq_left (by linarith)]
  field_simp
  ring

end TDCSG.Smoothing.DriftIndices
