/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.DriftBands
public import TDCSG.Walls.DeletedPulse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# One-deletion word sets of the two drifted clocks
-/

@[expose] public section

namespace TDCSG.Smoothing.DriftBands

open SlowResonance (bit signal)
open Walls.DeletedPulse (dropTick tick)

variable {δ ε : ℝ} {L p n : ℕ}

/-- The record is attainable at some phase after one loss at a nominal tick.
Only the first `L - 1` bits of the record are observed. -/
def Observed (δ : ℝ) (L p : ℕ) (w : ℕ → Bool) : Prop :=
  ∃ (x : ℝ) (d : ℕ), d < L ∧
    ∀ i < L - 1, dropTick d (signal (9 / 25) x δ p) i = w i

/-- Equality of the two sets of possible records after one unlocated deletion. -/
def SameDeleted (δ ε : ℝ) (L p : ℕ) : Prop :=
  ∀ w : ℕ → Bool, Observed δ L p w ↔ Observed ε L p w

private theorem SameWords.sameDeleted (h : SameWords δ ε L p) : SameDeleted δ ε L p := by
  have transfer {a b : ℝ} (h : SameWords a b L p) {w : ℕ → Bool} (hw : Observed a L p w) :
      Observed b L p w := by
    obtain ⟨x, d, hd, hx⟩ := hw
    obtain ⟨y, hy⟩ := (h (signal (9 / 25) x a p)).mp ⟨x, fun _ _ ↦ rfl⟩
    refine ⟨y, d, hd, fun i hi ↦ ?_⟩
    exact (hy _ (by unfold tick; split_ifs <;> omega)).trans (hx i hi)
  intro w
  exact ⟨transfer h, transfer (fun u ↦ (h u).symm)⟩

private theorem signal_add (x : ℝ) (a b : ℕ) :
    signal (9 / 25) x δ p (a + b) =
      signal (9 / 25) (x + a * (1 + δ / 8)) δ p b := by
  unfold signal
  congr 2
  push_cast
  ring

private theorem hits_of_add {x : ℝ} (a n : ℕ)
    (ha : signal (9 / 25) x δ p a = true) (hb : signal (9 / 25) x δ p (a + n) = true) :
    ∃ y, signal (9 / 25) y δ p 0 = true ∧ signal (9 / 25) y δ p n = true := by
  refine ⟨x + a * (1 + δ / 8), ?_, ?_⟩
  · rwa [← signal_add, Nat.add_zero]
  rwa [← signal_add]

/-- Two hits in the survivor at distance `n` are possible exactly when the
original gate admits two hits at distance `n` or `n + 1`. -/
theorem observed_pair_iff (hn : 0 < n) (hL : n < L - 1) :
    (∃ w, Observed δ L p w ∧ w 0 = true ∧ w n = true) ↔
      (∃ x, signal (9 / 25) x δ p 0 = true ∧ signal (9 / 25) x δ p n = true) ∨
      (∃ x, signal (9 / 25) x δ p 0 = true ∧ signal (9 / 25) x δ p (n + 1) = true) := by
  constructor
  · rintro ⟨w, ⟨x, d, _, hw⟩, h₀, hₙ⟩
    have ha : signal (9 / 25) x δ p (tick d 0) = true := (hw 0 (by omega)).trans h₀
    have hb : signal (9 / 25) x δ p (tick d n) = true := (hw n hL).trans hₙ
    have h : tick d n = tick d 0 + n ∨ tick d n = tick d 0 + (n + 1) := by
      unfold tick
      split_ifs <;> omega
    rcases h with h | h
    · rw [h] at hb
      exact Or.inl (hits_of_add _ _ ha hb)
    rw [h] at hb
    exact Or.inr (hits_of_add _ _ ha hb)
  rintro (⟨x, h₀, hₙ⟩ | ⟨x, h₀, hₙ⟩)
  · refine ⟨_, ⟨x, L - 1, by omega, fun _ _ ↦ rfl⟩, ?_, ?_⟩
    · simpa [dropTick, tick, show 0 < L - 1 by omega] using h₀
    simpa [dropTick, tick, hL] using hₙ
  refine ⟨_, ⟨x, 1, by omega, fun _ _ ↦ rfl⟩, ?_, ?_⟩
  · simpa [dropTick, tick] using h₀
  simpa [dropTick, tick, show ¬ n < 1 by omega] using hₙ

private theorem no_pair_midpoint {k : ℕ} (hp : 4 ≤ p) (hL : n < 40)
    (hδ : |δ| ≤ 1 / 10) (hm : (n : ℝ) / p - k = 1 / 2) :
    ¬ ∃ x, signal (9 / 25) x δ p 0 = true ∧ signal (9 / 25) x δ p n = true := by
  have hp' : 0 < p := by omega
  have hp₀ : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₁ : 0 < (p : ℝ) := by positivity
  have hn : (n : ℝ) ≤ 40 := by exact_mod_cast (show n ≤ 40 by omega)
  have hnδ : |(n : ℝ) * δ / (8 * p)| ≤ 1 / 8 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 8 * (p : ℝ)), div_le_iff₀ (by positivity),
      abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc
      (n : ℝ) * |δ| ≤ 40 * (1 / 10) := by gcongr
      _ ≤ 1 / 8 * (8 * p) := by linarith
  have h := abs_le.mp hnδ
  have he : (n : ℝ) * (1 + δ / 8) / p - k = 1 / 2 + n * δ / (8 * p) := by
    rw [mul_add, add_div, add_sub_right_comm, mul_one, hm]
    ring
  rcases le_total δ 0 with hs | hs
  · have hc : (n : ℝ) * δ / (8 * p) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)
        (by positivity)
    rw [pair_iff n k hp' (by rw [he, abs_le]; constructor <;> linarith), he]
    exact fun h' ↦ by linarith [(abs_le.mp h').2]
  have hc : 0 ≤ (n : ℝ) * δ / (8 * p) := by positivity
  have hf : (n : ℝ) * (1 + δ / 8) / p - (↑(k + 1) : ℝ) = -1 / 2 + n * δ / (8 * p) := by
    push_cast
    linarith [he]
  rw [pair_iff n (k + 1) hp' (by rw [hf, abs_le]; constructor <;> linarith), hf]
  exact fun h' ↦ by linarith [(abs_le.mp h').1]

private theorem no_pair_long (hδ : |δ| ≤ 1 / 10) (hn : n % 8 = 4) (hL : n < 40) :
    ¬ ∃ x, signal (9 / 25) x δ 8 0 = true ∧ signal (9 / 25) x δ 8 n = true := by
  apply no_pair_midpoint (k := n / 8) (by decide) hL hδ
  have h : (n : ℝ) = 8 * (↑(n / 8) : ℝ) + 4 := by
    exact_mod_cast (show n = 8 * (n / 8) + 4 by omega)
  norm_num
  linarith

private theorem no_pair_short (hδ : |δ| ≤ 1 / 10) (hn : n = 2 ∨ n = 38) :
    ¬ ∃ x, signal (9 / 25) x δ 4 0 = true ∧ signal (9 / 25) x δ 4 n = true := by
  rcases hn with rfl | rfl
  · exact no_pair_midpoint (k := 0) (by decide) (by decide) hδ (by norm_num)
  exact no_pair_midpoint (k := 9) (by decide) (by decide) hδ (by norm_num)

/-- The two hits at survivor distance two certify that the loss was earlier
than or at index three. The remaining three bits probe the drift direction. -/
def SignCode (w : ℕ → Bool) (b : Bool) : Prop :=
  (w (if b then 1 else 0) = true ∧ w (if b then 3 else 2) = true) ∧
    w 3 = true ∧ w 4 = b ∧ w 7 ≠ true

private theorem loss_between {x : ℝ} {d i : ℕ} (hδ : |δ| ≤ 1 / 10)
    (ha : dropTick d (signal (9 / 25) x δ 4) i = true)
    (hb : dropTick d (signal (9 / 25) x δ 4) (i + 2) = true) :
    i < d ∧ d ≤ i + 2 := by
  by_contra! h
  have ht : tick d (i + 2) = tick d i + 2 := by
    unfold tick
    split_ifs <;> omega
  change signal (9 / 25) x δ 4 (tick d (i + 2)) = true at hb
  rw [ht] at hb
  exact no_pair_short hδ (Or.inl rfl) (hits_of_add _ 2 ha hb)

private theorem short_hit_iff (x : ℝ) (i k : ℕ)
    (h : 0 ≤ (x + i * (1 + δ / 8)) / 4 - k)
    (h' : (x + i * (1 + δ / 8)) / 4 - k < 1) :
    signal (9 / 25) x δ 4 i = true ↔ (x + i * (1 + δ / 8)) / 4 - k ≤ 9 / 25 := by
  rw [signal, bit, decide_eq_true_eq, ← Int.fract_sub_natCast _ k]
  simp only [Nat.cast_ofNat, Int.fract_eq_self.mpr ⟨h, h'⟩]

local macro "check_hit " k:num : tactic => `(tactic|
  (refine (short_hit_iff _ _ $k ?_ ?_).mpr ?_ <;> norm_num <;> linarith))

local macro "check_miss " k:num : tactic => `(tactic|
  (refine Bool.eq_false_iff.mpr (mt (short_hit_iff _ _ $k ?_ ?_).mp ?_) <;> norm_num <;> linarith))

/-- A sign pattern in the short-clock survivor is attainable exactly for the
corresponding strict sign of the drift. -/
theorem observed_sign_iff (hδ : |δ| ≤ 1 / 10) (b : Bool) :
    (∃ w, Observed δ 40 4 w ∧ SignCode w b) ↔ if b then δ < 0 else 0 < δ := by
  have hh := abs_le.mp hδ
  constructor
  · rintro ⟨w, ⟨x, d, _, hw⟩, ⟨⟨ha, hb⟩, h₃, h₄, h₇⟩⟩
    have hd : d ≤ 3 := by
      cases b
      · exact (loss_between (i := 0) hδ
          ((hw 0 (by decide)).trans ha) ((hw 2 (by decide)).trans hb)).2.trans (by decide)
      exact (loss_between (i := 1) hδ
        ((hw 1 (by decide)).trans ha) ((hw 3 (by decide)).trans hb)).2
    rw [← hw 3 (by decide)] at h₃
    rw [← hw 4 (by decide)] at h₄
    rw [← hw 7 (by decide)] at h₇
    simp only [dropTick, Function.comp_apply, tick, ite_eq_right (by omega : ¬ 3 < d),
      ite_eq_right (by omega : ¬ 4 < d), ite_eq_right (by omega : ¬ 7 < d)] at h₃ h₄ h₇
    apply (direction hδ b).mp
    refine ⟨x + (4 : ℕ) * (1 + δ / 8), ?_, ?_, ?_⟩
    · rw [← signal_add (p := 4) x 4 0]
      exact h₃
    · rw [← signal_add (p := 4) x 4 1]
      exact h₄
    rw [← signal_add (p := 4) x 4 4]
    exact h₇
  cases b
  · intro h
    change 0 < δ at h
    refine ⟨dropTick 2 (signal (9 / 25) (36 / 25 - δ / 2) δ 4),
      ⟨_, 2, by decide, fun _ _ ↦ rfl⟩, ?_⟩
    simp only [SignCode, Bool.false_eq_true, ite_false]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals norm_num [dropTick, tick]
    · check_hit 0
    · check_hit 1
    · check_hit 1
    · check_miss 1
    check_miss 2
  intro h
  change δ < 0 at h
  refine ⟨dropTick 2 (signal (9 / 25) (-δ / 2) δ 4),
    ⟨_, 2, by decide, fun _ _ ↦ rfl⟩, ?_⟩
  simp only [SignCode, ite_true]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals norm_num [dropTick, tick]
  · check_hit 0
  · check_hit 1
  · check_hit 1
  · check_hit 1
  check_miss 1

private theorem SameDeleted.test (h : SameDeleted δ ε L p) (P : (ℕ → Bool) → Prop) :
    (∃ w, Observed δ L p w ∧ P w) ↔ ∃ w, Observed ε L p w ∧ P w :=
  exists_congr fun w ↦ and_congr (h w) Iff.rfl

private theorem SameDeleted.pair (h : SameDeleted δ ε L p) (d n m k : ℕ) (hp : 0 < p)
    (hd : 0 < d ∧ d < L - 1) (hnm : d = n ∧ d + 1 = m ∨ d = m ∧ d + 1 = n)
    (hδ : ¬ ∃ x, signal (9 / 25) x δ p 0 = true ∧ signal (9 / 25) x δ p m = true)
    (hε : ¬ ∃ x, signal (9 / 25) x ε p 0 = true ∧ signal (9 / 25) x ε p m = true)
    (a : |n * (1 + δ / 8) / p - k| ≤ 1 / 2) (b : |n * (1 + ε / 8) / p - k| ≤ 1 / 2) :
    |n * (1 + δ / 8) / p - k| ≤ 9 / 25 ↔ |n * (1 + ε / 8) / p - k| ≤ 9 / 25 := by
  rw [← pair_iff n k hp a, ← pair_iff n k hp b]
  have e := h.test (fun w ↦ w 0 = true ∧ w d = true)
  rw [observed_pair_iff hd.1 hd.2, observed_pair_iff hd.1 hd.2] at e
  rcases hnm with ⟨rfl, hm⟩ | ⟨rfl, hn⟩
  · subst m
    simpa only [or_iff_left hδ, or_iff_left hε] using e
  subst n
  simpa only [or_iff_right hδ, or_iff_right hε] using e

local macro "read_survivor_pair " h:ident d:num n:num m:num k:num : tactic => `(tactic|
  (refine Iff.trans ?_ (((SameDeleted.pair $h) $d $n $m $k
      (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_).trans ?_)
   all_goals first
     | exact no_pair_long (by assumption) (by decide) (by decide)
     | exact no_pair_short (by assumption) (by decide)
     | (norm_num [abs_le]
        first
          | constructor <;> linarith
          | constructor <;> intro <;> first | linarith | constructor <;> linarith)))

set_option maxHeartbeats 1000000 in
-- Discharge the displacement bounds and comparisons for the ten surviving pairs.
/-- At forty nominal ticks, the two one-deletion word sets determine exactly
the same drift comparisons as the two complete word sets. -/
theorem deleted_iff (hδ : |δ| ≤ 1 / 10) (hε : |ε| ≤ 1 / 10) :
    SameDeleted δ ε 40 4 ∧ SameDeleted δ ε 40 8 ↔ Matches δ ε 40 := by
  constructor
  · rintro ⟨a, b⟩
    have ha := abs_le.mp hδ
    have hb := abs_le.mp hε
    have sign (v : Bool) : (if v then δ < 0 else 0 < δ) ↔ (if v then ε < 0 else 0 < ε) :=
      (observed_sign_iff hδ v).symm.trans
        ((a.test (fun w ↦ SignCode w v)).trans (observed_sign_iff hε v))
    refine ⟨fun _ ↦ ⟨sign true, sign false⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro _
    · read_survivor_pair b 11 11 12 1
    · read_survivor_pair b 19 19 20 2
    · read_survivor_pair b 27 27 28 3
    · read_survivor_pair b 35 35 36 4
    · read_survivor_pair b 12 13 12 2
    · read_survivor_pair b 20 21 20 3
    · read_survivor_pair b 28 29 28 4
    · read_survivor_pair b 36 37 36 5
    · read_survivor_pair a 37 37 38 9
    read_survivor_pair a 38 39 38 10
  intro h
  obtain ⟨a, b⟩ := (full_iff le_rfl hδ hε).mpr h
  exact ⟨a.sameDeleted, b.sameDeleted⟩

private noncomputable def representative : Fin 13 → ℝ :=
  ![-1 / 10, -88 / 975, -24 / 475, -8 / 225, -24 / 875, -1 / 50, 0,
    1 / 50, 24 / 925, 24 / 725, 8 / 175, 88 / 925, 1 / 10]

private theorem abs_representative_le (i : Fin 13) : |representative i| ≤ 1 / 10 := by
  fin_cases i <;> norm_num [representative]

set_option maxHeartbeats 3000000 in
-- Compare each pair of distinct rational representatives.
private theorem eq_of_matches_representative (i j : Fin 13)
    (h : Matches (representative i) (representative j) 40) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [representative, Matches] at h

local macro "choose_representative " i:num : tactic => `(tactic|
  (refine ⟨$i, ?_⟩
   norm_num [Matches, representative]
   (repeat' apply And.intro) <;> linarith))

private theorem exists_matches_representative (δ : ℝ) :
    ∃ i, Matches δ (representative i) 40 := by
  rcases lt_or_ge δ (-88 / 975) with h | h
  · choose_representative 0
  rcases le_or_gt δ (-24 / 275) with h' | h'
  · choose_representative 1
  rcases le_or_gt δ (-24 / 475) with h'' | h''
  · choose_representative 2
  rcases le_or_gt δ (-8 / 225) with h''' | h'''
  · choose_representative 3
  rcases le_or_gt δ (-24 / 875) with h₄ | h₄
  · choose_representative 4
  rcases lt_trichotomy δ 0 with h₅ | h₅ | h₅
  · choose_representative 5
  · choose_representative 6
  rcases lt_or_ge δ (24 / 925) with h₆ | h₆
  · choose_representative 7
  rcases lt_or_ge δ (24 / 725) with h₇ | h₇
  · choose_representative 8
  rcases lt_or_ge δ (8 / 175) with h₈ | h₈
  · choose_representative 9
  rcases lt_or_ge δ (24 / 325) with h₉ | h₉
  · choose_representative 10
  rcases le_or_gt δ (88 / 925) with h₁₀ | h₁₀
  · choose_representative 11
  choose_representative 12

/-- The pair of short- and long-clock survivor sets has exactly thirteen classes
on the calibrated drift interval. -/
theorem deleted_classes :
    ∃ sample : Fin 13 → ℝ, (∀ i, |sample i| ≤ 1 / 10) ∧
      ∀ δ : ℝ, |δ| ≤ 1 / 10 → ∃! i,
        SameDeleted δ (sample i) 40 4 ∧ SameDeleted δ (sample i) 40 8 := by
  refine ⟨representative, abs_representative_le, fun δ hδ ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_matches_representative δ
  have h := (deleted_iff hδ (abs_representative_le i)).mpr hi
  refine ⟨i, h, fun j hj ↦ eq_of_matches_representative j i ?_⟩
  apply (deleted_iff (abs_representative_le j) (abs_representative_le i)).mp
  exact ⟨fun w ↦ (hj.1 w).symm.trans (h.1 w), fun w ↦ (hj.2 w).symm.trans (h.2 w)⟩

end TDCSG.Smoothing.DriftBands
