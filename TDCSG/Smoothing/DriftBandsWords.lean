/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.DriftBandsCuts

/-!
# Which forty-tick word sets agree?
-/

@[expose] public section

namespace TDCSG.Smoothing.DriftBands

open SlowResonance

variable {δ ε : ℝ} {L p : ℕ}

/-- Equality of the sets of all records from a single gate, without corruption. -/
def SameWords (δ ε : ℝ) (L p : ℕ) : Prop :=
  ∀ w : ℕ → Bool, (∃ x, ∀ i < L, signal (9 / 25) x δ p i = w i) ↔
    ∃ x, ∀ i < L, signal (9 / 25) x ε p i = w i

private theorem gate {z : ℝ} (lo : -1 / 2 ≤ z) (hi : z < 1) :
    Int.fract z ≤ 9 / 25 ↔ 0 ≤ z ∧ z ≤ 9 / 25 := by
  rcases le_or_gt 0 z with h|h
  · rw [Int.fract_eq_self.mpr ⟨h, hi⟩, and_iff_right h]
  rw [← Int.fract_add_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact iff_of_false (by linarith) (fun e ↦ h.not_ge e.1)

private theorem shifted (p n k : ℕ) (x δ : ℝ) :
    signal (9 / 25) x δ p n = true ↔
    Int.fract (Int.fract (x / p) + (n * (1 + δ / 8) / p - k)) ≤ 9 / 25 := by
  rw [signal, bit, decide_eq_true_eq, Int.fract_fract_add, ← add_sub_assoc,
    Int.fract_sub_natCast, add_div]

private theorem initial (p : ℕ) (x δ : ℝ) :
    signal (9 / 25) x δ p 0 = true ↔ Int.fract (x / p) ≤ 9 / 25 := by
  simp [signal, bit]

/-- Two hits are possible precisely when the arc covers the shorter displacement. -/
theorem pair_iff (n k : ℕ) (hp : 0 < p) (hr : |n * (1 + δ / 8) / p - k| ≤ 1 / 2) :
    (∃ x, signal (9 / 25) x δ p 0 = true ∧ signal (9 / 25) x δ p n = true) ↔
      |n * (1 + δ / 8) / p - k| ≤ 9 / 25 := by
  have ht := abs_le.mp hr
  have ha (x : ℝ) (hx : Int.fract (x / p) ≤ 9 / 25) :=
    (shifted p n k x δ).trans (gate (by linarith [Int.fract_nonneg (x / p)]) (by linarith))
  simp only [initial, abs_le]
  constructor
  · rintro ⟨x, h, b⟩
    have := (ha x h).mp b
    constructor <;> linarith [Int.fract_nonneg (x / p)]
  intro h
  let x := max 0 (-(n * (1 + δ / 8) / p - k))
  have hx : 0 ≤ x ∧ x ≤ 9 / 25 := ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  have hf : Int.fract (x * p / p) = x := by
    rw [mul_div_cancel_right₀ _ (by positivity : (p : ℝ) ≠ 0)]
    exact Int.fract_eq_self.mpr ⟨hx.1, by linarith⟩
  have hu := hf.trans_le hx.2
  refine ⟨x * p, hu, (ha _ hu).mpr ?_⟩
  rw [hf]
  unfold x
  rw [max_def]
  split <;> constructor <;> linarith

private theorem sign_bits (hδ : |δ| ≤ 1 / 10) (x : ℝ)
    (h : signal (9 / 25) x δ 4 0 = true) :
    (signal (9 / 25) x δ 4 1 = true ↔ Int.fract (x / 4) + (1 + δ / 8) / 4 ≤ 9 / 25) ∧
    (signal (9 / 25) x δ 4 4 = true ↔
      0 ≤ Int.fract (x / 4) + δ / 8 ∧ Int.fract (x / 4) + δ / 8 ≤ 9 / 25) := by
  rw [initial] at h
  have hh := abs_le.mp hδ
  have ha := Int.fract_nonneg (x / 4)
  rw [shifted 4 1 0, shifted 4 4 1]
  norm_num only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, sub_zero, one_mul] at h ⊢
  rw [show 4 * (1 + δ / 8) / 4 - 1 = δ / 8 by ring,
    gate (by linarith) (by linarith), and_iff_right (by
      linarith : 0 ≤ Int.fract (x / 4) + (1 + δ / 8) / 4),
    gate (by linarith) (by linarith)]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The short-clock triple at ticks zero, one and four determines the drift sign
when the first bit is a hit and the last is a miss. -/
theorem direction (hδ : |δ| ≤ 1 / 10) (b : Bool) :
    (∃ x, signal (9 / 25) x δ 4 0 = true ∧ signal (9 / 25) x δ 4 1 = b ∧
      signal (9 / 25) x δ 4 4 ≠ true) ↔ if b then δ < 0 else 0 < δ := by
  have hh := abs_le.mp hδ
  constructor
  · rintro ⟨x, h, e, f⟩
    obtain ⟨a, c⟩ := sign_bits hδ x h
    rw [initial] at h
    have hx := Int.fract_nonneg (x / 4)
    rw [ne_eq, c] at f
    norm_num only [Nat.cast_ofNat] at h
    cases b
    · have he := mt a.mpr (by simp [e])
      simp only [Bool.false_eq_true, ite_false]
      by_contra! h'
      exact f ⟨by linarith, by linarith⟩
    have he := a.mp e
    simp only [ite_true]
    by_contra! h'
    exact f ⟨by linarith, by linarith⟩
  cases b
  · intro h
    have he : signal (9 / 25) (36 / 25) δ 4 0 = true := by norm_num [initial]
    obtain ⟨a, c⟩ := sign_bits hδ _ he
    refine ⟨_, he, Bool.eq_false_iff.mpr (mt a.mp ?_), mt c.mp ?_⟩ <;>
      norm_num at h ⊢ <;> first | linarith | intro; linarith
  intro h
  have he : signal (9 / 25) 0 δ 4 0 = true := by norm_num [initial]
  obtain ⟨a, c⟩ := sign_bits hδ _ he
  refine ⟨_, he, a.mpr ?_, mt c.mp ?_⟩ <;> norm_num at h ⊢ <;> first | linarith | intro; linarith

private theorem SameWords.test (h : SameWords δ ε L p) (P : (ℕ → Bool) → Prop)
    (hp : ∀ a b, (∀ i < L, a i = b i) → P a → P b) :
    (∃ x, P (signal (9 / 25) x δ p)) ↔ ∃ x, P (signal (9 / 25) x ε p) := by
  have lift (d : ℝ) : (∃ x, P (signal (9 / 25) x d p)) ↔
      ∃ w, (∃ x, ∀ i < L, signal (9 / 25) x d p i = w i) ∧ P w := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨_, ⟨x, fun _ _ ↦ rfl⟩, hx⟩
    rintro ⟨w, ⟨x, hx⟩, hw⟩
    exact ⟨x, hp _ _ (fun i hi ↦ (hx i hi).symm) hw⟩
  rw [lift, lift ε]
  exact exists_congr fun w ↦ and_congr (h w) Iff.rfl

private theorem SameWords.pair (h : SameWords δ ε L p) (n k : ℕ) (hp : 0 < p)
    (hn : n < L) (a : |n * (1 + δ / 8) / p - k| ≤ 1 / 2)
    (b : |n * (1 + ε / 8) / p - k| ≤ 1 / 2) :
    |n * (1 + δ / 8) / p - k| ≤ 9 / 25 ↔ |n * (1 + ε / 8) / p - k| ≤ 9 / 25 := by
  rw [← pair_iff n k hp a, ← pair_iff n k hp b]
  apply h.test (fun w ↦ w 0 = true ∧ w n = true)
  intro u v e hu
  rwa [← e 0 (by omega), ← e n hn]

private theorem SameWords.sign (h : SameWords δ ε L 4) (hl : 4 < L) (a : |δ| ≤ 1 / 10)
    (b : |ε| ≤ 1 / 10) (v : Bool) :
    (if v then δ < 0 else 0 < δ) ↔ (if v then ε < 0 else 0 < ε) := by
  rw [← direction a v, ← direction b v]
  apply h.test (fun w ↦ w 0 = true ∧ w 1 = v ∧ w 4 ≠ true)
  intro u w e hu
  rwa [← e 0 (by omega), ← e 1 (by omega), ← e 4 hl]

local macro "read_pair " h:ident n:num k:num : tactic => `(tactic|
  (refine Iff.trans ?_ (((SameWords.pair $h) $n $k (by decide) (by omega) ?_ ?_).trans ?_)
   all_goals norm_num [abs_le]
   all_goals first
     | constructor <;> linarith
     | constructor <;> intro <;> first | linarith | constructor <;> linarith))

set_option maxHeartbeats 1000000 in
-- Discharge the bounds and comparisons at all ten nonzero gate events.
/-- Up to length forty, the comparisons in `Matches` also follow from the word sets.
A triple of short-clock ticks recovers the sign, and ten pairs recover all other cuts. -/
theorem full_iff (hL : L ≤ 40) (hδ : |δ| ≤ 1 / 10) (hε : |ε| ≤ 1 / 10) :
    SameWords δ ε L 4 ∧ SameWords δ ε L 8 ↔ Matches δ ε L := by
  constructor
  · rintro ⟨a, b⟩
    have ha := abs_le.mp hδ
    have hb := abs_le.mp hε
    refine ⟨fun hl ↦ ⟨a.sign hl hδ hε true, a.sign hl hδ hε false⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro hn
    · read_pair b 11 1
    · read_pair b 19 2
    · read_pair b 27 3
    · read_pair b 35 4
    · read_pair b 13 2
    · read_pair b 21 3
    · read_pair b 29 4
    · read_pair b 37 5
    · read_pair a 37 9
    read_pair a 39 10
  intro h
  exact ⟨words_iff (by decide) (h.sameCuts (.inl rfl) hL hδ hε),
    words_iff (by decide) (h.sameCuts (.inr rfl) hL hδ hε)⟩

end TDCSG.Smoothing.DriftBands
