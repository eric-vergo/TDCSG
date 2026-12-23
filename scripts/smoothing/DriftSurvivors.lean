/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing

open TDCSG.Smoothing
open DriftBands DetunedLoss
open SlowResonance (signal)
open TDCSG.Walls.DeletedPulse (dropTick tick)

-- The extra long-clock cut is visible after losing a tick, despite equal cutoffs.
example : threshold (1 / 50) = threshold (24 / 925) ∧
    ¬ (SameDeleted (1 / 50) (24 / 925) 40 4 ∧ SameDeleted (1 / 50) (24 / 925) 40 8) := by
  rw [deleted_iff (by norm_num) (by norm_num)]
  norm_num [threshold, Matches]

-- The representative on a closed positive cut includes the cut itself.
example :
    SameDeleted (24 / 925) (31 / 1000) 40 4 ∧ SameDeleted (24 / 925) (31 / 1000) 40 8 := by
  rw [deleted_iff (by norm_num) (by norm_num)]
  norm_num [Matches]

-- The absent sign pattern at zero and an attainable negative sign pattern.
example : ¬ (∃ w, Observed 0 40 4 w ∧ SignCode w true) ∧
    (∃ w, Observed (-1 / 2000) 40 4 w ∧ SignCode w true) := by
  rw [observed_sign_iff (by norm_num) true, observed_sign_iff (by norm_num) true]
  norm_num

-- At nominal length 42 an additional short-clock cut is visible in the intact words.
example : Matches (2 / 25) (9 / 100) 42 ∧ ¬ SameWords (2 / 25) (9 / 100) 42 4 := by
  refine ⟨by norm_num [Matches], fun hs ↦ ?_⟩
  have hpair₁ : ∃ x, signal (9 / 25) x (2 / 25) 4 0 = true ∧
      signal (9 / 25) x (2 / 25) 4 41 = true :=
    (pair_iff 41 10 (by decide) (by norm_num)).mpr (by norm_num)
  have hpair₂ : ¬ ∃ x, signal (9 / 25) x (9 / 100) 4 0 = true ∧
      signal (9 / 25) x (9 / 100) 4 41 = true := by
    rw [pair_iff 41 10 (by decide) (by norm_num)]
    norm_num
  obtain ⟨x, h₀, h₄₁⟩ := hpair₁
  obtain ⟨y, hy⟩ := (hs (signal (9 / 25) x (2 / 25) 4)).mp ⟨x, fun _ _ ↦ rfl⟩
  exact hpair₂ ⟨y, (hy 0 (by decide)).trans h₀, (hy 41 (by decide)).trans h₄₁⟩

namespace DriftSurvivorChecks

/-- The short-clock endpoint pair at length forty-two detects a new positive cut. -/
theorem short_pair_42 {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1 / 10) :
    (∃ x, signal (9 / 25) x δ 4 0 = true ∧ signal (9 / 25) x δ 4 41 = true) ↔
      δ ≤ 88 / 1025 := by
  rw [pair_iff 41 10 (by decide) (by norm_num [abs_le]; constructor <;> linarith)]
  norm_num [abs_le]
  constructor
  · intro h
    linarith
  · intro h
    constructor <;> linarith

/-- The middle hits locate the loss and recover the endpoint cut from a survivor. -/
theorem observed_short_42_iff {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1 / 10) :
    (∃ w, Observed δ 42 4 w ∧ w 0 = true ∧ w 1 = true ∧ w 3 = true ∧ w 40 = true) ↔
      δ ≤ 88 / 1025 := by
  constructor
  · rintro ⟨w, ⟨x, d, _, hw⟩, h₀', h₁', h₃, h₄₀⟩
    have hr₁ : signal (9 / 25) x δ 4 (tick d 1) = true := (hw 1 (by decide)).trans h₁'
    have hr₃ : signal (9 / 25) x δ 4 (tick d 3) = true := (hw 3 (by decide)).trans h₃
    have hd : 1 < d ∧ d ≤ 3 := by
      by_contra! e
      have ht : tick d 3 = tick d 1 + 2 := by unfold tick; split_ifs <;> omega
      have shift (i : ℕ) :
          signal (9 / 25) x δ 4 (tick d 1 + i) =
            signal (9 / 25) (x + tick d 1 * (1 + δ / 8)) δ 4 i := by
        unfold signal
        congr 2
        push_cast
        ring
      rw [ht, shift] at hr₃
      rw [← Nat.add_zero (tick d 1), shift] at hr₁
      have he := (pair_iff 2 1 (by decide) (by norm_num [abs_le]; constructor <;> linarith)).mp
        ⟨_, hr₁, hr₃⟩
      norm_num [abs_le] at he
      linarith
    have hr₀ : signal (9 / 25) x δ 4 0 = true := by
      simpa [dropTick, tick, show 0 < d by omega] using (hw 0 (by decide)).trans h₀'
    have hr₄₁ : signal (9 / 25) x δ 4 41 = true := by
      simpa [dropTick, tick, show ¬ 40 < d by omega] using (hw 40 (by decide)).trans h₄₀
    exact (short_pair_42 h₀ h₁).mp ⟨x, hr₀, hr₄₁⟩
  intro hc
  have hit (i k : ℕ) (hlo : 0 ≤ (i : ℝ) * (1 + δ / 8) / 4 - k)
      (hhi : (i : ℝ) * (1 + δ / 8) / 4 - k ≤ 9 / 25) :
      signal (9 / 25) 0 δ 4 i = true := by
    rw [signal, SlowResonance.bit, decide_eq_true_eq, zero_add, ← Int.fract_sub_natCast _ k]
    simpa only [Nat.cast_ofNat, Int.fract_eq_self.mpr ⟨hlo, by linarith⟩] using hhi
  refine ⟨_, ⟨0, 2, by decide, fun _ _ ↦ rfl⟩, ?_⟩
  refine ⟨hit 0 0 ?_ ?_, hit 1 0 ?_ ?_, hit 4 1 ?_ ?_, hit 41 10 ?_ ?_⟩ <;>
    norm_num <;> linarith

example : Matches (2 / 25) (9 / 100) 42 ∧ ¬ SameDeleted (2 / 25) (9 / 100) 42 4 := by
  refine ⟨by norm_num [Matches], fun h ↦ ?_⟩
  obtain ⟨w, hw, h₀, h₁, h₃, h₄₀⟩ :=
    (observed_short_42_iff (by norm_num) (by norm_num)).mpr (by norm_num : (2 / 25 : ℝ) ≤ _)
  have he := (observed_short_42_iff (by norm_num) (by norm_num)).mp
    ⟨w, (h w).mp hw, h₀, h₁, h₃, h₄₀⟩
  norm_num at he

end DriftSurvivorChecks

-- All bit strings have fixed length L - 1, so their binary numerals are injective.
private def deletedSet (p : ℕ) (δ : ℚ) (L : ℕ) : List ℕ :=
  let r := 25 * (1 + δ / 8)
  let words := (phases p r.den r.num.toNat L).flatMap fun phase ↦
    (List.range L).map fun d ↦
      (List.range (L - 1)).foldl
        (fun acc i ↦ 2 * acc + (row p r.den r.num.toNat phase (tick d i)).toNat) 0
  (words.mergeSort (· ≤ ·)).eraseDups

private def drifts : List ℚ :=
  let cuts : List ℚ := [-1 / 10, -88 / 975, -24 / 275, -24 / 475, -8 / 225, -24 / 875,
    0, 24 / 925, 24 / 725, 8 / 175, 24 / 325, 88 / 925, 1 / 10]
  let mids := (cuts.zip (cuts.drop 1)).map fun (a, b) ↦ (a + b) / 2
  cuts ++ mids

private def difference (p : ℕ) (a b : ℚ) : ℕ :=
  let x := deletedSet p a 40
  let y := deletedSet p b 40
  (x.filter fun w ↦ !y.contains w).length + (y.filter fun w ↦ !x.contains w).length

def main : IO Unit := do
  let classes := (drifts.map fun δ ↦ (deletedSet 4 δ 40, deletedSet 8 δ 40)).eraseDups.length
  unless drifts.length == 25 && classes == 13 do
    throw <| IO.userError s!"unexpected survivor census: {drifts.length} drifts, {classes} classes"
  let changes := [difference 4 (-371 / 3900) (-88 / 975), difference 8 (1 / 50) (24 / 925),
    difference 4 (88 / 925) (361 / 3700)]
  unless changes == [36, 50, 110] do
    throw <| IO.userError s!"unexpected survivor differences: {changes}"
  IO.println s!"{drifts.length} rational drifts give {classes} pairs of survivor sets"
  IO.println s!"survivor symmetric differences across the three extra cuts: {changes}"

#print axioms direction
#print axioms observed_pair_iff
#print axioms observed_sign_iff
#print axioms deleted_iff
#print axioms deleted_classes
#print axioms DriftSurvivorChecks.short_pair_42
#print axioms DriftSurvivorChecks.observed_short_42_iff
