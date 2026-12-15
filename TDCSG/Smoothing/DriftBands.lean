/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.DriftBandsWords
public import TDCSG.Smoothing.DriftBandsSamples

/-!
# Sharp real drift intervals for one lost reading and three substitutions
-/

@[expose] public section

namespace TDCSG.Smoothing.DriftBands

open DetunedLoss DriftIndices SlowResonance

variable {δ ε : ℝ} {L N : ℕ}

/-- First separating nominal length on the calibrated range `|δ| ≤ 1/10`. -/
noncomputable def threshold (δ : ℝ) : ℕ :=
  if δ ≤ -24 / 275 then 30
  else if δ ≤ -24 / 475 then 33
  else if δ ≤ -8 / 225 then 37
  else if δ ≤ -24 / 875 then 38
  else if δ < 0 then 40
  else if δ = 0 then 37
  else if δ < 24 / 725 then 39
  else if δ < 8 / 175 then 37
  else if δ < 24 / 325 then 34
  else 31

theorem Boundary.of_matches (b : Boundary ε N) (hδ : |δ| ≤ 1 / 10) (hε : |ε| ≤ 1 / 10)
    (hN : N ≤ 40) (h : Matches δ ε N) : Boundary δ N := by
  have h₄ := h.sameCuts (.inl rfl) hN hδ hε
  have h₈ := h.sameCuts (.inr rfl) hN hδ hε
  have a : |δ| ≤ 1 := by linarith
  have c : |ε| ≤ 1 := by linarith
  exact ⟨fun e ↦ b.1 ((lost_iff a c h₄ h₈ 3).mp e),
    (lost_iff a c (h₄.mono (Nat.sub_le N 1)) (h₈.mono (Nat.sub_le N 1)) 3).mpr b.2⟩

theorem Boundary.iff_lt (b : Boundary δ N) (hL : 0 < L) : lost δ L 3 ↔ L < N := by
  have hN : 0 < N := by
    obtain ⟨_, _, d, _, _, hd, _⟩ := b.2
    omega
  exact ⟨fun h ↦ lt_of_not_ge fun hg ↦ b.1 (h.mono hN hg),
    fun hl ↦ b.2.mono hL (by omega)⟩

private theorem negative_37 : Boundary (-8 / 225) 37 :=
  ⟨fun h ↦ (by decide : ¬ 37 < 37) ((negative_iff (by decide)).mp h), negative_collision⟩

private theorem positive_34 : Boundary (8 / 175) 34 :=
  ⟨fun h ↦ (by decide : ¬ 34 < 34) ((positive_iff (by decide)).mp h), positive_collision⟩

local macro "check_matches" : tactic => `(tactic|
  (norm_num [Matches]
   (repeat' apply And.intro) <;> linarith +splitNe))

set_option maxHeartbeats 1000000 in
-- Check all ten branches, with a further split where only the word sets change.
theorem boundary (hδ : |δ| ≤ 1 / 10) : Boundary δ (threshold δ) := by
  have hh := abs_le.mp hδ
  unfold threshold
  split_ifs with a b c e f g i j k
  · apply negative_30.of_matches hδ (by norm_num) (by decide)
    check_matches
  · apply negative_33.of_matches hδ (by norm_num) (by decide)
    check_matches
  · apply negative_37.of_matches hδ (by norm_num) (by decide)
    check_matches
  · apply negative_38.of_matches hδ (by norm_num) (by decide)
    check_matches
  · apply negative_40.of_matches hδ (by norm_num) (by decide)
    check_matches
  · subst δ
    exact ⟨fun h ↦ (by decide : ¬ 37 < 37) ((zero_iff (by decide)).mp h),
      (zero_iff (by decide)).mpr (by decide)⟩
  · by_cases hi : δ < 24 / 925
    · apply positive_39.of_matches hδ (by norm_num) (by decide)
      check_matches
    apply positive_39_outer.of_matches hδ (by norm_num) (by decide)
    check_matches
  · apply positive_37.of_matches hδ (by norm_num) (by decide)
    check_matches
  · apply positive_34.of_matches hδ (by norm_num) (by decide)
    check_matches
  · apply positive_31.of_matches hδ (by norm_num) (by decide)
    check_matches

/-- All real drifts in the prescribed range, all positive nominal lengths. -/
theorem classification (hδ : |δ| ≤ 1 / 10) (hL : 0 < L) :
    lost δ L 3 ↔ L < threshold δ :=
  (boundary hδ).iff_lt hL

/-- A change of the long words inside the positive band of threshold 39.
Tick labels are original and start at zero. -/
theorem long_pair (hδ : 0 ≤ δ) (h : δ ≤ 1 / 10) :
    (∃ x, long δ x 0 = true ∧ long δ x 37 = true) ↔ 24 / 925 ≤ δ := by
  have flags (x : ℝ) := (logistic (w := 9 / 25) (by norm_num) (by norm_num)
    (d := δ) (by rw [abs_of_nonneg hδ]; linarith) 0 x).2
  simp only [long, flags]
  rw [pair_iff 37 5 (by decide) (by norm_num [abs_le]; constructor <;> linarith)]
  norm_num [abs_le]
  constructor
  · intro h'
    linarith
  intro h'
  constructor <;> linarith

end TDCSG.Smoothing.DriftBands
