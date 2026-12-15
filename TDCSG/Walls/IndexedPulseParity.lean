/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SlowResonance

/-!
# Minimal disagreement sets at the three/six resonance
-/

@[expose] public noncomputable section

namespace TDCSG.Walls.IndexedPulse

open Finset Int Smoothing.SlowResonance

variable {w : ℝ} {a b : ℕ}

private theorem signal_mod (w x : ℝ) (n i : ℕ) (hn : n = 4 ∨ n = 8) :
    signal w x 0 n (i % 8) = signal w x 0 n i := by
  have he : (i : ℝ) = ↑(i % 8) + 8 * ↑(i / 8) := by exact_mod_cast (Nat.mod_add_div i 8).symm
  simp only [signal, bit, zero_div, add_zero, mul_one]
  rw [he]
  rcases hn with rfl | rfl
  · rw [show (x + (↑(i % 8) + 8 * ↑(i / 8))) / ↑(4 : ℕ) =
      (x + ↑(i % 8)) / ↑(4 : ℕ) + ↑(2 * (i / 8) : ℕ) by push_cast; ring,
      fract_add_natCast]
  rw [show (x + (↑(i % 8) + 8 * ↑(i / 8))) / ↑(8 : ℕ) =
    (x + ↑(i % 8)) / ↑(8 : ℕ) + ↑(i / 8) by push_cast; ring, fract_add_natCast]

private theorem parity_hit (hw : 1 / 3 < w) (hw' : w < 1 / 2) (y : ℝ) (a : ℕ) :
    ∃ j, signal w y 0 8 (a + 2 * j) = true := by
  let x := (y + a) / 2
  have h := sum_digit (w := w) 4 (by decide) (by linarith) (by linarith) x
  by_contra! hn
  have hz : ∑ j ∈ range 4, digit (bit w ((x + j) / 4)) = 0 := by
    apply sum_eq_zero
    intro j _
    have he : bit w ((x + j) / 4) = signal w y 0 8 (a + 2 * j) := by
      norm_num [signal, x]
      congr 1
      ring
    simp [he, hn, digit]
  norm_num at h
  linarith [lt_floor_add_one x, lt_floor_add_one (4 * w - x)]

/-- For each parity a long hit forces a disagreement either there or opposite. -/
theorem forced_residue (hw : 1 / 3 < w) (hw' : w < 1 / 2) (x y : ℝ) (a : ℕ) :
    ∃ r < 8, r % 2 = a % 2 ∧
      ∀ i, i % 8 = r → signal w x 0 4 i ≠ signal w y 0 8 i := by
  obtain ⟨j, hj⟩ := parity_hit hw hw' y a
  let k := a + 2 * j
  have he : signal w x 0 4 (k + 4) = signal w x 0 4 k := by
    norm_num [signal, bit]
    rw [show (x + (k + 4 : ℝ)) / 4 = (x + k) / 4 + 1 by ring, fract_add_one]
  have ho : signal w y 0 8 (k + 4) = false := by
    change signal w y 0 8 k = true at hj
    norm_num [signal, bit] at hj ⊢
    let z := (y + k) / 8
    rw [show (y + (k + 4 : ℝ)) / 8 = z + 1 / 2 by unfold z; ring, ← fract_fract_add,
      fract_eq_self.mpr (by unfold z; constructor <;> linarith [fract_nonneg ((y + k) / 8)])]
    linarith [fract_nonneg z]
  have hd : ∃ i, i % 2 = a % 2 ∧ signal w x 0 4 i ≠ signal w y 0 8 i := by
    by_cases h : signal w x 0 4 k = true
    · exact ⟨k + 4, by unfold k; omega, by simp [he, h, ho]⟩
    exact ⟨k, by unfold k; omega, by unfold k at *; rwa [hj]⟩
  obtain ⟨i, hi, hd⟩ := hd
  refine ⟨i % 8, by omega, by omega, fun l hl ↦ ?_⟩
  rw [← signal_mod w x 4 l (.inl rfl), ← signal_mod w y 8 l (.inr rfl), hl,
    signal_mod w x 4 i (.inl rfl), signal_mod w y 8 i (.inr rfl)]
  exact hd

private theorem shifted (n a i : ℕ) (hn : 0 < n) {f : ℝ} (hf : 0 ≤ f) (hf' : f < 1) :
    signal w (a + f) 0 n i = true ↔ ↑((i + a) % n) + f ≤ n * w := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (i : ℝ) + a = ↑((i + a) % n) + n * (↑((i + a) / n) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div (i + a) n).symm
  have hr : (↑((i + a) % n) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.mod_lt (i + a) hn
  simp only [signal, bit, zero_div, add_zero, mul_one, decide_eq_true_eq]
  rw [show (a + f + i) / n = (↑((i + a) % n) + f) / n + ↑((i + a) / n) by
    field_simp; linarith, fract_add_natCast, fract_eq_self.mpr
      ⟨by positivity, by rw [div_lt_one hn']; linarith⟩, div_le_iff₀ hn', mul_comm w]

private theorem width_hit (n a d i : ℕ) (hn : 0 < n) {f : ℝ} (hf : 0 ≤ f) (hf' : f < 1)
    (hl : d + f ≤ n * w + 1) (hu : n * w < d + f) :
    signal w (a + f) 0 n i = true ↔ (i + a) % n < d := by
  rw [shifted n a i hn hf hf']
  constructor
  · intro h
    by_contra! hd
    have h' : (d : ℝ) ≤ ↑((i + a) % n) := by exact_mod_cast hd
    linarith
  intro h
  have h' : (↑((i + a) % n) : ℝ) + 1 ≤ d := by exact_mod_cast h
  linarith

private theorem base_pair (hw : 1 / 3 < w) (hw' : w < 3 / 8) {c : ℕ}
    (hc : c = 3 ∨ c = 7) :
    ∃ x y : ℝ, ∀ i, signal w x 0 4 i ≠ signal w y 0 8 i ↔ i % 8 = 6 ∨ i % 8 = c := by
  let f := 4 * w - 1 / 2
  have hf : 0 ≤ f := by unfold f; linarith
  have hf' : f < 1 := by unfold f; linarith
  have hy (i : ℕ) := width_hit (w := w) 8 6 2 i (by decide) hf hf'
    (by norm_num; unfold f; linarith) (by norm_num; unfold f; linarith)
  rcases hc with rfl | rfl
  · have hx (i : ℕ) := width_hit (w := w) 4 2 1 i (by decide) hf hf'
      (by norm_num; unfold f; linarith) (by norm_num; unfold f; linarith)
    refine ⟨↑(2 : ℕ) + f, ↑(6 : ℕ) + f, fun i ↦ ?_⟩
    rw [Ne, Bool.eq_iff_iff, hx i, hy i]
    omega
  have hx (i : ℕ) := width_hit (w := w) 4 2 2 i (by decide) (f := 0) le_rfl (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨↑(2 : ℕ) + 0, ↑(6 : ℕ) + f, fun i ↦ ?_⟩
  rw [Ne, Bool.eq_iff_iff, hx i, hy i]
  omega

private theorem orient (ha : a < 8) (hb : b < 8) (hp : a % 2 ≠ b % 2) :
    ∃ k c : ℕ, (c = 3 ∨ c = 7) ∧
      ∀ i, ((k + i) % 8 = 6 ∨ (k + i) % 8 = c) ↔ i % 8 = a ∨ i % 8 = b := by
  by_cases h : (14 - a + b) % 8 = 3 ∨ (14 - a + b) % 8 = 7
  · refine ⟨14 - a, _, h, fun i ↦ ?_⟩
    omega
  refine ⟨14 - b, (14 - b + a) % 8, by omega, fun i ↦ ?_⟩
  omega

/-- All pairs of opposite parity occur as the entire disagreement set. -/
theorem attain_residues (hw : 1 / 3 < w) (hw' : w < 3 / 8)
    (ha : a < 8) (hb : b < 8) (hp : a % 2 ≠ b % 2) :
    ∃ x y : ℝ, ∀ i, signal w x 0 4 i ≠ signal w y 0 8 i ↔ i % 8 = a ∨ i % 8 = b := by
  obtain ⟨k, c, hc, he⟩ := orient ha hb hp
  obtain ⟨x, y, hxy⟩ := base_pair hw hw' hc
  refine ⟨x + k, y + k, fun i ↦ ?_⟩
  simpa only [signal, zero_div, add_zero, mul_one, Nat.cast_add, add_assoc] using
    (hxy (k + i)).trans (he i)

end TDCSG.Walls.IndexedPulse
