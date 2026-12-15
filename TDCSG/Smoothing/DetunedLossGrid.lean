/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.DriftIndicesBasic

/-!
# Exact finite phase sweep for a rational clock

Write the rate as `a / (25 * b)` in tick units. Doubling the grid retains both
closed endpoints and a representative of every open cell.
-/

@[expose] public section

namespace TDCSG.Smoothing.DetunedLoss

open SlowResonance

variable {a b p L : ℕ} {δ : ℝ}

/-- An integer phase `u` measures `u / (50 * b)` ticks. -/
def row (p b a u i : ℕ) : Bool :=
  decide ((u + 2 * (i * a)) % (2 * (25 * (p * b))) ≤ 2 * (9 * (p * b)))

/-- At each tick include its rise and the first half-step beyond its fall. -/
def phases (p b a L : ℕ) : List ℕ :=
  let M := 2 * (25 * (p * b))
  0 :: (List.range L).flatMap fun i ↦
    let r := M - (2 * (i * a)) % M
    [r, 2 * (9 * (p * b)) + 1 + r]

private theorem cell {f : ℝ} {k c W M : ℕ} (hM : 0 < M) (hc : c < 2)
    (hf : 0 ≤ f) (hf' : f < 1) (hz : c = 0 ↔ f = 0) :
    (↑(k % M) : ℝ) + f ≤ W ↔ (2 * k + c) % (2 * M) ≤ 2 * W := by
  have hm := Nat.mod_lt k hM
  rw [← Nat.mod_add_mod, Nat.mul_mod_mul_left,
    Nat.mod_eq_of_lt (show 2 * (k % M) + c < 2 * M by omega)]
  rcases lt_trichotomy (k % M) W with h|h|h
  · have : (↑(k % M) : ℝ) + 1 ≤ W := by exact_mod_cast h
    exact iff_of_true (by linarith) (by omega)
  · rw [h, add_le_iff_nonpos_right]
    exact ⟨fun e ↦ by have := hz.mpr (le_antisymm e hf); omega,
      fun e ↦ (hz.mp (by omega)).le⟩
  · have : (W : ℝ) < ↑(k % M) := by exact_mod_cast h
    exact iff_of_false (by linarith) (by omega)

private theorem grid (hp : 0 < p) (hb : 0 < b) (hr : 1 + δ / 8 = a / (25 * (b : ℝ)))
    (k c : ℕ) (m : ℤ) {f : ℝ} (hc : c < 2) (hf : 0 ≤ f) (hf' : f < 1)
    (hz : c = 0 ↔ f = 0) :
    signal (9 / 25) ((k + f) / (25 * b) + p * m) δ p = row p b a (2 * k + c) := by
  funext i
  let M := 25 * (p * b)
  let j := k + i * a
  have hM : 0 < M := by unfold M; positivity
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hj : (↑(j % M) : ℝ) + M * ↑(j / M) = k + (i : ℝ) * a := by
    exact_mod_cast Nat.mod_add_div j M
  have hm : (↑(j % M) : ℝ) + 1 ≤ M := by exact_mod_cast Nat.mod_lt j hM
  have he : ((k + f) / (25 * b) + p * m + i * (a / (25 * (b : ℝ)))) / p =
      ((↑(j % M) + f) / M + ↑(j / M)) + ↑m := by
    have he' : (M : ℝ) = 25 * (p * (b : ℝ)) := by simp [M]
    rw [he'] at hj ⊢
    field_simp
    linarith
  apply Bool.eq_iff_iff.mpr
  rw [signal, bit, row, decide_eq_true_eq, decide_eq_true_eq, hr, he, Int.fract_add_intCast,
    Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hM').mpr
      (by linarith)⟩, div_le_iff₀ hM', show 9 / 25 * (M : ℝ) = ↑(9 * (p * b) : ℕ) by
      simp [M]; ring, show 2 * k + c + 2 * (i * a) = 2 * j + c by unfold j; ring]
  exact cell hM hc hf hf' hz

/-- Every tested phase is realized, even when several gate edges coincide. -/
theorem realize (hp : 0 < p) (hb : 0 < b) (hr : 1 + δ / 8 = a / (25 * (b : ℝ)))
    (u : ℕ) : signal (9 / 25) (u / (50 * (b : ℝ))) δ p = row p b a u := by
  have hc := Nat.mod_lt u (by decide : 0 < 2)
  have h := grid hp hb hr (u / 2) (u % 2) 0 (f := ↑(u % 2) / 2) hc (by positivity)
    (by
      have : (↑(u % 2) : ℝ) < 2 := by exact_mod_cast hc
      linarith) (by simp)
  have hu : (u : ℝ) = 2 * ↑(u / 2) + ↑(u % 2) := by exact_mod_cast (show
    u = 2 * (u / 2) + u % 2 by omega)
  rw [show 2 * (u / 2) + u % 2 = u by omega,
    show (↑(u / 2) + ↑(u % 2) / 2) / (25 * (b : ℝ)) + p * ↑(0 : ℤ) = u / (50 * (b : ℝ)) by
      rw [hu]; push_cast; ring] at h
  exact h

private theorem edge {u r M W : ℕ} (hM : 0 < M)
    (h : decide ((u + 1 + r) % M ≤ W) ≠ decide ((u + r) % M ≤ W)) :
    u + 1 ≡ M - r % M [MOD M] ∨ u + 1 ≡ W + 1 + (M - r % M) [MOD M] := by
  have hr := Nat.mod_lt r hM
  have h₁ : (u + 1 + r) % M = 0 ∨ (u + 1 + r) % M = W + 1 := by
    rw [show u + 1 + r = u + r + 1 by omega, ← Nat.mod_add_mod] at h ⊢
    have ht := Nat.mod_lt (u + r) hM
    rcases lt_or_eq_of_le (show (u + r) % M + 1 ≤ M from ht) with hlt|heq
    · rw [Nat.mod_eq_of_lt hlt] at h ⊢
      right
      by_contra he
      exact h (decide_eq_decide.mpr (by omega))
    · left
      rw [heq, Nat.mod_self]
  have hh : M - r % M + r ≡ 0 [MOD M] := by
    unfold Nat.ModEq
    rw [← Nat.add_mod_mod, Nat.sub_add_cancel hr.le, Nat.mod_self, Nat.zero_mod]
  rcases h₁ with h₁|h₁
  · left
    exact Nat.ModEq.add_right_cancel' r (h₁.trans (by simpa [Nat.ModEq] using hh.symm))
  right
  apply Nat.ModEq.add_right_cancel' r
  rw [add_assoc (W + 1)]
  have hw := hh.add_left (W + 1)
  rw [add_zero] at hw
  apply Nat.ModEq.trans _ hw.symm
  unfold Nat.ModEq
  rw [← h₁, Nat.mod_mod]

private theorem reduce (hp : 0 < p) (hb : 0 < b) (a L u : ℕ) :
    ∃ v ∈ phases p b a L, ∀ i < L, row p b a u i = row p b a v i := by
  induction u with
  | zero => exact ⟨0, List.mem_cons_self, fun _ _ ↦ rfl⟩
  | succ u ih =>
    by_cases h : ∀ i < L, row p b a (u + 1) i = row p b a u i
    · obtain ⟨v, hv, he⟩ := ih
      exact ⟨v, hv, fun i hi ↦ (h i hi).trans (he i hi)⟩
    push Not at h
    obtain ⟨i, hi, h⟩ := h
    have he := edge (M := 2 * (25 * (p * b))) (W := 2 * (9 * (p * b)))
      (r := 2 * (i * a)) (u := u) (by positivity) h
    let M := 2 * (25 * (p * b))
    let r := M - (2 * (i * a)) % M
    obtain ⟨v, hv, he⟩ : ∃ v ∈ [r, 2 * (9 * (p * b)) + 1 + r], u + 1 ≡ v [MOD M] := by
      rcases he with he|he
      · exact ⟨r, by simp, he⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, he⟩
    refine ⟨v, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hv⟩),
      fun j _ ↦ ?_⟩
    unfold row
    rw [show _ % _ = _ % _ from he.add_right (2 * (j * a))]

/-- Every real phase agrees through the entire observation window with a tested phase. -/
theorem cover (hp : 0 < p) (hb : 0 < b) (hr : 1 + δ / 8 = a / (25 * (b : ℝ)))
    (x : ℝ) (L : ℕ) : ∃ u ∈ phases p b a L, ∀ i < L,
      signal (9 / 25) x δ p i = row p b a u i := by
  let t := Int.fract (x / p) * p * (25 * b)
  have ht : 0 ≤ t := by unfold t; positivity
  let f := t - ⌊t⌋₊
  let c := if f = 0 then 0 else 1
  have h := grid hp hb hr ⌊t⌋₊ c ⌊x / p⌋ (f := f) (by unfold c; split <;> decide)
    (sub_nonneg.mpr (Nat.floor_le ht)) (by unfold f; linarith [Nat.lt_floor_add_one t])
    (by simp [c])
  rw [show (↑⌊t⌋₊ + f) / (25 * b) + p * ↑⌊x / p⌋ = x by
    unfold f
    rw [add_sub_cancel]
    unfold t Int.fract
    field_simp
    ring] at h
  rw [h]
  exact reduce hp hb _ _ _

end TDCSG.Smoothing.DetunedLoss
