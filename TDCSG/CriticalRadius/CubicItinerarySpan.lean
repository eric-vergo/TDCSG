/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CubicItineraryRank

/-!
# Joint integral shifts for a cubic itinerary

For arbitrary generating sets, even one nonzero realization on a subsequence
in the rational span forces arbitrarily small joint integral realizations.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.CubicItinerary

open Set Submodule CubicRank

variable {N : ℕ} {a : ℝ} {p v : ℂ}

open QuarticTracks

variable {S : Set ℂ}

/-- Clear the denominators of one linear combination. -/
private theorem clear {x : ℂ} (hx : x ∈ span ℚ S) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ span ℤ S := by
  induction hx using span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using (subset_span hx : x ∈ span ℤ S)⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi, hx⟩ := hx
    obtain ⟨j, hj, hy⟩ := hy
    refine ⟨i * j, Nat.mul_pos hi hj, ?_⟩
    rw [smul_add, mul_smul, smul_comm i j, mul_smul]
    exact add_mem (nsmul_mem hx _) (nsmul_mem hy _)
  | smul q x _ hx =>
    obtain ⟨i, hi, hx⟩ := hx
    refine ⟨q.den * i, Nat.mul_pos q.den_pos hi, ?_⟩
    rw [mul_smul, smul_comm i q, ← Nat.cast_smul_eq_nsmul ℚ q.den, smul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact (span ℤ S).smul_mem _ hx

/-- Intersecting the integer span with its inverse image under a field
multiplier preserves every real cubic line after rationalization. -/
theorem line_inter (hk : (a : ℂ) ∈ cyclotomicField N) (h : Line N (span ℚ S)) :
    Line N (span ℚ {x ∈ span ℤ S | a • x ∈ span ℤ S}) := by
  obtain ⟨v, hv, hn, hm⟩ := h
  have mem (t : ℝ) (ht : (t : ℂ) ∈ cyclotomicField N) :
      t • v ∈ span ℚ {x ∈ span ℤ S | a • x ∈ span ℤ S} := by
    obtain ⟨i, hi, hx⟩ := clear (hm t ht)
    obtain ⟨j, hj, hy⟩ := clear (hm (a * t) (by rw [Complex.ofReal_mul]; exact mul_mem hk ht))
    have he : (i * j) • t • v ∈ {x ∈ span ℤ S | a • x ∈ span ℤ S} := by
      constructor
      · rw [mul_smul, smul_comm i j]
        exact nsmul_mem hx _
      · rw [smul_comm, mul_smul, ← mul_smul a t]
        exact nsmul_mem hy _
    have hh := (span ℚ _).smul_mem ((↑(i * j) : ℚ)⁻¹) (subset_span he)
    rwa [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)] at hh
  exact ⟨v, by simpa using mem 1 (by simp), hn, mem⟩

/-- At sextic orders, the line criterion is exact for arbitrarily small
integral triples, with no arithmetic assumptions on the generators. -/
theorem triples_iff_line (hN : 3 ≤ N) (hd : N.totient = 6) (ha : Irrational a)
    (hk : (a : ℂ) ∈ cyclotomicField N) :
    (∀ ε > (0 : ℝ), ∃ v ∈ span ℤ S, v ≠ 0 ∧ ‖v‖ < ε ∧
      a • v ∈ span ℤ S ∧ a • a • v ∈ span ℤ S) ↔ Line N (span ℚ S) := by
  constructor
  · intro h
    obtain ⟨v, hv, hn, -, hy, hz⟩ := h 1 one_pos
    have hle := span_le_restrictScalars ℤ ℚ S
    exact (hasTriple_iff_line hN hd ha hk).mp ⟨v, hle hv, hn, hle hy, hle hz⟩
  intro h ε hε
  let U := span ℤ S ⊓ (span ℤ S).comap (LinearMap.mulLeft ℤ (a : ℂ))
  have ht : HasTriple a (span ℚ (U : Set ℂ)) :=
    (hasTriple_iff_line hN hd ha hk).mpr (line_inter hk h)
  obtain ⟨v, hv, hn, hl, hy⟩ := small_pair_of_triple ha ht hε
  rw [span_eq] at hv hy
  exact ⟨v, hv.1, hn, hl, hy.1, hy.2⟩

/-- One subsequence at one scale already forces a full line. -/
theorem line_of_jumps (hN : 3 ≤ N) (hd : N.totient = 6) (ha : Irrational a)
    (hk : (a : ℂ) ∈ cyclotomicField N) (hv : v ≠ 0) {f : ℕ → ℕ} (hf : StrictMono f)
    (h : jumps (mark a p v) f ⊆ span ℚ S) : Line N (span ℚ S) := by
  have he := span_le.mpr h
  rw [span_jumps ha p v hf] at he
  have hm := span_le.mp he
  have hy := hm (show a • v ∈ ({v, a • v, (a ^ 2 - a) • v} : Set ℂ) by simp)
  have hz := hm (show (a ^ 2 - a) • v ∈ ({v, a • v, (a ^ 2 - a) • v} : Set ℂ) by simp)
  refine (hasTriple_iff_line hN hd ha hk).mp ⟨v, hm (by simp), hv, hy, ?_⟩
  rw [smul_smul, ← pow_two]
  rw [sub_smul] at hz
  simpa using add_mem hz hy

/-- The whole schedule can then be run in the integral span with arbitrarily
small scale. This concerns displacements only, before checking physical words. -/
theorem jumps_iff_line (hN : 3 ≤ N) (hd : N.totient = 6) (ha : Irrational a)
    (hk : (a : ℂ) ∈ cyclotomicField N) (p : ℂ) :
    (∀ ε > (0 : ℝ), ∃ v : ℂ, v ≠ 0 ∧ ‖v‖ < ε ∧
      ∀ f : ℕ → ℕ, jumps (mark a p v) f ⊆ span ℤ S) ↔ Line N (span ℚ S) := by
  constructor
  · intro h
    obtain ⟨v, hv, -, hj⟩ := h 1 one_pos
    exact line_of_jumps hN hd ha hk hv strictMono_id
      (fun _ hx ↦ span_le_restrictScalars ℤ ℚ S (hj id hx))
  intro h ε hε
  obtain ⟨v, hv, hn, hl, hy, hz⟩ := (triples_iff_line hN hd ha hk).mpr h ε hε
  have hm (i : ℕ) : mark a p v i - p ∈ span ℤ S := by
    rw [mark, add_sub_cancel_left, Int.fract, sub_smul, lift, add_smul, mul_smul, mul_smul,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, sub_smul, pow_two, mul_smul,
      Int.cast_smul_eq_zsmul]
    exact sub_mem (add_mem (nsmul_mem hy _) (nsmul_mem (sub_mem hz hy) _)) (zsmul_mem hv _)
  refine ⟨v, hn, hl, ?_⟩
  rintro f _ ⟨i, rfl⟩
  simpa using sub_mem (hm (f (i + 1))) (hm (f i))

end TDCSG.CriticalRadius.Sturmian.CubicItinerary
