/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling

/-! # Controls for exact distance on mechanical factors -/

open Set TDCSG.Physics TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.Tiling.FactorLeak
open TDCSG.CriticalRadius.Sturmian TDCSG.Suspension

namespace FactorLeakCheck

noncomputable def direct (i : Bool) (w : Fin 6 → Bool) : ℂ :=
  if w = Code.six i then 1 else 0

theorem direct_code : IsCode direct := by
  have hinj : Function.Injective Code.six :=
    fun i j h ↦ (by decide : ∀ i j, Code.six i = Code.six j → i = j) i j h
  intro i j
  simp [Code.overlap, direct, hinj.eq_iff, eq_comm]

/-- Two distinct return words already supply an isometric encoder. -/
theorem direct_distance : distance direct = 1 := by
  apply record_distance direct_code
  intro i w hw
  have he : w = Code.six i := by simpa [direct] using hw
  exact ⟨_, Fibonacci.seed_mem i, 0, fun k ↦ by
    rw [zero_add, he, ← Fibonacci.six_returns]⟩

/-- The pair of times 0 and 2 sees a full binary square even on unpunctured factors. -/
theorem square (b c : Bool) : ∃ x ∈ Ico (0 : ℝ) 1,
    Fibonacci.record x 0 = b ∧ Fibonacci.record x 2 = c := by
  let p := (b ^^ c, b)
  exact ⟨_, Puncture.phase_mem p, (Puncture.record_eq p 0).trans rfl,
    (Puncture.record_eq p 1).trans (by cases b <;> cases c <;> rfl)⟩

/-- The single-site obstruction is lost under puncturing. The upper bound is attained. -/
theorem punctured :
    IsCode Puncture.column ∧ (∀ k, Recoverable Puncture.column {k}) ∧
    ¬ Recoverable Puncture.column {0, 1} ∧ distance Puncture.column = 2 ∧
    distance Puncture.column ≤ 2 :=
  ⟨Puncture.isCode, Puncture.recoverable, Puncture.not_recoverable_pair, Puncture.distance_eq,
    record_sample_distance_le_two Puncture.isCode Puncture.taps Puncture.support⟩

/-- Varying the slope from row to row allows distance two on contiguous words. -/
theorem mixed :
    (∀ i w, Parity.column i w ≠ 0 → ∃ a ∈ Ioo (0 : ℝ) 1, Mechanical a w) ∧
    distance Parity.column = 2 ∧ ∀ k, Recoverable Parity.column {k} := by
  refine ⟨?_, Parity.distance_eq, Parity.recoverable_single⟩
  intro i w hw
  obtain ⟨p, rfl⟩ := Parity.exists_row i w hw
  have H : ∀ p, ∃ j : Fin 3, ∃ m : Fin 9, 0 < m.val ∧ ∀ k : Fin 6,
      Parity.word p k = decide (((3 * j.val + (k.val + 1) * m.val) / 9 : ℕ) =
      (3 * j.val + k.val * m.val) / 9 + 1) := by decide +kernel
  obtain ⟨j, m, hm, he⟩ := H p
  refine ⟨m.val / 9, ⟨by positivity, (div_lt_one (by norm_num)).mpr (by exact_mod_cast m.isLt)⟩,
    3 * j.val / 9, fun k ↦ ?_⟩
  have hf (k : ℕ) : ⌊3 * (j.val : ℝ) / 9 + k * ((m.val : ℝ) / 9)⌋ =
      ((3 * j.val + k * m.val) / 9 : ℕ) := by
    rw [show 3 * (j.val : ℝ) / 9 + k * ((m.val : ℝ) / 9) =
      ((↑(3 * j.val + k * m.val : ℕ) : ℝ) / (↑(9 : ℕ) : ℝ)) by push_cast; ring,
      Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]
  rw [he, bit, hf, hf, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  omega

/-- The same four eight-bit words also occur at the rational slope 8/13. -/
theorem periodic (p : Bool × Bool) (k : Fin 8) :
    bit (8 / 13) (Puncture.phase p) k.val = Fibonacci.record (Puncture.phase p) k.val :=
  Puncture.stable (by norm_num) p k

theorem period (x : ℝ) (k : ℕ) : bit (8 / 13) x (k + 13) = bit (8 / 13) x k := by
  have he (k : ℕ) : ⌊x + (↑(k + 13 : ℕ) : ℝ) * (8 / 13)⌋ =
      ⌊x + k * (8 / 13)⌋ + 8 := by
    rw [show x + (↑(k + 13 : ℕ) : ℝ) * (8 / 13) =
      x + k * (8 / 13) + (↑(8 : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast]
  simp only [bit, show k + 13 + 1 = k + 1 + 13 by omega, he, add_sub_add_right_eq_sub]

#print axioms periodic
#print axioms period
#print axioms weights_zero
#print axioms exists_leak
#print axioms TDCSG.Tiling.FactorLeak.distance_eq
#print axioms sample_distance_le_two
#print axioms Puncture.record_eq
#print axioms Puncture.support
#print axioms exists_bad_erasure
#print axioms record_distance
#print axioms hull_distance
#print axioms samples_vcDim_le_two
#print axioms record_sample_distance_le_two
#print axioms Puncture.pair_entry
#print axioms direct_distance
#print axioms square
#print axioms punctured
#print axioms mixed

end FactorLeakCheck
