/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.LoopGrowthBlocks
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Monoid-valued readings of fivefold histories

Assign a value to either completed loop and multiply along the history. Block substitution
raises the distinguished value to the block exponent, including for values of finite order.
-/

@[expose] public section

namespace TDCSG.Continuation.LoopGrowth

/-- In a commutative monoid the raw loop counts determine the evaluation. -/
theorem evaluate_counts {M : Type*} [CommMonoid M] (x y : M) (w : History) :
    evaluate x y w = x ^ w.toList.count .left * y ^ w.toList.count .right := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul d w ih =>
    cases d <;> simp [ih, mul_assoc, mul_left_comm, pow_succ']

namespace Base

/-- The positive digit substitution exposes the signed exponent through division of phases. -/
theorem read_digit (b : Base) {M : Type*} [CommGroup M] (p : M × M) (j : Fin b.radix) :
    b.read (b.digit p j) = b.read p ^ b.radix * p.1 ^ j.val / p.1 ^ (2 * b.offset) := by
  cases b with
  | binary => simp [read, digit, radix, offset]
  | ternary =>
    simp only [read, digit, radix, offset, mul_one, mul_pow]
    apply eq_div_iff_mul_eq'.2
    calc
      p.1 * (p.2 ^ 3 * p.1 ^ j.val) * p.1 ^ 2 =
          (p.1 * p.1 ^ 2) * p.2 ^ 3 * p.1 ^ j.val := by ac_rfl
      _ = _ := by rw [← pow_succ']

/-- Evaluating a digit gives the same phase update as substituting in the phase values. -/
theorem evaluate_digit (b : Base) {M : Type*} [CommGroup M] (f : History →* M)
    (p : History × History) (j : Fin b.radix) :
    f (b.read (b.digit p j)) = f (b.read p) ^ b.radix * f p.1 ^ j.val / f p.1 ^ (2 * b.offset) := by
  have h := b.read_digit (f p.1, f p.2) j
  cases b <;> simpa only [digit, read, map_mul, map_pow] using h

/-- Any monoid-valued reading of a history obeys the block power law. -/
theorem evaluate_runBlock (b : Base) {M : Type*} [Monoid M] (f : History →* M)
    (p : History × History) (w : b.Block) :
    f (b.read (b.runBlock p w)) = f (b.read p) ^ b.exponent w := by
  rw [(b.read_runBlock p w).2, map_pow]

/-- A root phase with residue exponent `k` is sent to the residue of the product. -/
theorem evaluate_runBlock_mod (b : Base) {M : Type*} [Monoid M] (f : History →* M)
    (p : History × History) (w : b.Block) {ζ : M} {q k : ℕ}
    (hζ : ζ ^ q = 1) (hk : f (b.read p) = ζ ^ k) :
    f (b.read (b.runBlock p w)) = ζ ^ ((b.exponent w * k) % q) := by
  rw [b.evaluate_runBlock, hk, ← pow_mul, mul_comm k, pow_eq_pow_mod _ hζ]

end Base

/-- The phase character with winding multipliers `exp(2πiα)` and `exp(2πiβ)`. -/
noncomputable def circlePhase (α β : ℝ) : History →* Circle :=
  evaluate (Circle.exp (2 * Real.pi * α)) (Circle.exp (2 * Real.pi * β))

/-- The two legal generators support every pair of phases on the unit circle. -/
theorem exists_circlePhase (x y : Circle) : ∃ α β : ℝ,
    circlePhase α β (FreeMonoid.of .left) = x ∧ circlePhase α β (FreeMonoid.of .right) = y := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨Complex.arg x / (2 * Real.pi), Complex.arg y / (2 * Real.pi), ?_, ?_⟩
  · simp [circlePhase, mul_div_cancel₀ _ hπ]
  · simp [circlePhase, mul_div_cancel₀ _ hπ]

end TDCSG.Continuation.LoopGrowth
