/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.FiniteClock
public import TDCSG.Physics.ReturnClockCoefficients

/-!
# Reading complete multiplicativity from a finite fit

For a reflected cut we ask whether an integral subdivision exists whose
normalized coefficient sequence is completely multiplicative.
-/

@[expose] public section

open TDCSG.Continuation.ReturnResolvent TDCSG.Physics.ReturnClock

namespace TDCSG.Continuation.FiniteClock

/-- The three possible arithmetic profiles. Coefficients are taken in
the normalized contracting variable, with the midpoint factor removed. -/
theorem multiplicative_iff {n a : ℕ} {w u g v h A B : ℝ}
    (ha : 0 < a) (ha' : 2 * a ≤ n + 1) (hw : w ∈ Set.Ioo 0 1)
    (hB : 0 ≤ B) (hA : B < A) (hg : g ≠ 0) {p : Finset ℝ} (hp : 5 ≤ p.card)
    (hpos : ∀ x ∈ p, 0 < x)
    (he : ∀ x ∈ p, u + g * reading n a (w ^ x) = v + h * profile A B x) :
    (∃ q : ℕ, n + 1 = a * q ∧ ∀ i j,
      singleCoefficient q (i * j) = singleCoefficient q i * singleCoefficient q j) ↔
      B = 0 ∨ A = 2 * B ∨ 2 * A = 3 * B := by
  have hq := (fit ha ha' hw hB hA hg hp hpos he).2.2.2
  constructor
  · rintro ⟨q, hsize, hmul⟩
    have hq' : 2 ≤ q := Nat.le_of_mul_le_mul_left
      (by rw [← hsize, mul_comm]; exact ha') ha
    have hf := (hq q).mp hsize
    rcases (singleCoefficient_mul_iff hq').mp hmul with rfl | rfl | rfl
    · left; norm_num at hf; linarith
    · right; left; norm_num at hf; linarith
    · right; right; norm_num at hf; linarith
  · rintro (hb | hb | hb)
    · exact ⟨2, (hq 2).mpr (by norm_num; linarith),
        (singleCoefficient_mul_iff (by decide : 2 ≤ 2)).mpr (by decide)⟩
    · exact ⟨4, (hq 4).mpr (by norm_num; linarith),
        (singleCoefficient_mul_iff (by decide : 2 ≤ 4)).mpr (by decide)⟩
    · exact ⟨6, (hq 6).mpr (by norm_num; linarith),
        (singleCoefficient_mul_iff (by decide : 2 ≤ 6)).mpr (by decide)⟩

end TDCSG.Continuation.FiniteClock
