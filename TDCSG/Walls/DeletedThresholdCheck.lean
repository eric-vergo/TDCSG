/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.DeletedThresholdBasic

/-!
# An eight-tick certificate for cutoff eight
-/

@[expose] public section

namespace TDCSG.Walls.DeletedPulse.Threshold

open EdgeCrossover

/-- Four lower bounds obtained from suffix lengths 44, 52, 60 and 68,
after subtracting two for each additional eight survivors. -/
def potential (x y : ℕ → Bool) : Costs :=
  (costs x y 44).meet <| ((costs x y 52).map (· - 2)).meet <|
    ((costs x y 60).map (· - 4)).meet ((costs x y 68).map (· - 6))

theorem potential_le (x y : ℕ → Bool) : potential x y ≤ costs x y 44 :=
  Costs.meet_le_left _ _

/-- The starting lower bound and the gain under an eight-survivor extension. -/
def certificate (x y : ℕ → Bool) : Prop :=
  9 ≤ (potential x y).neither ∧
    (potential x y).map (· + 2) ≤ prepend x y 8 (potential (shift 8 x) (shift 8 y))

instance (x y : ℕ → Bool) : Decidable (certificate x y) :=
  inferInstanceAs (Decidable (9 ≤ (potential x y).neither ∧
    (potential x y).map (· + 2) ≤ prepend x y 8 (potential (shift 8 x) (shift 8 y))))

private def check (n m : ℕ) : Bool :=
  (candidates n).all fun (n', u, a) ↦ n' != n ||
    (candidates m).all fun (m', v, b) ↦ m' != m ||
      decide (certificate (pulse n u a) (pulse m v b))

set_option maxHeartbeats 30000000 in
-- Kernel reduction checks four suffix costs at every admissible phase pair.
private theorem check_eq {n m : ℕ} (hn : 3 ≤ n) (hnm : n < m) (hm : m ≤ 8) :
    check n m = true := by
  have hmax : n ≤ 7 := by omega
  interval_cases n <;> interval_cases m <;> decide +kernel

private theorem phase_mod (n w a : ℕ) : pulse n w (a % n) = pulse n w a := by
  funext i
  simp [pulse, Nat.add_mod_mod]

/-- The kernel checks every pair of canonical phases for the two orders. -/
theorem pulse_certificate {n m u v : ℕ} (hn : 3 ≤ n) (hnm : n < m) (hm : m ≤ 8)
    (hu : AdmissibleWidth n u) (hv : AdmissibleWidth m v) (a b : ℕ) :
    certificate (pulse n u a) (pulse m v b) := by
  have h := check_eq hn hnm hm
  simp only [check, List.all_eq_true] at h
  have h₁ := h _ (mem_candidates.mpr ⟨hn, le_rfl, hu, Nat.mod_lt a (by omega)⟩)
  simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at h₁
  have h₂ := h₁ _ (mem_candidates.mpr ⟨by omega, le_rfl, hv, Nat.mod_lt b (by omega)⟩)
  simpa only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq, phase_mod] using h₂

end TDCSG.Walls.DeletedPulse.Threshold
