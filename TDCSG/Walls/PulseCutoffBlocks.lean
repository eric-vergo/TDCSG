/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.EdgeCrossover
public import TDCSG.Walls.PulseDurationShift
public import TDCSG.Walls.PulseDurationEdges

/-!
# Pairing disjoint windows of the long period
-/

@[expose] public section

namespace TDCSG.Walls.PulseCutoff

open Finset PulseDuration EdgeCrossover

variable {L p n m w a b d j k u v : ℕ} {x y z : ℕ → Bool}

private theorem split_errors (r s : ℕ) (x y : ℕ → Bool) :
    errors (r + s) x y = errors r x y + errors s (fun i ↦ x (r + i)) (fun i ↦ y (r + i)) := by
  unfold errors
  simp only [← show ∀ L (P : ℕ → Prop) [DecidablePred P],
    count L P = #{i ∈ range L | P i} from fun _ _ _ ↦ rfl, count_sum, sum_range_add]

private theorem triangle :
    errors L x y ≤ errors L x z + errors L y z := by
  apply le_trans (b := #({i ∈ range L | x i ≠ z i} ∪ {i ∈ range L | y i ≠ z i}))
    (card_le_card ?_) (card_union_le _ _)
  intro i
  simp
  grind

/-- The two intervals lost and gained under a shift each cost at least `d`. -/
theorem shifted_cycle (hm : 0 < m) (hy : ∀ i, y i = decide ((i + a) % m < w))
    (hw : d ≤ w) (hw' : w + d ≤ m) (hp : d ≤ p % m) (hp' : p % m + d ≤ m) :
    2 * d ≤ errors m y (fun i ↦ y (i + p)) := by
  let u := min (w - d) (m - p % m - d)
  let v := max w (m - p % m)
  let r (i : ℕ) := if i < d then u + i else v + (i - d)
  let f (i : ℕ) := (r i + (m - a % m)) % m
  have hm' := Nat.mod_lt p hm
  have ha := Nat.mod_lt a hm
  have hr (i : ℕ) (hi : i < 2 * d) :
      (r i < w ∧ w ≤ r i + p % m ∧ r i + p % m < m) ∨
      (w ≤ r i ∧ r i < m ∧ m ≤ r i + p % m ∧ r i + p % m < m + w) := by
    unfold r u v
    split <;> omega
  have hf (i : ℕ) (hi : i < 2 * d) : (f i + a) % m = r i := by
    have := hr i hi
    unfold f
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.add_assoc, Nat.sub_add_cancel ha.le,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [← card_range (2 * d)]
  apply card_le_card_of_injOn f
  · intro i hi
    have hil := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
    change y (f i) ≠ y (f i + p)
    rw [hy, hy, add_right_comm, ← Nat.mod_add_mod (f i + a) m p,
      ← Nat.add_mod_mod _ p m, hf i hil]
    rcases hr i hil with h | h
    · rw [Nat.mod_eq_of_lt h.2.2]
      simp [h.1, not_lt.mpr h.2.1]
    · rw [Nat.mod_eq_sub_mod h.2.2.1, Nat.mod_eq_of_lt (by omega)]
      simp [not_lt.mpr h.1, show r i + p % m - m < w by omega]
  · intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have e : r i = r j := by rw [← hf i hi', ← hf j hj', hij]
    unfold r u v at e
    split_ifs at e <;> omega

private theorem shifted_cycles (hn : 0 < n) (hu : d ≤ u) (hu' : u + d ≤ n)
    (hp : d ≤ p % n) (hp' : p % n + d ≤ n) (k : ℕ) :
    2 * k * d ≤ errors (k * n) (pulse n u a) (fun i ↦ pulse n u a (i + p)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul k n, split_errors]
    have h (i : ℕ) : pulse n u a (k * n + i) = pulse n u a i := by
      simp [pulse, Nat.add_assoc]
    simp only [Nat.add_assoc, h]
    have he := shifted_cycle (a := a) (y := pulse n u a) hn (fun _ ↦ rfl) hu hu' hp hp'
    rw [Nat.mul_assoc, Nat.succ_mul k d]
    rw [Nat.mul_assoc] at ih
    rw [Nat.mul_add]
    exact Nat.add_le_add ih he

/-- Compare two disjoint windows with start times differing by `j` long periods.
The long readings coincide, leaving a shift on the short pulse. -/
theorem paired (hn : 0 < n) (hnm : n ≤ m) (hk : k ≤ j)
    (hu : d ≤ u) (hu' : u + d ≤ n) (hp : d ≤ j * m % n) (hp' : j * m % n + d ≤ n)
    (hl : (k + j) * m ≤ L) :
    2 * k * d ≤ errors L (pulse n u a) (pulse m v b) := by
  have ht := Nat.mul_le_mul_right m hk
  have hc := Nat.mul_le_mul_left k hnm
  rw [Nat.add_mul] at hl
  refine le_trans ?_ (errors_mono (by omega : j * m + k * n ≤ L) _ _)
  rw [split_errors]
  have h (i : ℕ) : pulse m v b (j * m + i) = pulse m v b i := by
    simp [pulse, Nat.add_assoc]
  simp only [h]
  simp only [Nat.add_comm (j * m)]
  exact (shifted_cycles hn hu hu' hp hp' k).trans
    (triangle.trans (Nat.add_le_add_right (errors_mono (hc.trans ht) _ _) _))

private theorem pulse_offset (n u a r : ℕ) :
    (fun i ↦ pulse n u a (r + i)) = pulse n u (r + a) := by
  funext i
  simp only [pulse, Nat.add_comm r i, Nat.add_assoc]

/-- If every separation from `j` through `2*j-1` works, pair every block of
an even prefix of at least `2*j` long periods. -/
theorem tiled (hn : 0 < n) (hnm : n ≤ m) (hj : 0 < j) (hk : j ≤ k)
    (hu : d ≤ u) (hu' : u + d ≤ n)
    (hp : ∀ i, j ≤ i → i < 2 * j → d ≤ i * m % n ∧ i * m % n + d ≤ n)
    (hl : 2 * k * m ≤ L) :
    2 * k * d ≤ errors L (pulse n u a) (pulse m v b) := by
  refine le_trans ?_ (errors_mono hl _ _)
  clear hl
  induction k using Nat.strong_induction_on generalizing a b with
  | ind k ih =>
    by_cases h : k < 2 * j
    · exact paired hn hnm le_rfl hu hu' (hp k hk h).1 (hp k hk h).2 (by rw [two_mul])
    obtain ⟨h₁, h₂⟩ := hp j le_rfl (by omega)
    have he : 2 * k = 2 * j + 2 * (k - j) := by omega
    rw [he, Nat.add_mul, Nat.add_mul, split_errors, pulse_offset, pulse_offset]
    exact Nat.add_le_add (paired hn hnm le_rfl hu hu' h₁ h₂ (by rw [two_mul]))
      (ih (k - j) (by omega) (by omega))

end TDCSG.Walls.PulseCutoff
