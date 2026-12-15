/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6
-/
module

public import TDCSG.Walls.PulseCutoff
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Cyclic gaps on the original observation clock
-/

@[expose] public section

namespace TDCSG.Walls.IndexedPulse

open Finset PulseDuration

/-- Ordered list of successful ticks in one period, starting with tick zero. -/
def ticks (b : ℕ → Bool) (P : ℕ) : List ℕ := (List.range P).filter b

/-- Zero-based index in the infinite periodic extension of a nonempty row. -/
def pos (s : List ℕ) (P k : ℕ) : ℕ :=
  k / s.length * P + s[k % s.length]?.getD 0

/-- Largest distance to the success `q` places later, allowing multiple wraps. -/
def gap (s : List ℕ) (P q : ℕ) : ℕ :=
  (range s.length).sup fun i ↦ pos s P (i + q) - pos s P i

/-- The empty row cannot certify a positive number of successes. -/
def Valid (s : List ℕ) (P q L : ℕ) : Prop := 0 < s.length ∧ gap s P q ≤ L

instance (s : List ℕ) (P q L : ℕ) : Decidable (Valid s P q L) := by
  unfold Valid
  infer_instance

variable {P L i j t : ℕ} {b : ℕ → Bool} {s : List ℕ}

private theorem ticks_succ (b : ℕ → Bool) (P : ℕ) :
    ticks b (P + 1) = ticks b P ++ if b P then [P] else [] := by
  simp [ticks, List.range_succ, List.filter_cons]

theorem length_ticks (b : ℕ → Bool) (P : ℕ) :
    (ticks b P).length = count P (fun i ↦ b i) := by
  induction P with
  | zero => simp [ticks, count]
  | succ P ih =>
    rw [ticks_succ, List.length_append, ih, count_sum, count_sum, sum_range_succ]
    split <;> rfl

private theorem rank_aux (b : ℕ → Bool) {P i : ℕ} (hi : i < (ticks b P).length) :
    let k := (ticks b P)[i]?.getD 0
    b k = true ∧ count k (fun r ↦ b r) = i := by
  induction P with
  | zero => simp [ticks] at hi
  | succ P ih =>
    rw [ticks_succ] at hi ⊢
    by_cases h : i < (ticks b P).length
    · rw [List.getElem?_append_left h]
      exact ih h
    rw [List.getElem?_append_right (by omega)]
    rw [List.length_append] at hi
    cases hp : b P
    · simp [hp] at hi
      omega
    simp [hp] at hi
    have he : i = (ticks b P).length := by omega
    simp [hp, he, length_ticks]

private theorem count_add (b : ℕ → Bool) (a L : ℕ) :
    count (a + L) (fun i ↦ b i) =
      count a (fun i ↦ b i) + count L (fun i ↦ b (a + i)) := by
  simp only [count_sum, sum_range_add]

private theorem repeat_count (hp : ∀ i, b (P + i) = b i) (q r : ℕ) :
    b (q * P + r) = b r ∧ count (q * P + r) (fun i ↦ b i) =
      q * (ticks b P).length + count r (fun i ↦ b i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_comm (q * P), add_assoc, hp, count_add b P]
    simp only [hp, ih, Nat.succ_mul, length_ticks]
    exact ⟨trivial, by omega⟩

/-- Rank and selection are inverse even after arbitrarily many wraps. -/
theorem rank_pos (hp : ∀ i, b (P + i) = b i) (hd : 0 < (ticks b P).length) (i : ℕ) :
    let k := pos (ticks b P) P i
    b k = true ∧ count k (fun r ↦ b r) = i := by
  obtain ⟨h, h'⟩ := rank_aux b (Nat.mod_lt i hd)
  dsimp only [pos]
  rw [(repeat_count hp _ _).1, (repeat_count hp _ _).2, h', Nat.div_add_mod']
  exact ⟨h, rfl⟩

private theorem pos_lt (hp : ∀ i, b (P + i) = b i) (hd : 0 < (ticks b P).length) :
    pos (ticks b P) P i < j ↔ i < count j (fun r ↦ b r) := by
  obtain ⟨h, he⟩ := rank_pos hp hd i
  constructor
  · intro hl
    apply lt_of_lt_of_le _ (count_mono (Nat.succ_le_of_lt hl) _)
    rw [count_sum, sum_range_succ, ← count_sum, he, ite_eq_left h]
    omega
  intro hl
  by_contra! hn
  exact hl.not_ge ((count_mono hn _).trans he.le)

/-- The infinite mismatch clock increases strictly, including at period boundaries. -/
theorem strictMono_pos (hp : ∀ i, b (P + i) = b i) (hd : 0 < (ticks b P).length) :
    StrictMono (pos (ticks b P) P) := by
  intro i j hij
  rw [pos_lt hp hd, (rank_pos hp hd j).2]
  exact hij

private theorem count_after (hp : ∀ i, b (P + i) = b i) (hd : 0 < (ticks b P).length)
    (i : ℕ) : count (pos (ticks b P) P i + 1) (fun k ↦ b k) = i + 1 := by
  obtain ⟨hb, hc⟩ := rank_pos hp hd i
  rw [count_sum, sum_range_succ, ← count_sum, ite_eq_left hb, hc]

private theorem pos_rank (hp : ∀ i, b (P + i) = b i) (hd : 0 < (ticks b P).length)
    (hi : b i = true) : pos (ticks b P) P (count i (fun k ↦ b k)) = i := by
  have h : count (i + 1) (fun k ↦ b k) = count i (fun k ↦ b k) + 1 := by
    rw [count_sum, sum_range_succ, ← count_sum, ite_eq_left hi]
  exact le_antisymm (Nat.le_of_lt_succ ((pos_lt hp hd).mpr (by rw [h]; omega)))
    (not_lt.mp fun hl ↦ (lt_irrefl _ ((pos_lt hp hd).mp hl)))

/-- A window starting just after hit `j` and ending at hit `j + q` has exactly
`q` hits. The last tick is a hit and every other hit is specified by its index. -/
theorem window (hp : ∀ i, b (P + i) = b i) (hd : 0 < (ticks b P).length)
    (j : ℕ) {q : ℕ} (hq : 0 < q) :
    let p := pos (ticks b P) P
    let a := p j + 1
    let L := p (j + q) - p j
    (L - 1 < L ∧ b (a + (L - 1)) = true) ∧
      count L (fun i ↦ b (a + i)) = q ∧
      ∀ i, (i < L ∧ b (a + i) = true) ↔ ∃ l < q, a + i = p (j + 1 + l) := by
  intro p a L
  have hs : StrictMono p := strictMono_pos hp hd
  have hj := hs (show j < j + q by omega)
  have he : a + L = p (j + q) + 1 := by unfold a L; omega
  have ha : count a (fun k ↦ b k) = j + 1 := count_after hp hd _
  have hc : count (a + L) (fun k ↦ b k) = j + q + 1 := by rw [he]; exact count_after hp hd _
  refine ⟨⟨by unfold a L at *; omega, ?_⟩, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [show a + (L - 1) = p (j + q) by unfold L at *; omega]
    exact (rank_pos hp hd _).1
  · rw [count_add, ha] at hc
    omega
  · rintro ⟨hi, hb⟩
    let k := count (a + i) (fun r ↦ b r)
    have h₁ : j + 1 ≤ k := ha.ge.trans (count_mono (by omega) _)
    have h₂ : k ≤ j + q := (count_mono (by omega : a + i ≤ p (j + q)) _).trans
      (rank_pos hp hd _).2.le
    refine ⟨k - (j + 1), by omega, ?_⟩
    rw [Nat.add_sub_of_le h₁]
    exact (pos_rank hp hd hb).symm
  rintro ⟨l, hl, hi⟩
  have := hs.monotone (show j + 1 + l ≤ j + q by omega)
  exact ⟨by omega, by rw [hi]; exact (rank_pos hp hd _).1⟩

theorem pos_add (hd : 0 < s.length) (q i P : ℕ) :
    pos s P (i + q * s.length) = pos s P i + q * P := by
  rw [pos, pos, Nat.add_mul_div_right _ _ hd, Nat.add_mul_mod_self_right, Nat.add_mul]
  omega

theorem gap_le (hd : 0 < s.length) {q : ℕ} :
    gap s P q ≤ L ↔ ∀ i, pos s P (i + q) ≤ pos s P i + L := by
  rw [gap, Finset.sup_le_iff]
  constructor
  · intro h i
    have hi := h _ (mem_range.mpr (Nat.mod_lt i hd))
    rw [← Nat.div_add_mod' i s.length, add_comm (i / s.length * s.length),
      add_right_comm _ _ q, pos_add hd, pos_add hd]
    omega
  intro h i _
  have := h i
  omega

/-- A row passes precisely when every length-`L` window has more than `t` hits.
The extremal windows start immediately after a hit. -/
theorem valid_iff (hP : 0 < P) (hp : ∀ i, b (P + i) = b i) :
    Valid (ticks b P) P (t + 1) L ↔ ∀ a, t < count L (fun i ↦ b (a + i)) := by
  constructor
  · rintro ⟨hd, hg⟩ a
    let j := count (P + a) (fun i ↦ b i)
    have hj : 0 < j := by
      rw [length_ticks] at hd
      exact hd.trans_le (count_mono (by omega : P ≤ P + a) _)
    have hi := (pos_lt hp hd (i := j - 1) (j := P + a)).mpr (by change j - 1 < j; omega)
    have hg' := (gap_le hd).mp hg (j - 1)
    have hc := (pos_lt hp hd (i := j - 1 + (t + 1)) (j := P + a + L)).mp (by omega)
    rw [count_add b (P + a)] at hc
    simp only [add_assoc, hp] at hc
    change j - 1 + (t + 1) < j + count L (fun i ↦ b (a + i)) at hc
    omega
  intro h
  have hd : 0 < (ticks b P).length := by
    have ht := h 0
    simp only [zero_add] at ht
    have hk := (repeat_count hp L 0).2
    rw [add_zero, show count 0 (fun i ↦ b i) = 0 by simp [count], add_zero] at hk
    have := (count_mono (Nat.le_mul_of_pos_right L hP) (fun i ↦ b i)).trans hk.le
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at this
    omega
  refine ⟨hd, (gap_le hd).mpr fun i ↦ ?_⟩
  let k := pos (ticks b P) P i
  have hr : count (k + 1) (fun r ↦ b r) = i + 1 := count_after hp hd _
  have hl : i + (t + 1) < count (k + 1 + L) (fun r ↦ b r) := by
    rw [count_add, hr]
    have := h (k + 1)
    omega
  have := (pos_lt hp hd).mpr hl
  unfold k at this
  omega

end TDCSG.Walls.IndexedPulse
