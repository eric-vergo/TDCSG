/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ModEq

/-!
# Binary pulse observations

Count the transitions *inside* the observation. Each raw bit discrepancy can affect the
signed transition difference at most twice. The two terminal bits have only one neighbour.
-/

@[expose] public section

namespace TDCSG.Walls.PulseDuration

open Finset

variable {K t n m L q r : ℕ} {x y z : ℕ → Bool}

/-- An edge with target bit `c`, indexed by its earlier tick. -/
def edge (x : ℕ → Bool) (c : Bool) (i : ℕ) : Prop := x i ≠ c ∧ x (i + 1) = c

instance (x : ℕ → Bool) (c : Bool) (i : ℕ) : Decidable (edge x c i) := by
  unfold edge
  infer_instance

/-- Each of the two directed transitions occurs in exactly one residue class. -/
def Pulse (n : ℕ) (x : ℕ → Bool) : Prop :=
  ∀ c, ∃ r < n, ∀ i, edge x c i ↔ i % n = r

/-- Hamming distance on the first `L` bits. -/
def errors (L : ℕ) (x y : ℕ → Bool) : ℕ :=
  #{i ∈ range L | x i ≠ y i}

/-- No received record could come from two different permitted periods. -/
def Identifies (K t L : ℕ) : Prop :=
  ∀ ⦃n m : ℕ⦄, 3 ≤ n → n < m → m ≤ K → ∀ ⦃x y z : ℕ → Bool⦄,
    Pulse n x → Pulse m y → errors L x z ≤ t → errors L y z ≤ t → False

/-- The length for correcting `t` arbitrary substitutions with unspecified width and phase. -/
def duration (K t : ℕ) : ℕ :=
  if t = 0 then 2 * K - 2 else (2 * t + 1) * (2 * (K / 2))

/-- Prefix counts of any decidable test. -/
def count (L : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  #{i ∈ range L | P i}

/-- Count a test by summing its indicator. -/
theorem count_sum (L : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    count L P = ∑ i ∈ range L, if P i then 1 else 0 := by
  simp [count]

/-- A longer prefix cannot lose a success. -/
theorem count_mono {s : ℕ} (h : s ≤ L) (P : ℕ → Prop) [DecidablePred P] :
    count s P ≤ count L P :=
  card_le_card (filter_subset_filter P (range_mono h))

/-- One occurrence per complete period. -/
theorem count_period {P : ℕ → Prop} [DecidablePred P] (hr : r < n)
    (h : ∀ i, P i ↔ i % n = r) (q : ℕ) : count (q * n) P = q := by
  induction q with
  | zero => simp [count]
  | succ q ih =>
    rw [Nat.succ_mul, count_sum, sum_range_add, ← count_sum, ih]
    have he (i : ℕ) (hi : i ∈ range n) : P (q * n + i) ↔ i = r := by
      rw [h, Nat.mul_comm q n, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hi)]
    congr 1
    exact (sum_congr rfl fun i hi ↦ if_congr (he i hi) rfl rfl).trans (by simp [hr])

/-- The two edge types occur equally often over full periods. -/
theorem Pulse.edge_count (h : Pulse n x) (c : Bool) (q : ℕ) :
    count (q * n) (edge x c) = q := by
  obtain ⟨_, hr, he⟩ := h c
  exact count_period hr he q

/-- One transition may fall just outside the observation, but never one of each type. -/
theorem Pulse.edges (h : Pulse n x) (hl : q * n ≤ L) :
    2 * q ≤ count (L - 1) (edge x false) + count (L - 1) (edge x true) + 1 := by
  have low (c : Bool) : q ≤ count L (edge x c) :=
    (h.edge_count c q).symm.le.trans (count_mono hl _)
  have ha := low false
  have hb := low true
  cases L with
  | zero => simp [count] at ha ⊢; omega
  | succ L =>
    simp only [Nat.add_sub_cancel, count_sum, sum_range_succ] at ha hb ⊢
    have hd : ¬(edge x false L ∧ edge x true L) := by
      simp [edge]
      grind
    split_ifs at ha hb <;> first | exact (hd ⟨by assumption, by assumption⟩).elim | omega

/-- Two substitution balls meet exactly up to twice the error radius. -/
theorem common_record_iff :
    (∃ z, errors L x z ≤ t ∧ errors L y z ≤ t) ↔ errors L x y ≤ 2 * t := by
  let S := {i ∈ range L | x i ≠ y i}
  constructor
  · rintro ⟨z, hz, hz'⟩
    have hs : S ⊆ {i ∈ range L | x i ≠ z i} ∪ {i ∈ range L | y i ≠ z i} := by
      intro i
      simp [S]
      grind
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      ((Nat.add_le_add hz hz').trans (by omega)))
  · intro h
    change #S ≤ 2 * t at h
    obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (min_le_right t #S)
    refine ⟨fun i ↦ if i ∈ A then y i else x i, ?_, ?_⟩
    · apply le_trans (b := #A) (card_le_card ?_) (by omega)
      intro i
      simp
      grind
    · apply le_trans (b := #(S \ A)) (card_le_card ?_) (by rw [card_sdiff_of_subset hA]; omega)
      intro i
      simp [S]
      grind

/-- Count agreeing directed transitions of one type. -/
def hits (x y : ℕ → Bool) (c : Bool) (i : ℕ) : Prop := edge x c i ∧ edge y c i

instance (x y : ℕ → Bool) (c : Bool) (i : ℕ) : Decidable (hits x y c i) := by
  unfold hits
  infer_instance

private theorem pointwise (a b c d : Bool) :
    let e := fun (u v w : Bool) ↦ u ≠ w ∧ v = w
    (if e a b false then 1 else 0) + (if e a b true then 1 else 0) +
    (if e c d false then 1 else 0) + (if e c d true then 1 else 0) ≤
    2 * ((if e a b false ∧ e c d false then 1 else 0) +
      (if e a b true ∧ e c d true then 1 else 0)) +
    (if a ≠ c then 1 else 0) + (if b ≠ d then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The total edge discrepancy is at most twice the bit discrepancy. -/
theorem edge_bound (x y : ℕ → Bool) (L : ℕ) :
    count (L - 1) (edge x false) + count (L - 1) (edge x true) +
    count (L - 1) (edge y false) + count (L - 1) (edge y true) ≤
    2 * (count (L - 1) (hits x y false) + count (L - 1) (hits x y true)) +
    2 * errors L x y := by
  cases L with
  | zero => simp [count]
  | succ L =>
    have hi (i : ℕ) :
        (if edge x false i then 1 else 0) + (if edge x true i then 1 else 0) +
        (if edge y false i then 1 else 0) + (if edge y true i then 1 else 0) ≤
        2 * ((if hits x y false i then 1 else 0) + (if hits x y true i then 1 else 0)) +
        (if x i ≠ y i then 1 else 0) + (if x (i + 1) ≠ y (i + 1) then 1 else 0) :=
      pointwise _ _ _ _
    have hs := sum_le_sum (s := range L) fun i _ ↦ hi i
    simp only [sum_add_distrib, ← mul_sum] at hs
    have h₁ := count_sum (L + 1) (fun i ↦ x i ≠ y i)
    have h₂ := h₁
    rw [sum_range_succ] at h₁
    rw [sum_range_succ'] at h₂
    simp only [Nat.add_sub_cancel, count_sum]
    have he : errors (L + 1) x y = count (L + 1) (fun i ↦ x i ≠ y i) := rfl
    rw [he]
    omega

end TDCSG.Walls.PulseDuration
