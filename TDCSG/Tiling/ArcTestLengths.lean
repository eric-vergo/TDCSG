/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.ArcTestBasic

/-! # Equal arcs from positive weighted sectors -/

@[expose] public noncomputable section

open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis

namespace TDCSG.Tiling.ArcTest

variable {n m : ℕ} {T : Fin (2 * m) → Word m}

/-- Right endpoint of the sector assigned to row k. -/
def edge (w : Fin n → ℝ) (k : Fin n) := ∑ i, if i ≤ k then w i else 0

theorem edge_bounds {w : Fin n → ℝ} {d : ℝ} (hd : 0 < d)
    (hw : ∀ i, d ≤ w i) (hs : ∑ i, w i = 1) (k : Fin n) :
    d ≤ edge w k ∧ edge w k ≤ 1 := by
  constructor
  · refine (hw k).trans ?_
    unfold edge
    have h : ∀ i ∈ Finset.univ, 0 ≤ if i ≤ k then w i else 0 := by
      intro i _
      split
      · exact hd.le.trans (hw i)
      · exact le_rfl
    simpa using Finset.single_le_sum h (Finset.mem_univ k)
  · unfold edge
    rw [← hs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split
    · exact le_rfl
    · exact hd.le.trans (hw i)

theorem edge_sep {w : Fin n → ℝ} {d : ℝ} (hd : 0 < d) (hw : ∀ i, d ≤ w i)
    {k l : Fin n} (h : k < l) : d ≤ edge w l - edge w k := by
  unfold edge
  rw [← Finset.sum_sub_distrib]
  have hh : ∀ i ∈ Finset.univ, 0 ≤ (if i ≤ l then w i else 0) - (if i ≤ k then w i else 0) := by
    intro i _
    have := hw i
    split_ifs <;> first | linarith | omega
  refine (hw l).trans ?_
  simpa [h.not_ge] using Finset.single_le_sum hh (Finset.mem_univ l)

/-- An ordered two-switch column has two distinct endpoints. The initial
value selects the inner arc or the arc crossing the seam. -/
theorem endpoints (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m)
    (ht : ∀ i, T i = walk e v i.val) (j : Fin m) :
    ∃ p q : Fin (2 * m), p < q ∧
      ∀ i, T i j = (v j ^^ decide (p < i) ^^ decide (q < i)) := by
  have h : e (j, false) ≠ e (j, true) := e.injective.ne (by simp)
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨_, _, h, fun i ↦ by rw [ht]; rfl⟩
  · refine ⟨_, _, h, fun i ↦ ?_⟩
    rw [ht]
    exact Bool.xor_right_comm _ _ _

theorem length_eq {w : Fin (2 * m) → ℝ} (hs : ∑ i, w i = 1)
    {j : Fin m} {p q : Fin (2 * m)} {v : Bool} (hpq : p < q)
    (ht : ∀ i, T i j = (v ^^ decide (p < i) ^^ decide (q < i))) :
    (∑ i, if T i j then w i else 0) =
      if v then 1 + edge w p - edge w q else edge w q - edge w p := by
  unfold edge
  cases v
  · simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ht]
    rcases le_or_gt i p with h | h
    · simp [h, h.trans hpq.le, h.not_gt, (h.trans hpq.le).not_gt]
    rcases le_or_gt i q with h' | h'
    · simp [h, h.not_ge, h', h'.not_gt]
    · simp [h, h.not_ge, h', h'.not_ge]
  · rw [ite_eq_left rfl, ← hs, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ht]
    rcases le_or_gt i p with h | h
    · simp [h, h.trans hpq.le, h.not_gt, (h.trans hpq.le).not_gt]
    rcases le_or_gt i q with h' | h'
    · simp [h, h.not_ge, h', h'.not_gt]
    · simp [h, h.not_ge, h', h'.not_ge]

end TDCSG.Tiling.ArcTest
