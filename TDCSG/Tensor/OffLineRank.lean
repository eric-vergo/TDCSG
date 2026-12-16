/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.OffLineGeometry


/-! # Spacing constraints on the usable part of a switch walk -/

@[expose] public noncomputable section

open TDCSG.Tiling TDCSG.Tiling.Distance TDCSG.CriticalRadius
open scoped ComplexConjugate

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

variable {m k : ℕ} {z : Fin m × Site → ℂ}

namespace OffLine

open Walls.SwitchTable SwitchCode Physics.Code

variable {d : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

/-- A candidate to beat the strip construction, after removing fixed bits. -/
structure Candidate (T : Fin (2 * m) → Word m) (e : Fin m × Bool ≃ Fin (2 * m))
    (V : Fin k → Word m → ℂ) (d : ℕ) : Prop where
  code : IsCode V
  active : Active V
  correct : ∀ t, Recoverable V {t}
  walk : Directed T e
  covers : ∀ i w, V i w ≠ 0 → ∃ x, x.val ≤ d ∧ T x = w
  order : ∀ i j a b, d ≤ (e (i, a)).val → d ≤ (e (j, b)).val →
    (e (i, !a)).val < d → (e (j, !b)).val < d →
    e (i, a) < e (j, b) → e (i, !a) < e (j, !b)
  short : d + 2 < 4 * k
  large : 2 ≤ k

namespace Candidate

theorem supported (H : Candidate T e V d) : Supported T V := by
  intro i w hw
  obtain ⟨x, _, hx⟩ := H.covers i w hw
  exact ⟨x, hx⟩

theorem width (H : Candidate T e V d) : 2 * k ≤ m :=
  dimension_le_of_two_le H.walk H.supported H.code H.correct H.large

/-- Counting only actual support positions on the required side. -/
theorem rank (H : Candidate T e V d) (s : Finset (Fin (2 * m))) (t : Fin m) (b : Bool)
    (he : ∀ x, x.val ≤ d → T x t = b → amp T V x ≠ 0 → x ∈ s) : k ≤ s.card := by
  have : NeZero k := ⟨by have := H.large; omega⟩
  obtain ⟨c, hn, hc⟩ := H.active.side (H.correct t).detects b
  let u := s.image T
  let A : Matrix (Fin k) u ℂ := Matrix.of fun i w ↦ conj (V i w.val)
  let B : Matrix u (Fin k) ℂ := Matrix.of fun w i ↦ if w.val t = b then V i w.val else 0
  have hform : A * B = Matrix.diagonal (fun _ ↦ c) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply, ← hc]
    simp only [A, B, Matrix.of_apply, mul_ite, mul_zero]
    rw [← Finset.sum_subtype u (p := fun w ↦ w ∈ u) (fun _ ↦ Iff.rfl)
      (fun w ↦ if w t = b then conj (V i w) * V j w else 0)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    split
    · rename_i hb
      by_cases hv : V j w = 0
      · simp [hv]
      obtain ⟨x, hx, rfl⟩ := H.covers j w hv
      exact (hw (Finset.mem_image_of_mem T (he _ hx hb
        (fun hz ↦ hv (congrFun hz j))))).elim
    · rfl
  have hr := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [hform, Matrix.rank_diagonal] at hr
  simp only [hn, ne_eq, not_false_eq_true, Fintype.card_subtype_true, Fintype.card_fin,
    Fintype.card_coe] at hr
  exact hr.trans Finset.card_image_le

private theorem side (H : Candidate T e V d) (t : Fin m) (b : Bool)
    (h : e (t, b) < e (t, !b)) (x : Fin (2 * m)) :
    T x t = !b ↔ e (t, b) < x ∧ x ≤ e (t, !b) := by
  have hm := H.width
  have hk := H.large
  have hi := before H.walk t b
  rw [H.walk.eq_walk (by omega)] at hi ⊢
  cases b <;> simp [CutSynthesis.walk] at hi h ⊢ <;> grind

theorem gap (H : Candidate T e V d) (t : Fin m) (b : Bool) (h : e (t, b) < e (t, !b)) :
    (e (t, b)).val + k ≤ min (e (t, !b)).val d ∧
    min (e (t, !b)).val d + k ≤ (e (t, b)).val + d + 1 := by
  have hm := H.width
  have hs := H.short
  have hk := H.large
  let a := e (t, b)
  let u : Fin (2 * m) := ⟨min (e (t, !b)).val d, by omega⟩
  let v : Fin (2 * m) := ⟨d, by omega⟩
  have h₁ := H.rank (Finset.Ioc a u) t (!b) (fun x hx he _ ↦ by
    rw [H.side _ _ h] at he
    rw [Finset.mem_Ioc]
    exact ⟨he.1, by simp only [u, Fin.le_def]; omega⟩)
  have h₂ := H.rank (Finset.Iic a ∪ Finset.Ioc u v) t b (fun x hx he _ ↦ by
    have hn : ¬T x t = !b := by simp [he]
    rw [H.side _ _ h] at hn
    simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioc, a, u, v, Fin.le_def, Fin.lt_def]
    omega)
  replace h₂ := h₂.trans (Finset.card_union_le _ _)
  rw [Fin.card_Ioc] at h₁
  rw [Fin.card_Iic, Fin.card_Ioc] at h₂
  simp only [a, u, v] at h₁ h₂
  omega

end Candidate

/-- The other occurrence of the letter at a switch. -/
def mate (e : Fin m × Bool ≃ Fin (2 * m)) (x : Fin (2 * m)) :=
  e ((e.symm x).1, !(e.symm x).2)

theorem mate_apply (t : Fin m) (b : Bool) : mate e (e (t, b)) = e (t, !b) := by
  simp [mate]

theorem mate_involutive (e : Fin m × Bool ≃ Fin (2 * m)) : Function.Involutive (mate e) := by
  intro x
  simp [mate]

theorem mate_ne (x : Fin (2 * m)) : mate e x ≠ x := by
  obtain ⟨⟨t, b⟩, rfl⟩ := e.surjective x
  simp [mate_apply]

namespace Candidate

theorem spacing (H : Candidate T e V d) {x y : Fin (2 * m)} (he : mate e x = y)
    (h : x < y) : x.val + k ≤ min y.val d ∧ min y.val d + k ≤ x.val + d + 1 := by
  obtain ⟨⟨t, b⟩, rfl⟩ := e.surjective x
  rw [mate_apply] at he
  subst y
  exact H.gap _ _ h

theorem end_mate (H : Candidate T e V d) (x : Fin (2 * m)) (hx : d ≤ x.val) :
    (mate e x).val + k ≤ d ∧ k ≤ (mate e x).val + 1 := by
  have := H.large
  rcases (mate_ne (e := e) x).lt_or_gt with h | h
  · have := H.spacing (mate_involutive _ x) h
    omega
  · have := H.spacing rfl h
    omega

theorem end_order (H : Candidate T e V d) {x y : Fin (2 * m)} (hx : d ≤ x.val) (h : x < y) :
    mate e x < mate e y := by
  have hk := H.large
  have h₁ := H.end_mate x hx
  have h₂ := H.end_mate y (by omega)
  obtain ⟨⟨t, b⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨j, c⟩, rfl⟩ := e.surjective y
  simp only [mate_apply] at h₁ h₂ ⊢
  exact H.order _ _ _ _ hx (by omega) (by omega) (by omega) h

/-- A bit changes between two rows exactly when its occurrences are split. -/
theorem changes (H : Candidate T e V d) {x y : Fin (2 * m)} (h : x < y)
    (j : Fin m) (b : Bool) : T x j ≠ T y j ↔
      ¬(e (j, b) ∈ Finset.Ico x y ↔ e (j, !b) ∈ Finset.Ico x y) := by
  have hn : e (j, b) ≠ e (j, !b) := e.injective.ne (by simp)
  rcases hn.lt_or_gt with h' | h'
  · have hx := H.side _ _ h' x
    have hy := H.side _ _ h' y
    simp only [Finset.mem_Ico]
    rw [(by decide : ∀ p q r : Bool, p ≠ q ↔ ¬(p = r ↔ q = r)) _ _ (!b), hx, hy]
    omega
  · have hx := H.side j (!b) (by simpa using h') x
    have hy := H.side j (!b) (by simpa using h') y
    simp only [Finset.mem_Ico, Bool.not_not] at hx hy ⊢
    rw [(by decide : ∀ p q r : Bool, p ≠ q ↔ ¬(p = r ↔ q = r)) _ _ b, hx, hy]
    omega

end Candidate

end OffLine

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
