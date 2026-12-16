/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.ClearanceBasic

/-! # Support size for arbitrary binary one-erasure codes -/

@[expose] public noncomputable section

open Set TDCSG.Tiling TDCSG.Tiling.Distance
open Real

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance

variable {m k : ℕ} {z : Fin m × Site → ℂ} {S : Set ℂ} {ε : ℝ}

open scoped ComplexConjugate

variable {V : Fin k → Word m → ℂ}

private theorem card_of_scalar {s : Finset (Word m)} {c : ℂ} (hn : c ≠ 0)
    (hc : ∀ i j, (∑ w ∈ s, conj (V i w) * V j w) = if i = j then c else 0) :
    k ≤ s.card := by
  classical
  let A : Matrix (Fin k) s ℂ := Matrix.of fun i w ↦ conj (V i w.val)
  let B : Matrix s (Fin k) ℂ := Matrix.of fun w i ↦ V i w.val
  have he : A * B = Matrix.diagonal fun _ ↦ c := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply, ← hc]
    exact Finset.sum_attach s (fun w ↦ conj (V i w) * V j w)
  have hr := (Matrix.rank_mul_le_right A B).trans B.rank_le_card_height
  rw [he, Matrix.rank_diagonal] at hr
  simpa [hn] using hr

/-- A nonempty outcome of a correctable bit has strictly positive weight
and uses at least one distinct word per logical dimension. -/
theorem slice {t : Fin m} (hd : Detects V {t}) {b : Bool}
    (ho : ∃ i w, V i w ≠ 0 ∧ w t = b)
    {s : Finset (Word m)} (hs : ∀ w, w ∈ s ↔ ∃ i, V i w ≠ 0) :
    k ≤ (s.filter fun w ↦ w t = b).card := by
  obtain ⟨c, hc⟩ := hd.cylinder (fun _ ↦ b)
  simp only [cylinder, Finset.mem_singleton, forall_eq] at hc
  obtain ⟨i, w, hi, hw⟩ := ho
  have hp : 0 < ∑ y, if y t = b then Complex.normSq (V i y) else 0 := by
    apply Finset.sum_pos'
    · intro y _
      split
      · exact Complex.normSq_nonneg _
      · exact le_rfl
    · exact ⟨w, Finset.mem_univ _, by rw [ite_eq_left hw]; exact Complex.normSq_pos.mpr hi⟩
  have hn : c ≠ 0 := by
    have hh := hc i i
    rw [ite_eq_left rfl] at hh
    have he (x : ℂ) : conj x * x = (Complex.normSq x : ℂ) := by rw [mul_comm, Complex.mul_conj]
    rw [← hh]
    simpa only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero, he]
      using Complex.ofReal_ne_zero.mpr hp.ne'
  apply card_of_scalar (V := V) hn
  intro j l
  rw [Finset.sum_filter, ← hc]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro u _ hu
  have hz : V l u = 0 := by_contra fun h ↦ hu ((hs u).mpr ⟨l, h⟩)
  simp [hz]

/-- No geometry or switch-table hypothesis. Take any varying bit and count
the two nonempty slices separately. -/
theorem occupied (hc : IsCode V) (hr : ∀ t, Recoverable V {t}) (hk : 2 ≤ k) :
    2 * k ≤ Nat.card {w // ∃ i, V i w ≠ 0} := by
  classical
  let s := Finset.univ.filter fun w ↦ ∃ i, V i w ≠ 0
  have hs (w) : w ∈ s ↔ ∃ i, V i w ≠ 0 := by simp [s]
  have hsize : k ≤ s.card := by
    apply card_of_scalar (V := V) one_ne_zero
    intro i j
    rw [← hc i j, Physics.Code.overlap]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    have hz : V j w = 0 := by_contra fun h ↦ hw ((hs w).mpr ⟨j, h⟩)
    simp [hz]
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hxy
  have hb (b : Bool) : ∃ i w, V i w ≠ 0 ∧ w t = b := by
    by_cases h : x t = b
    · obtain ⟨i, hi⟩ := (hs x).mp hx
      exact ⟨i, x, hi, h⟩
    obtain ⟨i, hi⟩ := (hs y).mp hy
    exact ⟨i, y, hi, (show ∀ x y b : Bool, x ≠ y → x ≠ b → y = b by decide) _ _ _ ht h⟩
  have : NeZero k := ⟨by omega⟩
  have hd := hc.recoverable_iff.mp (hr t)
  have hl := slice hd (hb false) hs
  have hu := slice hd (hb true) hs
  have ha := Finset.card_filter_add_card_filter_not (s := s) (fun w ↦ w t = true)
  simp only [Bool.not_eq_true] at ha
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change 2 * k ≤ s.card
  omega

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance
