/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Tiling

/-! # Mechanical recognition, packet order and the twelve-row obstruction -/

open TDCSG TDCSG.Five TDCSG.Supercritical TDCSG.CriticalRadius.Sturmian
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tensor.Laminar.CrossingExample (reading)
open TDCSG.Walls.AdaptiveRow TDCSG.Walls.SwitchTable
open TDCSG.Walls.StarModel (sample)
open TDCSG.Tiling.ArcTest Metric

namespace TDCSG.Tiling.ArcTestCheck

variable {r a : ℝ} {E : Set ℂ}

/-- Uniform weights give an open interval of compatible irrational slopes. -/
theorem square (ha : Irrational a) (h : |a - 1 / 2| < 1 / 32) :
    Ordered (PatternSynthesis.row (m := 2)) a := by
  let e : Fin 2 × Bool ≃ Fin (2 * 2) := (consecutive 2).trans (Equiv.swap 1 2)
  have he : ∀ i, PatternSynthesis.row i = walk e (fun _ ↦ false) i.val := by
    unfold e
    decide
  have hb : ∀ j : Fin 2, ∑ i, (if PatternSynthesis.row i j then (1 / 4 : ℝ) else 0) = 1 / 2 := by
    intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ, PatternSynthesis.row, Fin.val_succ]
  exact (ordered_near (by decide) e _ he (d := 1 / 4) (w := fun _ ↦ 1 / 4)
    (by norm_num) (fun _ ↦ le_rfl) (by norm_num) hb ha (by linarith)).2

private theorem half_flip (x : ℝ) (n : ℕ) :
    bit (1 / 2) x (n + 1) = !(bit (1 / 2) x n) := by
  rw [bit, bit, show x + ↑(n + 1 + 1 : ℕ) * (1 / 2 : ℝ) = x + n * (1 / 2) + 1 by
    push_cast; ring, Int.floor_add_one]
  have h₁ := Int.floor_mono (show x + n * (1 / 2) ≤ x + ↑(n + 1 : ℕ) * (1 / 2) by
    push_cast; linarith)
  have h₂ := Int.floor_mono (show x + ↑(n + 1 : ℕ) * (1 / 2) ≤ x + n * (1 / 2) + 1 by
    push_cast; linarith)
  rw [Int.floor_add_one] at h₂
  apply Bool.eq_iff_iff.mpr
  simp at h₁ h₂ ⊢
  omega

/-- Slope one half itself fails despite uniform feasible weights. -/
theorem half_fails : AtMean (PatternSynthesis.row (m := 2)) (1 / 2) ∧
    ¬ ∃ tap, ReadsAt (PatternSynthesis.row (m := 2)) (1 / 2) tap := by
  refine ⟨⟨fun _ ↦ 1 / 4, fun _ ↦ by norm_num, by norm_num, ?_⟩, ?_⟩
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ, PatternSynthesis.row, Fin.val_succ]
  rintro ⟨tap, h⟩
  obtain ⟨x, hx⟩ := h 0
  obtain ⟨y, hy⟩ := h 1
  have he (n : ℕ) : bit (1 / 2) x n = bit (1 / 2) y n ↔ bit (1 / 2) x 0 = bit (1 / 2) y 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [half_flip, half_flip, ← ih]
      cases bit (1 / 2) x n <;> cases bit (1 / 2) y n <;> decide
  have hf := (he (tap 0)).trans (he (tap 1)).symm
  rw [hx, hy, hx, hy] at hf
  exact (by decide : ¬ (PatternSynthesis.row (0 : Fin (2 * 2)) 0 = PatternSynthesis.row 1 0 ↔
    PatternSynthesis.row (0 : Fin (2 * 2)) 1 = PatternSynthesis.row 1 1)) hf

/-- In order 00, 11, 10, 01 a single real slope works with independent phases.
No increasing choice of phases in one period can work, even changing the mask. -/
def scrambled : Fin (2 * 2) → Word 2 :=
  PatternSynthesis.row ∘ Equiv.swap 1 2

theorem order_matters :
    (∃ a tap, ReadsAt scrambled a tap) ∧ ∀ (v : Word 2) (a : ℝ), ¬ Ordered (masked scrambled v) a := by
  constructor
  · obtain ⟨a, ha, ha₁, ha₂⟩ := exists_irrational_btwn
      (show (1 : ℝ) / 2 < 1 / 2 + 1 / 32 by norm_num)
    obtain ⟨tap, h⟩ := (square ha (by rw [abs_of_pos (sub_pos.mpr ha₁)]; linarith)).reads
    exact ⟨a, tap, fun i ↦ h (Equiv.swap 1 2 i)⟩
  · rintro v a ⟨tap, x, hx, hs, ht⟩
    have hi : Function.Injective scrambled :=
      (PatternSynthesis.row_injective 2).comp (Equiv.swap _ _).injective
    obtain ⟨e, he, -⟩ := phase_order hx.monotone (fun i ↦ ⟨(hs i).1.le, (hs i).2⟩) ht hi
    obtain ⟨j, -, hj⟩ := he.unique_change 0
    exact (show (0 : Fin 2) ≠ 1 by decide) ((hj 0 (by decide)).trans (hj 1 (by decide)).symm)

/-- The very same sites pass all reversals after undoing the installation mask.
Every single proposed mechanical mask fails. -/
theorem physical_failure (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E)
    (s : ℂ) (hs : s ∈ closedUnion (necklaceRadius 5)) :
    ∃ (z : Fin 6 × Site → ℂ) (u : Fin 6 → ℂ), StableTable z twelve ∧
      Function.Injective u ∧ Installed r E u start twelve ∧ Reverses twelve ∧
      ¬ ∃ (v : Word 6) (a : ℝ) (tap : Fin 6 → ℕ), ∀ i, ∃ x,
        ∀ j, bit a x (tap j) = (v j ^^ twelve i j) := by
  obtain ⟨z, _, -, ht, -, hi, hu⟩ := twelve_physical hr hE s hs
  refine ⟨z, _, ht, hi, hu, twelve_reverses, ?_⟩
  rw [show (∃ (v : Word 6) (a : ℝ) (tap : Fin 6 → ℕ), ∀ i, ∃ x,
    ∀ j, bit a x (tap j) = (v j ^^ twelve i j)) ↔
    ∃ v a tap, ReadsAt (masked twelve v) a tap from Iff.rfl,
    sensor_iff hr (by decide) twelve_injective ⟨_, _, hu⟩]
  exact fun ⟨v, h⟩ ↦ twelve_unbalanced v h

/-- Dropping A₀ hides the first switch. The corresponding cuts give ranks one and four
for the same tensor term. -/
theorem hidden_rank {z : Fin 6 × Site → ℂ} {u : Fin 6 → ℂ} (ht : StableTable z twelve)
    (hu : Installed r E u start twelve) {x y : ℂ}
    (hx : x ∈ closedBall (seed (0 : Fin (2 * 6))) (width r (2 * 6)))
    (hy : y ∈ closedBall (seed (1 : Fin (2 * 6))) (width r (2 * 6))) :
    (∀ k, k ≠ 0 → (u k ∈ sample x 0 r ↔ u k ∈ sample y 0 r)) ∧
      ∃ (p q : Admissible z) (b c : Word 6), physical z p = oriented (twelve 0) b ∧
        physical z q = oriented (twelve 1) c ∧ reading (term start) (physical z p) = 1 ∧
        reading (term start) (physical z q) = 4 := by
  obtain ⟨θ, t, b, hb⟩ := (ht.at_center.2 (twelve 0)).mpr ⟨0, rfl⟩
  obtain ⟨φ, s, c, hc⟩ := (ht.at_center.2 (twelve 1)).mpr ⟨1, rfl⟩
  refine ⟨(Installed.adjacent_iff (e := order) hu (i := 0) 0 hx hy).mpr ⟨false, rfl⟩,
    ⟨(θ, t), twelve 0, b, hb⟩, ⟨(φ, s), twelve 1, c, hc⟩, b, c, hb, hc, ?_, ?_⟩
  · simp only [physical, hb, (ranks _ _).2]
    decide
  · simp only [physical, hc, (ranks _ _).2]
    decide

#print axioms ReadsAt.balanced
#print axioms ReadsAt.atMean
#print axioms ordered_near
#print axioms irrational_iff
#print axioms ordered_iff
#print axioms unordered_iff
#print axioms sensor_iff
#print axioms menu_iff
#print axioms twelve_physical
#print axioms twelve_impossible
#print axioms twelve_unbalanced
#print axioms twelve_reverses
#print axioms square
#print axioms half_fails
#print axioms order_matters
#print axioms physical_failure
#print axioms hidden_rank

end TDCSG.Tiling.ArcTestCheck
