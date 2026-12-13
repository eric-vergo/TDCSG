/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.ThresholdBasic
public import TDCSG.Suspension.OrigamiExamples
import TDCSG.Suspension.ClockWords
import TDCSG.Suspension.ItineraryValidity
import TDCSG.Suspension.Partial
import TDCSG.CriticalRadius.Statements

/-!
# Sharp square-return threshold

At orders 5, 8, 10 and 12 and every positive degree, existence of an irrational
square return is equivalent both to reaching the critical radius and to
infinitude of the disk group. The same placement, slope and finite vocabulary
work for every gluing of the given degree throughout the closed radius ray.
-/

public section

namespace TDCSG.Suspension.Origami

open scoped Real
open Set CriticalRadius CriticalRadius.IntervalWalk Partial

variable {n d : ℕ} {r : ℝ}

private def RotationAt (n : ℕ) : Prop :=
  ∃ (P : ℝ → ℂ) (τ : ℝ) (W : Set (List Letter)), InjOn P (Ico 0 1) ∧ Irrational τ ∧
    (∃ a v : ℂ, ∀ t : ℝ, P t = a + t * v) ∧ W.Finite ∧ ∀ t ∈ Ico (0 : ℝ) 1, ∃ w ∈ W,
      WordValid n (criticalRadius n) w (P t) (P t) ∧
      applyWord n (criticalRadius n) w (P t) = P (Int.fract (t + τ))

private theorem chord_rotation (C : Chord n) (h : Irrational C.tau) : RotationAt n := by
  refine ⟨fun x ↦ C.point (C.phase x), C.tau, _, ?_, h, ?_,
    [C.first, C.second, C.third].finite_toSet, fun t ht ↦ ?_⟩
  · intro x _ y _ he
    have he' : (2 * x - 1) * C.half = (2 * y - 1) * C.half :=
      smul_left_injective ℝ C.dir_ne he
    linarith [mul_right_cancel₀ C.half_pos.ne' he']
  · refine ⟨-C.half • C.dir, (2 * C.half) • C.dir, fun t ↦ ?_⟩
    simp only [Chord.point, Chord.phase, Complex.real_smul]
    push_cast
    ring
  · refine ⟨C.word (C.phase t), ?_, C.valid (C.phase_mem ht), ?_⟩
    · unfold Chord.word
      split
      · simp
      · split <;> simp
    · rw [C.applyWord_eq (C.phase_mem ht), C.next_phase ht]

private theorem rotationAt (hn : n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12) : RotationAt n := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact chord_rotation fiveChord (fiveChord_tau.symm ▸ alpha_irrational)
  · refine ⟨eightPoint, _, _, eightPoint_injective.injOn, eight_irrational, ?_,
      eightWords.finite_toSet, eight_rotation criticalRadius_eight.ge⟩
    refine ⟨Eight.pStar, ((4 - 2 * (√2 : ℝ) : ℝ) : ℂ) * Complex.I, fun t ↦ ?_⟩
    unfold eightPoint
    rw [Complex.ofReal_mul, mul_comm _ (t : ℂ), mul_assoc]
  · exact chord_rotation tenChord (tenChord_tau.symm ▸ beta_irrational)
  · refine ⟨twelvePoint, _, _, twelvePoint_injective.injOn, twelve_irrational, ?_,
      twelveWords.finite_toSet, twelve_rotation criticalRadius_twelve.ge⟩
    refine ⟨Twelve.pStar, ((-24 + 14 * (√3 : ℝ) : ℝ) : ℂ) * Twelve.chordDir, fun t ↦ ?_⟩
    unfold twelvePoint
    rw [Complex.ofReal_mul, mul_comm _ (t : ℂ), mul_assoc]

/-- The labelled intervals lie end to end on one affine segment. -/
theorem realize_affine_uniform (d : ℕ) (hn : n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12) :
    ∃ (s : ℝ) (P : State d → ℂ) (W : Set (List Letter)),
      Irrational s ∧ s ∈ Ioo 0 1 ∧ Function.Injective P ∧ W.Finite ∧
      (∃ a v : ℂ, ∀ p, P p = a + (p.1.val + (p.2.val : ℂ)) * v) ∧
      ∀ (O : Origami d) (p : State d), ∃ w ∈ W, ∀ r ≥ criticalRadius n,
        WordValid n r w (P p) (P p) ∧ applyWord n r w (P p) = P (O.step s p) := by
  obtain ⟨P, τ, W, hi, hτ, ⟨a, v, ha⟩, hf, hw⟩ := rotationAt hn
  obtain ⟨L, s, V, _, hs, hm, hj, hv, he⟩ := realize_uniform d hi hτ hf hw
  refine ⟨s, P ∘ pack L, V, hs, hm, hj, hv, ?_, fun O p ↦ ?_⟩
  · refine ⟨a, L * v, fun p ↦ ?_⟩
    rw [Function.comp_apply, ha, pack, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, mul_comm (L : ℂ), mul_assoc]
  obtain ⟨w, hw, hvalid, heq⟩ := he O p
  refine ⟨w, hw, fun r hr ↦ ⟨hvalid.mono hr, ?_⟩⟩
  rw [Function.comp_apply, Function.comp_apply, applyWord_eq_globalWord_of_valid (hvalid.mono hr),
    ← applyWord_eq_globalWord_of_valid hvalid, heq]

/-- The word for a gluing and state can be chosen before the radius. -/
theorem realize_above_uniform (d : ℕ) (hn : n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12) :
    ∃ (s : ℝ) (P : State d → ℂ) (W : Set (List Letter)),
      Irrational s ∧ s ∈ Ioo 0 1 ∧ Function.Injective P ∧ W.Finite ∧
      ∀ (O : Origami d) (p : State d), ∃ w ∈ W, ∀ r ≥ criticalRadius n,
        WordValid n r w (P p) (P p) ∧ applyWord n r w (P p) = P (O.step s p) := by
  obtain ⟨s, P, W, hs, hm, hi, hf, _, hw⟩ := realize_affine_uniform d hn
  exact ⟨s, P, W, hs, hm, hi, hf, hw⟩

/-- Sharp threshold for an arbitrary nonempty square gluing, including disconnected ones. -/
theorem realized_iff (O : Origami d) (hd : 0 < d) (hn : n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12) :
    (∃ s : ℝ, Irrational s ∧ s ∈ Ioo 0 1 ∧ O.Realized n r s) ↔ criticalRadius n ≤ r := by
  constructor
  · rintro ⟨s, hs, _, h⟩
    exact h.criticalRadius_le hd hs
  · intro hr
    obtain ⟨s, P, W, hs, hm, hi, hf, hw⟩ := realize_above_uniform d hn
    refine ⟨s, hs, hm, P, W, hi, hf, fun p ↦ ?_⟩
    obtain ⟨w, hmem, he⟩ := hw O p
    exact ⟨w, hmem, he r hr⟩

theorem realized_iff_infinite_GG (O : Origami d) (hd : 0 < d)
    (hn : n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12) :
    (∃ s : ℝ, Irrational s ∧ s ∈ Ioo 0 1 ∧ O.Realized n r s) ↔ Infinite (GG n n r r) := by
  constructor
  · rintro ⟨s, hs, _, h⟩
    exact h.infinite_GG hd hs
  · exact fun h ↦ (O.realized_iff hd hn).mpr (criticalRadius_le h)

/-- Witnesses with one vertex and arbitrarily negative Euler characteristic. -/
theorem dihedral_realized_iff (g : ℕ) (hn : n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 12) :
    ((dihedral g).Transitive ∧ Nat.card (dihedral g).Vertex = 1 ∧
      (dihedral g).euler = -2 * (g : ℤ) ∧
      ∃ s : ℝ, Irrational s ∧ s ∈ Ioo 0 1 ∧ (dihedral g).Realized n r s) ↔
      criticalRadius n ≤ r := by
  obtain ⟨ht, hv, _, he⟩ := dihedral_cells g
  simp only [ht, hv, he, true_and, realized_iff _ (Nat.succ_pos _) hn]

end TDCSG.Suspension.Origami
