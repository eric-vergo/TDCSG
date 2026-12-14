/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MixedSpellingWord

/-!
# Bounded translations preserving both signed exponent sums

Use a two-block representative for each pair of exponents. Factoring to the right
keeps all previously extracted translations unchanged.
-/

@[expose] public noncomputable section

open Complex Metric TDCSG.Physics.SpinMask TDCSG.Supercritical
open scoped Real ComplexConjugate

namespace TDCSG.Walls.MixedSpelling

variable {m n : ℕ} {s : ℝ} {x y : ℂ} {u w : Word}

/-- A translation with a short spelling of zero total at both centres. -/
def Move (m n : ℕ) (d : ℂ) : Prop :=
  ∃ w : Word, w.length ≤ 6 ∧ turns w = 0 ∧ ∀ z, point m n w z = z + d

theorem Move.neg {d : ℂ} (h : Move m n d) : Move m n (-d) := by
  obtain ⟨w, hw, ht, hp⟩ := h
  refine ⟨undo w, by simpa [undo], by simp [ht], fun z ↦ ?_⟩
  have he := undo_point (m := m) (n := n) w z
  rw [hp] at he
  exact (eq_sub_of_add_eq he).trans (sub_eq_add_neg _ _)

/-- Endpoints of norm at most nineteen suffice for a six-block move at radius 25. -/
theorem Move.spells {d : ℂ} (h : Move m n d) (hs : 25 ≤ s) (hx : ‖x‖ ≤ 19)
    (hy : ‖x + d‖ ≤ 19) : Spells m n s x (x + d) 0 := by
  obtain ⟨w, hw, ht, hp⟩ := h
  refine ⟨w, active_of_cost ?_, hp _, ht⟩
  rw [hp]
  have : (w.length : ℝ) ≤ 6 := by exact_mod_cast hw
  linarith

/-- Chronologically, a right turn followed by a left turn. -/
def rep (i j : ℤ) : Word := [(false, i), (true, j)]

/-- Translation of the right-left and left-right exchange. -/
def chord (m n : ℕ) (i j : ℤ) := -2 * (1 - root m ^ i) * (1 - root n ^ j)

theorem exchange (i j : ℤ) (z : ℂ) :
    point m n (rep i j) z = point m n [(true, j), (false, i)] z + chord m n i j := by
  simp only [point, rep, rot, center, order, leftCenter, rightCenter, Bool.false_eq_true,
    ite_false, ite_true, chord]
  ring

private theorem difference (a b : Word) (d : ℂ) (hl : a.length + b.length ≤ 6)
    (ht : turns a = turns b) (hp : ∀ z, point m n a z = point m n b z + d) : Move m n d := by
  refine ⟨a ++ undo b, by simpa [undo], by simp [ht], fun z ↦ ?_⟩
  rw [point_append, hp, undo_point]

theorem move_chord (m n : ℕ) (i j : ℤ) : Move m n (chord m n i j) :=
  difference (rep i j) [(true, j), (false, i)] _ (by simp [rep])
    (by funext b; cases b <;> simp [rep, turns]) (exchange i j)

/-- Rotating by any left power costs at most two additional blocks. -/
theorem move_rotated (m n : ℕ) (i j k : ℤ) : Move m n (root m ^ k * chord m n i j) := by
  apply difference ([(false, k)] ++ rep i j) ([(false, k)] ++ [(true, j), (false, i)])
  · simp [rep]
  · funext b; cases b <;> simp [rep, turns]
  intro z
  rw [point_append, point_append, exchange]
  simp only [point, rot, order, Bool.false_eq_true, ite_false]
  ring

theorem norm_chord (m n : ℕ) (i j : ℤ) : ‖chord m n i j‖ ≤ 8 := by
  have h (l : ℕ) (k : ℤ) : ‖1 - root l ^ k‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    simp [norm_zpow]
    norm_num
  rw [chord, norm_mul, norm_mul, norm_neg]
  norm_num
  calc
    _ ≤ (2 : ℝ) * 2 * 2 := by gcongr <;> apply h
    _ = 8 := by norm_num

/-- A finite sum of short translations, each of size at most eight. -/
inductive Offset (m n : ℕ) : ℂ → Prop
  | zero : Offset m n 0
  | step {d e : ℂ} : Offset m n d → Move m n e → ‖e‖ ≤ 8 → Offset m n (d + e)

/-- A signed Schreier decomposition retaining the full turn counts. -/
theorem decompose (m n : ℕ) (w : Word) :
    ∃ i j d, turns (rep i j) = turns w ∧ Offset m n d ∧
      ∀ z, point m n w z = point m n (rep i j) z + d := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨0, 0, 0, ?_, .zero, fun z ↦ ?_⟩
    · funext b; simp [turns, rep]
    · simp [point, rep]
  | append_singleton w p ih =>
    obtain ⟨i, j, d, ht, hd, hp⟩ := ih
    obtain ⟨b, k⟩ := p
    cases b
    · refine ⟨i + k, j, d + -(root m ^ i * chord m n k j), ?_,
        hd.step (move_rotated m n k j i).neg ?_, fun z ↦ ?_⟩
      · rw [turns_append, ← ht]
        funext b; cases b <;> simp [turns, rep]
      · simpa [norm_mul, norm_zpow] using norm_chord m n k j
      rw [point_append, hp]
      have he := exchange (m := m) (n := n) k j z
      simp only [point, rep] at he ⊢
      rw [← rot_add, show rot m n true j (rot m n false k z) =
          rot m n false k (rot m n true j z) - chord m n k j by exact eq_sub_of_add_eq' (by
            rw [he, add_comm])]
      simp only [rot, order, Bool.false_eq_true, ite_false]
      ring
    · refine ⟨i, j + k, d, ?_, hd, fun z ↦ ?_⟩
      · rw [turns_append, ← ht]
        funext b; cases b <;> simp [turns, rep]
      rw [point_append, hp]
      simp [point, rep, rot_add]

end TDCSG.Walls.MixedSpelling
