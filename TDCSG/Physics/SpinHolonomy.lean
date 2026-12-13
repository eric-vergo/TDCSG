/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinTransport
public import TDCSG.Suspension.Obstruction

/-!
# Holonomy of the prescribed returns

For normalized x, N returns and p = (⌊x + Nτ⌋, N), the target matrix is
χ(p) • affineFrame (C.period p), with χ(m,k) = (-1)^(k-m) for order five
and χ = 1 for order ten. The cover on lattices preserves the first character,
so its pullback disagrees with the second one.
-/

@[expose] public section

open TDCSG.Family TDCSG.Suspension Matrix Set
open scoped ComplexConjugate goldenRatio

namespace TDCSG.Physics

noncomputable section

/-- Phase of a word when all its letters are active. -/
def wordPhase (n : ℕ) (w : List Letter) : ℂ :=
  Family.phase (encode n (criticalRadius n)) ^ turns w

theorem wordPhase_append (n : ℕ) (w u : List Letter) :
    wordPhase n (w ++ u) = wordPhase n w * wordPhase n u := by
  have hn : Family.phase (encode n (criticalRadius n)) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  simp [wordPhase, turns, zpow_add₀ hn]

theorem five_branches :
    wordPhase 5 fiveChord.first = -1 ∧ wordPhase 5 fiveChord.second = -1 ∧
      wordPhase 5 fiveChord.third = 1 := by
  have hp : Family.phase (encode 5 (criticalRadius 5)) ^ (5 : ℤ) = -1 := by
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast,
      phase_encode _ fiveChord.radius_pos, ← Complex.exp_nat_mul, mul_neg,
      mul_div_cancel₀ _ (by norm_num), Complex.exp_neg_pi_mul_I]
  unfold wordPhase
  rw [show turns fiveChord.first = -5 by decide, show turns fiveChord.second = 5 by decide,
    show turns fiveChord.third = 0 by decide, zpow_neg, hp]
  simp

theorem ten_branches :
    wordPhase 10 tenChord.first = 1 ∧ wordPhase 10 tenChord.second = 1 ∧
      wordPhase 10 tenChord.third = 1 := by
  unfold wordPhase
  rw [show turns tenChord.first = 0 by decide, show turns tenChord.second = 0 by decide,
    show turns tenChord.third = 0 by decide]
  simp

/-- The sign on the suspension lattice, in horizontal and vertical coordinates. -/
def fiveSign (p : ℤ × ℤ) : ℂ := (-1 : ℂ) ^ (p.2 - p.1)

theorem fiveSign_add (p q : ℤ × ℤ) : fiveSign (p + q) = fiveSign p * fiveSign q := by
  simp only [fiveSign, Prod.fst_add, Prod.snd_add, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  congr 1
  ring

theorem fiveSign_cases (p : ℤ × ℤ) : fiveSign p = 1 ∨ fiveSign p = -1 := by
  rw [fiveSign, neg_one_zpow_eq_ite]
  split <;> simp

private theorem five_phase_length (t : ℝ) (k : ℕ) :
    wordPhase 5 (fiveChord.path t k) =
      (-1 : ℂ) ^ (6 * (k : ℤ) - (fiveChord.path t k).length) := by
  induction k generalizing t with
  | zero => simp [Chord.path, wordPhase, turns]
  | succ k ih =>
    have he : wordPhase 5 (fiveChord.word t) =
        (-1 : ℂ) ^ (6 - ((fiveChord.word t).length : ℤ)) := by
      unfold Chord.word
      split
      · rw [five_branches.1, show fiveChord.first.length = 5 from rfl]
        norm_num
      split
      · rw [five_branches.2.1, show fiveChord.second.length = 5 from rfl]
        norm_num
      · rw [five_branches.2.2, show fiveChord.third.length = 6 from rfl]
        norm_num
    rw [Chord.path, wordPhase_append, he, ih, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      List.length_append]
    congr 1
    push_cast
    ring

theorem five_phase {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ) :
    wordPhase 5 (fiveChord.path (fiveChord.phase x) k) = fiveSign (⌊x + k * alpha⌋, k) := by
  have h := fiveChord_path_length hx k
  rw [clock_eq _ _ _ hx, one_mul] at h
  have he : ((fiveChord.path (fiveChord.phase x) k).length : ℤ) =
      (k : ℤ) * 5 + ⌊x + k * alpha⌋ := by exact_mod_cast h
  rw [five_phase_length, he, fiveSign]
  dsimp
  congr 1
  ring

theorem ten_phase (t : ℝ) (k : ℕ) : wordPhase 10 (tenChord.path t k) = 1 := by
  induction k generalizing t with
  | zero => simp [Chord.path, wordPhase, turns]
  | succ k ih =>
    rw [Chord.path, wordPhase_append, ih, mul_one, Chord.word]
    split
    · exact ten_branches.1
    split
    · exact ten_branches.2.1
    · exact ten_branches.2.2

/-- The complete matrix, including the displacement column. -/
theorem lifted_path {n : ℕ} (C : Chord n) {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ)
    {s : ℂ} (he : wordPhase n (C.path (C.phase x) k) = s) (hs : s = 1 ∨ s = -1) :
    liftedWord n (criticalRadius n) (C.path (C.phase x) k) (C.point (C.phase x)) =
      s • affineFrame (C.period (⌊x + k * C.tau⌋, k)) := by
  have hm := liftedWord_frame C.radius_pos (C.path_valid (C.phase_mem hx) k)
  rw [← wordPhase, he, C.path_global, add_sub_cancel] at hm
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
    M * affineFrame (-C.point (C.phase x))) hm
  rw [Matrix.mul_assoc, affineFrame_mul, add_neg_cancel, affineFrame_zero, mul_one] at h
  rw [h, ← C.displacement hx, rotor]
  rcases hs with rfl | rfl <;> simp [affineFrame_mul, sub_eq_add_neg]

theorem five_lifted_path {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ) :
    liftedWord 5 (criticalRadius 5) (fiveChord.path (fiveChord.phase x) k)
        (fiveChord.point (fiveChord.phase x)) =
      fiveSign (⌊x + k * alpha⌋, k) • affineFrame (fiveChord.period (⌊x + k * alpha⌋, k)) := by
  simpa only [fiveChord_tau] using lifted_path fiveChord hx k (five_phase hx k) (fiveSign_cases _)

theorem ten_lifted_path {x : ℝ} (hx : x ∈ Ico 0 1) (k : ℕ) :
    liftedWord 10 (criticalRadius 10) (tenChord.path (tenChord.phase x) k)
        (tenChord.point (tenChord.phase x)) =
      affineFrame (tenChord.period (⌊x + k * beta⌋, k)) := by
  simpa only [tenChord_tau, one_smul] using
    lifted_path tenChord hx k (ten_phase _ k) (Or.inl rfl)

/-- Pullback along the same map as in `transverse_cover`. -/
theorem fiveSign_cover (m k : ℤ) : fiveSign (-5 * m + 2 * k, k) = fiveSign (m, k) := by
  have he : k - (-5 * m + 2 * k) = (k - m) + (3 * m - k + (3 * m - k)) := by ring
  have hv : Even (3 * m - k + (3 * m - k)) := ⟨_, rfl⟩
  simp only [fiveSign, he]
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hv.neg_one_zpow, mul_one]
theorem cover_character_nontrivial :
    ∃ m k : ℤ, fiveSign (-5 * m + 2 * k, k) ≠ 1 := by
  refine ⟨0, 1, ?_⟩
  rw [fiveSign_cover]
  norm_num [fiveSign]

/-- The section comparison fails even when both one-step words have strict disk tests. -/
theorem regular_mismatch :
    ∃ x ∈ Ico (0 : ℝ) 1, tenChord.Regular (tenChord.phase x) ∧
      fiveChord.Regular (fiveChord.phase (project x)) ∧
      wordPhase 10 (tenChord.word (tenChord.phase x)) ≠
        wordPhase 5 (fiveChord.word (fiveChord.phase (project x))) := by
  refine ⟨9 / 50, by norm_num, ?_⟩
  have hp : project (9 / 50) = 1 / 10 := by
    have hf : ⌊-(5 * (9 / 50 : ℝ))⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
    rw [project, Int.fract, hf]
    norm_num
  rw [hp]
  have hu : φ < 9 / 5 := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have ht : tenChord.phase (9 / 50) < 1 - φ := by
    change (2 * (9 / 50) - 1) * (2 * φ - 1) < 1 - φ
    linarith [Real.one_lt_goldenRatio]
  have hf : fiveChord.phase (1 / 10) < 1 - φ := by
    change (2 * (1 / 10) - 1) * 1 < 1 - φ
    linarith
  refine ⟨⟨⟨?_, ht.trans (tenChord.switch_lt.trans tenChord.cut_lt)⟩,
    ht.ne, (ht.trans tenChord.switch_lt).ne⟩, ⟨⟨?_, hf.trans
    (fiveChord.switch_lt.trans fiveChord.cut_lt)⟩, hf.ne, (hf.trans fiveChord.switch_lt).ne⟩, ?_⟩
  · unfold Chord.phase
    linarith [tenChord.half_pos]
  · unfold Chord.phase
    linarith [fiveChord.half_pos]
  · rw [Chord.word, ite_eq_left ht, Chord.word, ite_eq_left hf, ten_branches.1, five_branches.1]
    norm_num

end
end TDCSG.Physics
end
