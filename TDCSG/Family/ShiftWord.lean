/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameSet
import TDCSG.CriticalRadius.FrameTileConverse

/-!
# Small translation words in infinite disk groups

Two nearby reachable frames with the same rotation factor give an active translation word.
Starting at the image of the first frame, undo its word and then apply the word of the second
frame. Infinite disk groups admit translations of this kind with arbitrarily small displacement.
-/

@[expose] public section

open Complex Metric
open TDCSG.CriticalRadius

namespace TDCSG.Family

/-- The letter describing the inverse of a disk turn. -/
def inverseLetter : Letter → Letter
  | .a => .aInv
  | .aInv => .a
  | .b => .bInv
  | .bInv => .b

private theorem inverseLetter_center (l : Letter) : (inverseLetter l).center = l.center := by
  cases l <;> rfl

private theorem inverseLetter_glob (n : ℕ) (l : Letter) (z : ℂ) :
    (inverseLetter l).glob n (l.glob n z) = z := by
  have hfactor : (inverseLetter l).factor n * l.factor n = 1 := by
    cases l <;> simp [inverseLetter, Letter.factor, ← Complex.exp_add]
  simp only [Letter.glob, inverseLetter_center, add_sub_cancel_left, ← mul_assoc, hfactor, one_mul,
    add_sub_cancel]

/-- Appending words applies the global action of the first and then the second. -/
theorem globalWord_append (n : ℕ) (w v : List Letter) (z : ℂ) :
    globalWord n (w ++ v) z = globalWord n v (globalWord n w z) := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih => exact ih (l.glob n z)

private theorem wordValid_append_self_iff {n : ℕ} {r : ℝ} {w v : List Letter} {z : ℂ} :
    WordValid n r (w ++ v) z z ↔
      WordValid n r w z z ∧ WordValid n r v (globalWord n w z) (globalWord n w z) := by
  induction w generalizing z with
  | nil => simp [WordValid, globalWord]
  | cons l w ih =>
    simp only [List.cons_append, WordValid, globalWord, ih]
    tauto

/-- Reversing the order and inverting every letter undoes the global word. -/
theorem globalWord_reverse_inverse (n : ℕ) (w : List Letter) (z : ℂ) :
    globalWord n (w.reverse.map inverseLetter) (globalWord n w z) = z := by
  induction w generalizing z with
  | nil => rfl
  | cons l w ih =>
    rw [List.reverse_cons, List.map_append, globalWord_append]
    change (inverseLetter l).glob n
      (globalWord n (w.reverse.map inverseLetter) (globalWord n w (l.glob n z))) = z
    rw [ih, inverseLetter_glob]

/-- An active word can be reversed at its endpoint without changing the radius. -/
theorem wordValid_reverse_inverse {n : ℕ} {r : ℝ} {w : List Letter} {z : ℂ}
    (hw : WordValid n r w z z) :
    WordValid n r (w.reverse.map inverseLetter) (globalWord n w z) (globalWord n w z) := by
  induction w generalizing z with
  | nil => trivial
  | cons l w ih =>
    obtain ⟨hz, _, hw⟩ := hw
    rw [List.reverse_cons, List.map_append, wordValid_append_self_iff]
    refine ⟨ih hw, ?_⟩
    change WordValid n r [inverseLetter l]
      (globalWord n (w.reverse.map inverseLetter) (globalWord n w (l.glob n z)))
      (globalWord n (w.reverse.map inverseLetter) (globalWord n w (l.glob n z)))
    rw [globalWord_reverse_inverse]
    have hmem : l.glob n z ∈ closedBall (inverseLetter l).center r := by
      rw [inverseLetter_center, mem_closedBall, dist_eq_norm, Letter.glob, add_sub_cancel_left,
        norm_mul, l.norm_factor, one_mul, ← dist_eq_norm]
      exact mem_closedBall.1 hz
    exact ⟨hmem, hmem, trivial⟩

/-- An infinite two-disk group admits valid words with arbitrarily small nonzero global
translation displacements. -/
theorem exists_small_translation_word {n : ℕ} {r : ℝ} (hr : Infinite (GG n n r r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p v : ℂ) (w : List Letter),
      v ≠ 0 ∧ ‖v‖ < ε ∧ WordValid n r w p p ∧ (∀ z, globalWord n w z = z + v) := by
  have hn := order_ne_zero_of_nonempty (n := n) ⟨r, hr⟩
  obtain ⟨p, hp⟩ := infinite_GG_iff_exists_infinite_orbit.1 hr
  obtain ⟨v, w, d, ht, hv, hw⟩ := exists_frameTile_of_infinite_orbit hn hp hε
  have hshift : ∃ t : ℂ, FrameShift n r p t ∧ t ≠ 0 ∧ ‖t‖ < ε := by
    by_cases hvne : v = 0
    · refine ⟨w, ht.shift_w, fun hwzero ↦ ?_, hw⟩
      obtain ⟨α, β, _, _, hd⟩ := ht.exists_smul_add_smul
      have hdz : d = 0 := by simpa [hvne, hwzero] using hd
      exact ht.nat_smul_ne 1 one_pos 0 0 (by simp [hdz, hvne, hwzero])
    · exact ⟨v, ht.shift_v, hvne, hv⟩
  obtain ⟨t, ⟨u, b, hf, hg⟩, htne, htlt⟩ := hshift
  have hunorm : ‖u‖ = 1 := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
  have hune : u ≠ 0 := norm_ne_zero_iff.1 (hunorm.symm ▸ one_ne_zero)
  obtain ⟨f, hfv, hfg, _⟩ := exists_word_of_reachableFrame hf
  obtain ⟨g, hgv, hgg, _⟩ := exists_word_of_reachableFrame hg
  refine ⟨globalWord n f p, u * t, f.reverse.map inverseLetter ++ g, mul_ne_zero hune htne,
    by simpa only [norm_mul, hunorm, one_mul] using htlt, ?_, ?_⟩
  · refine wordValid_append_self_iff.2 ⟨wordValid_reverse_inverse hfv, ?_⟩
    rwa [globalWord_reverse_inverse]
  · intro z
    obtain ⟨y, hy⟩ : ∃ y, globalWord n f y = z := by
      refine ⟨(z - b) / u, ?_⟩
      rw [hfg, mul_div_cancel₀ _ hune, sub_add_cancel]
    rw [← hy, globalWord_append, globalWord_reverse_inverse, hgg, hfg]
    ring

end TDCSG.Family

end
