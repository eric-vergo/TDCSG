/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.WordIsolation

/-!
# Finite isolation from a translation word

For a word that translates by a nonzero vector, the first repetition that ceases to be feasible
at the given radius becomes feasible after enlarging the radius by the norm of the vector.
-/

@[expose] public section

open Metric
open scoped Real

namespace TDCSG.Family

/-- Validity of a concatenation at a seed is validity of each word at its starting point. -/
theorem wordValid_append_iff {n : ℕ} {r : ℝ} (u w : List Letter) (p : ℂ) :
    WordValid n r (u ++ w) p p ↔
      WordValid n r u p p ∧ WordValid n r w (globalWord n u p) (globalWord n u p) := by
  induction u generalizing p with
  | nil => simp [WordValid, globalWord]
  | cons l u ih =>
    simp only [List.cons_append, globalWord, WordValid, ih]
    tauto

/-- A word remains valid after moving its seed by a vector and enlarging the radius by the
norm of that vector. -/
theorem wordValid_add {n : ℕ} {r : ℝ} {w : List Letter} {p v : ℂ}
    (h : WordValid n r w p p) : WordValid n (r + ‖v‖) w (p + v) (p + v) := by
  induction w generalizing p v with
  | nil => trivial
  | cons l w ih =>
    have hnorm : dist (p + v) p = ‖v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    have hmem : p + v ∈ closedBall l.center (r + ‖v‖) := by
      exact (dist_triangle (p + v) p l.center).trans
        (by linarith [mem_closedBall.1 h.1])
    have he : l.glob n (p + v) = l.glob n p + l.factor n * v := by
      simp only [Letter.glob]
      ring
    have htail := ih (v := l.factor n * v) h.2.2
    rw [norm_mul, l.norm_factor, one_mul, ← he] at htail
    exact ⟨hmem, hmem, htail⟩

/-- A valid word that translates by a nonzero vector gives a finitely isolated point at a
larger radius, within the norm of the translation vector. -/
theorem exists_finitelyIsolated_of_translation {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    {p v : ℂ} (hv : v ≠ 0) {w : List Letter} (hw : WordValid n r w p p)
    (ht : ∀ z, globalWord n w z = z + v) :
    ∃ s : ℝ, r < s ∧ s ≤ r + ‖v‖ ∧ ∃ q, FinitelyIsolated n s q := by
  have hne : w ≠ [] := by
    intro hnil
    exact hv (by simpa [hnil, globalWord] using (ht 0).symm)
  obtain ⟨l, u, hcons⟩ := List.exists_cons_of_ne_nil hne
  let W (k : ℕ) := (List.replicate k w).flatten
  have hW (k : ℕ) : W (k + 1) = w ++ W k := by simp [W, List.replicate_succ]
  have hhead {q : ℂ} (h : WordValid n r w q q) : q ∈ closedBall l.center r := by
    rw [hcons] at h
    exact h.1
  have hlast (k : ℕ) {q : ℂ} (h : WordValid n r (W (k + 1)) q q) :
      q + (k : ℂ) * v ∈ closedBall l.center r := by
    induction k generalizing q with
    | zero =>
      rw [hW, wordValid_append_iff] at h
      simpa only [Nat.cast_zero, zero_mul, add_zero] using hhead h.1
    | succ k ih =>
      rw [hW, wordValid_append_iff, ht] at h
      convert ih h.2 using 1
      push_cast
      ring
  have hex : ∃ k : ℕ, ∀ q : ℂ, ¬ WordValid n r (W k) q q := by
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * r / ‖v‖)
    refine ⟨k + 1, fun q hq ↦ ?_⟩
    have hq₁ := hlast k hq
    rw [hW, wordValid_append_iff] at hq
    have hq₀ := hhead hq.1
    have hd : dist (q + (k : ℂ) * v) q ≤ 2 * r := by
      have h₀ := mem_closedBall.1 hq₀
      have h₁ := mem_closedBall.1 hq₁
      linarith [dist_comm l.center q, dist_triangle (q + (k : ℂ) * v) l.center q]
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_natCast] at hd
    exact ((div_lt_iff₀ hvpos).1 hk).not_ge hd
  classical
  let k := Nat.find hex
  have hbad : ∀ q : ℂ, ¬ WordValid n r (W k) q q := Nat.find_spec hex
  have hk : 1 < k := by
    by_contra! h
    rcases (show k = 0 ∨ k = 1 by omega) with hz | ho
    · exact hbad p (by simp [W, hz, WordValid])
    · exact hbad p (by simpa [W, ho] using hw)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hjlt : j < k := by omega
  have hprev := Nat.find_min hex hjlt
  push Not at hprev
  obtain ⟨q, hq⟩ := hprev
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hfirst := hq
  rw [hi, hW, wordValid_append_iff] at hfirst
  -- After the first copy, replay the shorter feasible word at a translated seed.
  have hupper : WordValid n (r + ‖v‖) (W k) q q := by
    rw [hj, hW, wordValid_append_iff, ht]
    exact ⟨hfirst.1.mono (le_add_of_nonneg_right (norm_nonneg _)), wordValid_add hq⟩
  exact exists_finitelyIsolated_of_word_gap hn hr hupper hbad

end TDCSG.Family

end
