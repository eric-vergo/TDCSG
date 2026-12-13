/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.IsolatedOrbits
public import TDCSG.Family.RepeatWord

/-!
# A validity margin at an isolated point

The middle copy of a minimally feasible odd repetition of a translation word has a validity
margin determined by the separation between the first and last starting points.
-/

@[expose] public section

open Metric
open scoped Real

namespace TDCSG.Family

private theorem wordValid_repeat_iff {n : ℕ} {r : ℝ} {w : List Letter} {p v : ℂ}
    (ht : ∀ z, globalWord n w z = z + v) (k : ℕ) :
    WordValid n r (List.replicate k w).flatten p p ↔
      ∀ j < k, WordValid n r w (p + (j : ℂ) * v) (p + (j : ℂ) * v) := by
  induction k generalizing p with
  | zero => simp [WordValid]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, wordValid_append_iff, ht, ih]
    have he (j : ℕ) : p + v + (j : ℂ) * v = p + (j.succ : ℂ) * v := by
      push_cast
      ring
    constructor
    · rintro ⟨h₀, h⟩ j hj
      cases j with
      | zero => simpa using h₀
      | succ j => simpa only [he] using h j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj ↦ ?_⟩
      rw [he]
      exact h j.succ (by omega)

/-- A nonzero translation word valid below a given radius yields a nearby higher radius with
an isolated point. The original word is valid there at a radius reduced by the stated margin. -/
theorem exists_finitelyIsolated_with_margin {n : ℕ} (hn : n ≠ 0) {s a : ℝ}
    (hs : 0 ≤ s) (ha : s < a) {p v : ℂ} (hv : v ≠ 0) {w : List Letter}
    (hw : WordValid n s w p p) (ht : ∀ z, globalWord n w z = z + v) :
    ∃ t : ℝ, a < t ∧ t ≤ a + ‖v‖ ∧ ∃ q : ℂ, FinitelyIsolated n t q ∧
      WordValid n (Real.sqrt (t ^ 2 - (a - s) ^ 2)) w q q := by
  have ha₀ : 0 ≤ a := hs.trans ha.le
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hwne : w ≠ [] := by
    intro h
    exact hv (by simpa [h, globalWord] using (ht 0).symm)
  obtain ⟨l, ws, hwcons⟩ := List.exists_cons_of_ne_nil hwne
  have hhead {z : ℂ} (hz : WordValid n a w z z) : z ∈ closedBall l.center a := by
    rw [hwcons] at hz
    exact hz.1
  let W (k : ℕ) := (List.replicate (2 * k + 1) w).flatten
  have hex : ∃ k : ℕ, ∀ x : ℂ, ¬ WordValid n a (W k) x x := by
    obtain ⟨k, hk⟩ := exists_nat_gt (a / ‖v‖)
    refine ⟨k, fun x hx ↦ ?_⟩
    have hxall := (wordValid_repeat_iff ht (2 * k + 1)).1 hx
    have h₀ : x ∈ closedBall l.center a := by simpa using hhead (hxall 0 (by omega))
    have h₁ := hhead (hxall (2 * k) (by omega))
    have hd : dist (x + ((2 * k : ℕ) : ℂ) * v) x ≤ 2 * a := by
      linarith [mem_closedBall.1 h₀, mem_closedBall.1 h₁, dist_comm l.center x,
        dist_triangle (x + ((2 * k : ℕ) : ℂ) * v) l.center x]
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_natCast] at hd
    push_cast at hd
    linarith [(div_lt_iff₀ hvpos).1 hk]
  classical
  let k := Nat.find hex
  have hbad : ∀ x : ℂ, ¬ WordValid n a (W k) x x := Nat.find_spec hex
  have hk : k ≠ 0 := by
    intro h
    exact hbad p (by simpa [W, h] using hw.mono ha.le)
  -- Centering the repetition on p works whenever every shift fits in the original slack.
  have hmargin : a - s < (k : ℝ) * ‖v‖ := by
    by_contra! h
    apply hbad (p - (k : ℂ) * v)
    apply (wordValid_repeat_iff ht (2 * k + 1)).2
    intro j hj
    have hjreal : (j : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show j ≤ 2 * k by omega)
    have hnorm : ‖((j : ℂ) - (k : ℂ)) * v‖ ≤ (k : ℝ) * ‖v‖ := by
      rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (norm_nonneg _)
    have hshift := (wordValid_add (v := ((j : ℂ) - (k : ℂ)) * v) hw).mono
      (show s + ‖((j : ℂ) - (k : ℂ)) * v‖ ≤ a by linarith)
    convert hshift using 1 <;> ring
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hprev := Nat.find_min hex (show m < k by omega)
  push Not at hprev
  obtain ⟨y, hy⟩ := hprev
  have hyall := (wordValid_repeat_iff ht (2 * m + 1)).1 hy
  have hlarge : WordValid n (a + ‖v‖) (W k) (y - v) (y - v) := by
    have hjbound : 2 * k + 1 = 2 * m + 3 := by omega
    apply (wordValid_repeat_iff ht (2 * k + 1)).2
    intro j hj
    rw [hjbound] at hj
    cases j with
    | zero =>
      have h₀ : WordValid n a w y y := by simpa using hyall 0 (by omega)
      simpa only [norm_neg, Nat.cast_zero, zero_mul, add_zero, sub_eq_add_neg] using
        (wordValid_add (v := -v) h₀)
    | succ j =>
      rw [show y - v + (j.succ : ℂ) * v = y + (j : ℂ) * v by push_cast; ring]
      by_cases hj' : j < 2 * m + 1
      · exact (hyall j hj').mono (le_add_of_nonneg_right (norm_nonneg _))
      · have hlast := wordValid_add (v := v) (hyall (2 * m) (by omega))
        rwa [show y + ((2 * m : ℕ) : ℂ) * v + v = y + (j : ℂ) * v by
          rw [show j = 2 * m + 1 by omega]
          push_cast
          ring] at hlast
  obtain ⟨t, hat, htv, x, hix, hx⟩ :=
    exists_finitelyIsolated_and_wordValid_of_word_gap hn ha₀ hlarge hbad
  have hxall := (wordValid_repeat_iff ht (2 * k + 1)).1 hx
  let z := x + ((2 * k : ℕ) : ℂ) * v
  let q := x + (k : ℂ) * v
  have h₀ : WordValid n t w x x := by simpa using hxall 0 (by omega)
  have h₁ : WordValid n t w z z := hxall (2 * k) (by omega)
  have hmid : (x + z) / 2 = q := by
    dsimp [z, q]
    push_cast
    ring
  have hdist : dist x z = 2 * ((k : ℝ) * ‖v‖) := by
    rw [dist_comm, dist_eq_norm]
    dsimp [z]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_natCast]
    push_cast
    ring
  have hle : √(t ^ 2 - dist x z ^ 2 / 4) ≤ √(t ^ 2 - (a - s) ^ 2) := by
    apply Real.sqrt_le_sqrt
    rw [hdist]
    nlinarith [pow_le_pow_left₀ (sub_nonneg.2 ha.le) hmargin.le 2]
  have hq (j : ℕ) (hj : j ≤ k) : x + (j : ℂ) * v ∈ orbit n n t t x := by
    induction j with
    | zero => simpa using mem_orbit_self n n t t x
    | succ j ih =>
      have hwj := hxall j (by omega)
      have happ : applyWord n t w (x + (j : ℂ) * v) = globalWord n w (x + (j : ℂ) * v) := by
        simpa using applyWord_segment hwj (s := 0) (by simp)
      have hnext := applyWord_mem_orbit w (ih (by omega))
      rw [happ, ht] at hnext
      convert hnext using 1
      push_cast
      ring
  exact ⟨t, hat, htv, q, hix.of_mem_orbit (hq k le_rfl),
    hmid ▸ (wordValid_midpoint h₀ h₁).mono hle⟩

end TDCSG.Family

end
