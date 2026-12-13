/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

/-!
# Bounded walks for integral combinations of planar vectors

Interpolate in the coefficient space and round each coordinate down. Consecutive rounded
vectors differ by at most one in every coordinate. Updating one coordinate at a time
costs at most one further sum of the lengths of the generators in rounding error.
-/

public section

namespace TDCSG.Continuation

variable {n : ℕ} {v : Fin n → ℂ} {R D : ℝ}

private theorem norm_partial_sum_le (hD : 0 ≤ D) (hv : ∀ i, ‖v i‖ ≤ D) (s : Finset (Fin n)) :
    ‖∑ i ∈ s, v i‖ ≤ n * D := by
  calc
    _ ≤ ∑ _i ∈ s, D := norm_sum_le_of_le s (fun i _ ↦ hv i)
    _ = (s.card : ℝ) * D := by simp
    _ ≤ n * D := by
      have hs : s.card ≤ n := by simpa using s.card_le_univ
      gcongr

private theorem norm_rounded_le (hD : 0 ≤ D) (hv : ∀ i, ‖v i‖ ≤ D)
    (b : Fin n → ℤ) (x : ℂ) (hx : ‖x‖ ≤ R) (hy : ‖x + ∑ i, (b i : ℂ) * v i‖ ≤ R)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖x + ∑ i, (⌊t * b i⌋ : ℂ) * v i‖ ≤ R + n * D := by
  have hm : ‖x + (t : ℂ) * (∑ i, (b i : ℂ) * v i)‖ ≤ R := by
    have hs := (convex_closedBall (0 : ℂ) R).add_smul_sub_mem
      (Metric.mem_closedBall.mpr ((dist_zero_right x).le.trans hx))
      (Metric.mem_closedBall.mpr ((dist_zero_right _).le.trans hy)) ht
    simpa only [add_sub_cancel_left, Complex.real_smul, Metric.mem_closedBall, dist_zero_right]
      using hs
  let e (i : Fin n) : ℂ := ((⌊t * b i⌋ : ℂ) - (t : ℂ) * b i) * v i
  have he (i : Fin n) : ‖e i‖ ≤ D := by
    have hb : |(⌊t * b i⌋ : ℝ) - t * b i| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le (t * b i), Int.lt_floor_add_one (t * b i)]
    have hc : ‖(⌊t * b i⌋ : ℂ) - (t : ℂ) * b i‖ ≤ 1 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real] at hb
      push_cast at hb
      exact hb
    unfold e
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hv i)
  have hid : x + ∑ i, (⌊t * b i⌋ : ℂ) * v i =
      x + (t : ℂ) * (∑ i, (b i : ℂ) * v i) + ∑ i, e i := by
    simp only [e, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    abel
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add hm (norm_partial_sum_le hD he _))

private theorem step_floor {a b : ℝ} (h : |b - a| ≤ 1) :
    ⌊b⌋ - ⌊a⌋ = -1 ∨ ⌊b⌋ - ⌊a⌋ = 0 ∨ ⌊b⌋ - ⌊a⌋ = 1 := by
  have hu : ⌊b⌋ - ⌊a⌋ < 2 := by
    have : (⌊b⌋ : ℝ) - ⌊a⌋ < 2 := by
      linarith [(abs_le.mp h).2, Int.floor_le b, Int.lt_floor_add_one a]
    exact_mod_cast this
  have hl : -2 < ⌊b⌋ - ⌊a⌋ := by
    have : -2 < (⌊b⌋ : ℝ) - ⌊a⌋ := by
      linarith [(abs_le.mp h).1, Int.floor_le a, Int.lt_floor_add_one b]
    exact_mod_cast this
  omega

private theorem walk_block (hD : 0 ≤ D) (hv : ∀ i, ‖v i‖ ≤ D)
    (P : ℂ → Prop) (step : ∀ z, P z → ‖z‖ ≤ R + 2 * n * D →
      ∀ i, P (z + v i) ∧ P (z - v i))
    {z : ℂ} (hz : P z) (hb : ‖z‖ ≤ R + n * D)
    (d : Fin n → ℂ) (hd : ∀ i, d i = -v i ∨ d i = 0 ∨ d i = v i) (s : Finset (Fin n)) :
    P (z + ∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    have hnorm (j : Fin n) : ‖d j‖ ≤ D := by
      rcases hd j with h | h | h <;> rw [h] <;> simp [hv, hD]
    have hbound : ‖z + ∑ j ∈ s, d j‖ ≤ R + 2 * n * D := by
      linarith [norm_add_le z (∑ j ∈ s, d j), norm_partial_sum_le hD hnorm s]
    obtain ⟨hp, hm⟩ := step _ ih hbound i
    rw [Finset.sum_insert hi, add_comm (d i), ← add_assoc]
    rcases hd i with h | h | h
    · rwa [h, ← sub_eq_add_neg]
    · rwa [h, add_zero]
    · rwa [h]

/-- If both endpoints have norm at most `R`, steps by the signed generators within
radius `R + 2nD` suffice to realize every integral combination connecting them. -/
theorem bounded_lattice_walk (hD : 0 ≤ D) (hv : ∀ i, ‖v i‖ ≤ D)
    (P : ℂ → Prop) (step : ∀ z, P z → ‖z‖ ≤ R + 2 * n * D →
      ∀ i, P (z + v i) ∧ P (z - v i))
    (b : Fin n → ℤ) (x : ℂ) (hP : P x) (hx : ‖x‖ ≤ R)
    (hy : ‖x + ∑ i, (b i : ℂ) * v i‖ ≤ R) :
    P (x + ∑ i, (b i : ℂ) * v i) := by
  let N := (Finset.univ.sup fun i ↦ (b i).natAbs) + 1
  have hN : 0 < (N : ℝ) := by unfold N; positivity
  let t (k : ℕ) : ℝ := k / (N : ℝ)
  let c (k : ℕ) (i : Fin n) : ℤ := ⌊t k * b i⌋
  have hc (k : ℕ) (hk : k ≤ N) : P (x + ∑ i, (c k i : ℂ) * v i) := by
    induction k with
    | zero => simpa [c, t]
    | succ k ih =>
      have ht : t k ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by positivity) hN.le,
          (div_le_one hN).mpr (by exact_mod_cast Nat.le_of_succ_le hk)⟩
      let d (i : Fin n) := (c (k + 1) i : ℂ) * v i - (c k i : ℂ) * v i
      have hd (i : Fin n) : d i = -v i ∨ d i = 0 ∨ d i = v i := by
        have hu : (b i).natAbs ≤ N :=
          (Finset.le_sup (f := fun j ↦ (b j).natAbs) (Finset.mem_univ i)).trans (Nat.le_succ _)
        have hdiff : |t (k + 1) * b i - t k * b i| ≤ 1 := by
          rw [show t (k + 1) * b i - t k * b i = b i / (N : ℝ) by
            unfold t
            push_cast
            ring, abs_div, abs_of_pos hN, div_le_one hN]
          have hi : |b i| ≤ (N : ℤ) := by rw [abs_le]; omega
          exact_mod_cast hi
        unfold d
        rw [← sub_mul, ← Int.cast_sub]
        have hs : c (k + 1) i - c k i = -1 ∨ c (k + 1) i - c k i = 0 ∨
            c (k + 1) i - c k i = 1 := step_floor hdiff
        rcases hs with h | h | h <;> simp [h]
      have hp := walk_block hD hv P step (ih (Nat.le_of_succ_le hk))
        (norm_rounded_le hD hv b x hx hy ht) d hd Finset.univ
      simpa only [d, Finset.sum_sub_distrib, add_assoc, add_sub_cancel] using hp
  simpa [c, t, hN.ne'] using hc N le_rfl

end TDCSG.Continuation

end
