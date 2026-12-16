/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskEqual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Smoothing by a lazy average of three phase translations

Keep the variance of the identity and one step at every iteration.
The displacement of the distinguished step need be nonzero only when
constructing a bounded primitive for a summable function.
-/

namespace TDCSG.Walls.MaskVariance

noncomputable section

/-- A translation decorated by a unit complex multiplier. -/
public structure Step where
  shift : ℂ
  phase : ℂ
  unit : ‖phase‖ = 1

variable (A B D : Step)

/-- The difference in the direction of a step, including its multiplier. -/
@[expose] public def grad (f : ℂ → ℂ) (x : ℂ) : ℂ := f x - A.phase * f (x + A.shift)

/-- Give half the weight to staying put, the rest equally to three steps. -/
@[expose] public def walk (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  (3 * f x + A.phase * f (x + A.shift) + B.phase * f (x + B.shift) +
    D.phase * f (x + D.shift)) / 6

public theorem rotate : walk A B D = walk B D A := by
  funext f x
  unfold walk
  ring

private theorem commute (f : ℂ → ℂ) :
    walk A B D (grad A f) = grad A (walk A B D f) := by
  funext x
  simp only [walk, grad, add_right_comm x]
  ring

private theorem variance (x y z w : ℂ) :
    6 * ‖(3 * x + y + z + w) / 6‖ ^ 2 + 3 / 4 * ‖x - y‖ ^ 2 ≤
      3 * ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  have h : 6 * ‖(3 * x + y + z + w) / 6‖ ^ 2 + 3 / 4 * ‖x - y‖ ^ 2 +
      ‖z - w‖ ^ 2 / 2 + ‖3 * x + y - 2 * z - 2 * w‖ ^ 2 / 12 =
      3 * ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [norm_div, show ‖(6 : ℂ)‖ = 6 by norm_num, div_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    norm_num
    ring
  exact le_trans (le_add_of_nonneg_right (by positivity)) <|
    le_trans (le_add_of_nonneg_right (by positivity)) h.le

private theorem energy (f : ℂ → ℂ) (x : ℂ) :
    6 * ‖walk A B D f x‖ ^ 2 + 3 / 4 * ‖grad A f x‖ ^ 2 ≤
      3 * ‖f x‖ ^ 2 + ‖f (x + A.shift)‖ ^ 2 + ‖f (x + B.shift)‖ ^ 2 +
        ‖f (x + D.shift)‖ ^ 2 := by
  simpa only [walk, grad, norm_mul, A.unit, B.unit, D.unit, one_mul] using
    variance (f x) (A.phase * f (x + A.shift)) (B.phase * f (x + B.shift))
      (D.phase * f (x + D.shift))

/-- Pointwise reverse Poincaré inequality for a phased walk. -/
public theorem smoothing {f : ℂ → ℂ} {M : ℝ} (hf : ∀ z, ‖f z‖ ≤ M) (n : ℕ) (x : ℂ) :
    8 * ‖(walk A B D)^[n + 1] f x‖ ^ 2 +
      (n + 1 : ℝ) * ‖(walk A B D)^[n] (grad A f) x‖ ^ 2 ≤ 8 * M ^ 2 := by
  induction n generalizing f x with
  | zero =>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.cast_zero]
    have h (z : ℂ) := pow_le_pow_left₀ (norm_nonneg _) (hf z) 2
    linarith only [energy A B D f x, h x, h (x + A.shift), h (x + B.shift), h (x + D.shift)]
  | succ n ih =>
    let F := (walk A B D)^[n + 1] f
    let G := (walk A B D)^[n] (grad A f)
    have comm : walk A B D G = grad A F := by
      rw [show walk A B D G = (walk A B D)^[n + 1] (grad A f) by
        rw [Function.iterate_succ_apply']]
      exact ((show Function.Commute (walk A B D) (grad A) from commute A B D).iterate_left
        (n + 1)) f
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ n (grad A f),
      Nat.cast_succ]
    change 8 * ‖walk A B D F x‖ ^ 2 + _ * ‖walk A B D G x‖ ^ 2 ≤ _
    have hG := energy A B D G x
    have hF := energy A B D F x
    rw [← comm] at hF
    have h (z : ℂ) : 8 * ‖F z‖ ^ 2 + (n + 1 : ℝ) * ‖G z‖ ^ 2 ≤ 8 * M ^ 2 := ih hf z
    have hg := (le_add_of_nonneg_right (by positivity)).trans hG
    linarith only [hF, mul_le_mul_of_nonneg_left hg (show (0 : ℝ) ≤ n + 1 by positivity),
      h x, h (x + A.shift), h (x + B.shift), h (x + D.shift)]

/-- A centred primitive on the two halves of the arithmetic line. -/
public theorem primitive (ha : A.shift ≠ 0) {c : ℂ → ℂ} {M : ℝ} (hc : Summable c)
    (hm : (∑' z, ‖c z‖) ≤ M) :
    ∃ f : ℂ → ℂ, grad A f = c ∧ ∀ z, ‖f z‖ ≤ M / 2 := by
  let e (x : ℂ) (k : ℤ) := x + k * A.shift
  have inj (x : ℂ) : Function.Injective (e x) := by
    intro k l h
    exact_mod_cast mul_right_cancel₀ ha (add_left_cancel h)
  let s (k : ℤ) : ℂ := if 0 ≤ k then 1 else -1
  let g (x : ℂ) (k : ℤ) := s k * A.phase ^ k * c (e x k)
  have hg (x : ℂ) (k : ℤ) : ‖g x k‖ = ‖c (e x k)‖ := by
    simp only [g, norm_mul, norm_zpow, A.unit, one_zpow]
    unfold s
    split <;> simp
  have hs (x : ℂ) : Summable fun k ↦ ‖g x k‖ :=
    (hc.norm.comp_injective (inj x)).congr fun k ↦ (hg x k).symm
  refine ⟨fun x ↦ (∑' k, g x k) / 2, ?_, ?_⟩
  · funext x
    have hu : A.phase ≠ 0 := norm_ne_zero_iff.mp (A.unit ▸ one_ne_zero)
    have diff (k : ℤ) :
        g x k - A.phase * g (x + A.shift) (k - 1) = if k = 0 then 2 * c x else 0 := by
      rw [show g (x + A.shift) (k - 1) =
        s (k - 1) * (A.phase ^ k / A.phase) * c (e x k) by
          unfold g
          rw [zpow_sub₀ hu, zpow_one,
            show e (x + A.shift) (k - 1) = e x k by simp [e]; ring]]
      by_cases hk : k = 0
      · subst k
        norm_num [g, s, e]
        field_simp
        ring
      have ht : s (k - 1) = s k := by simp only [s, show 0 ≤ k - 1 ↔ 0 ≤ k by omega]
      unfold g
      rw [ite_eq_right hk, ht]
      field_simp
      ring
    have h' : Summable fun k : ℤ ↦ A.phase * g (x + A.shift) (k - 1) :=
      ((hs (x + A.shift)).of_norm.comp_injective (Equiv.subRight (1 : ℤ)).injective).mul_left _
    simp only [grad, ← mul_div_assoc, ← sub_div]
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq (g (x + A.shift)), ← tsum_mul_left]
    simp only [Equiv.subRight_apply]
    rw [← (hs x).of_norm.tsum_sub h']
    simp [diff]
  · intro x
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    gcongr
    refine (norm_tsum_le_tsum_norm (hs x)).trans (le_trans ?_ hm)
    exact Summable.tsum_le_tsum_of_inj (e x) (inj x) (fun _ _ ↦ norm_nonneg _)
      (fun k ↦ (hg x k).le) (hs x) hc.norm

/-- Smoothing a summable function requires only one nonzero displacement. -/
public theorem decay (ha : A.shift ≠ 0) {c : ℂ → ℂ} {M : ℝ} (hc : Summable c)
    (hm : (∑' z, ‖c z‖) ≤ M) (n : ℕ) (x : ℂ) :
    (n + 1 : ℝ) * ‖(walk A B D)^[n] c x‖ ^ 2 ≤ 2 * M ^ 2 := by
  obtain ⟨f, rfl, hf⟩ := primitive A ha hc hm
  linarith only [smoothing A B D hf n x, sq_nonneg ‖(walk A B D)^[n + 1] f x‖]

end

end TDCSG.Walls.MaskVariance
