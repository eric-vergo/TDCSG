/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.QutritPerfectPlane
public import TDCSG.Physics.QutritPerfectTarget
import Mathlib.Tactic

/-!
# Optimal trace error on a perfect qutrit cut

The frame is chosen from the encoder before the other target is specified.
Bounds and equality apply to the unhalved trace norm on the physical
erased register together with the entire logical reference.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace TDCSG.Physics.SurplusMemory.JointTail.Perfect

open MemoryTail

open QutritBlocks

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq I] [Nonempty I]
  {V : Matrix (A × B × C) I ℂ} {W : Matrix (A × C) I ℂ}
  {σ : Matrix A A ℂ} {τ : Matrix B B ℂ} {s t : ℝ}

/-- The optimal error for a given normalized pair of Schmidt coefficients. -/
def value (s t : ℝ) : ℝ := (1 + Real.sqrt (5 + 8 * s * t)) / 3

theorem least_value (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (1 + Real.sqrt 5) / 3 ≤ value s t ∧
      (value s t = (1 + Real.sqrt 5) / 3 ↔ s * t = 0) := by
  have hb := Real.sqrt_le_sqrt (show 5 ≤ 5 + 8 * s * t by nlinarith)
  unfold value
  refine ⟨by linarith, ?_, ?_⟩
  · intro h
    have he : Real.sqrt (5 + 8 * s * t) = Real.sqrt 5 := by linarith
    have hx := Real.sq_sqrt (show 0 ≤ 5 + 8 * s * t by positivity)
    rw [he, Real.sq_sqrt (by norm_num)] at hx
    linarith
  · intro h
    rw [mul_assoc, h, mul_zero, add_zero]

namespace Frame

variable [DecidableEq C]

/-- Pull the unique optimal density back to the original output basis. -/
def optimizer (f : Frame W s t) : Matrix A A ℂ := f.Uᴴ * target s t * f.U

omit [Nonempty I] in
theorem optimizer_state (f : Frame W s t) (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : s ^ 2 + t ^ 2 = 1) :
    f.optimizer.PosSemidef ∧ f.optimizer.trace = 1 := by
  obtain ⟨hp, he⟩ := target_state hs ht hn
  refine ⟨hp.conjTranspose_mul_mul_same _, ?_⟩
  rw [optimizer, trace_mul_cycle, f.right, Matrix.one_mul, he]

omit [Nonempty I] in
private lemma optimizer_iff (f : Frame W s t) :
    f.U * σ * f.Uᴴ = target s t ↔ σ = f.optimizer := by
  unfold optimizer
  constructor
  · intro h
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, f.left, Matrix.one_mul,
      Matrix.mul_assoc, f.left, Matrix.mul_one]
  · intro h
    rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, f.right, Matrix.one_mul,
      Matrix.mul_assoc, f.right, Matrix.mul_one]

/-- The two-block witness gives the exact optimum and a unique density for a
three-plane, for arbitrary logical and qubit index types. -/
theorem optimum (f : Frame W s t) (hW : Wᴴ * W = 1) (hI : Fintype.card I = 3)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hn : s ^ 2 + t ^ 2 = 1)
    (hσ : σ.PosSemidef) (htr : σ.trace = 1) :
    value s t ≤ err W hσ ∧ (err W hσ = value s t ↔ σ = f.optimizer) := by
  let L := scale (s + t)
  let H := witness (s + t) L
  let X := f.testBasis * (erasedRef W - decoupled σ) * f.testBasisᴴ
  let ρ := f.U * σ * f.Uᴴ
  have hp : ρ.PosSemidef := hσ.mul_mul_conjTranspose_same _
  have hρ : ρ.trace = 1 := by rw [show ρ = _ from rfl, trace_mul_cycle, f.left,
    Matrix.one_mul, htr]
  have hL : 0 < L := by unfold L scale; positivity
  have hsq : L ^ 2 = 1 + 4 * (s + t) ^ 2 := Real.sq_sqrt (by positivity)
  have hv : value s t = (1 + L) / 3 := by
    rw [value, show 5 + 8 * s * t = 1 + 4 * (s + t) ^ 2 by linarith]
    rfl
  have hd : H * diff s t ρ = (3 : ℂ) • (H * X) := by
    rw [← Matrix.mul_smul, ← f.difference hI]
  have hm : (H * X).trace.re = L * value s t := by
    have hx : (H * diff s t ρ).trace = L + 1 + 4 * ((s + t : ℝ) : ℂ) * (s + t : ℂ) :=
      trace_witness s t (s + t) L ρ hρ hn
    rw [hd, trace_smul, smul_eq_mul] at hx
    have hr := congrArg Complex.re hx
    norm_num [Complex.mul_re] at hr
    rw [hv]
    linarith only [hr, hsq]
  have hb : (H * X).trace.re ≤ L * err W hσ ∧
      ((H * X).trace.re = L * err W hσ ↔ (H * X).PosSemidef) :=
    trace_test (erasedRef_posSemidef W).isHermitian (decoupled_posSemidef hσ).isHermitian
      (by rw [erasedRef_trace hW, trace_decoupled, htr]) f.isometry
      (witness_hermitian _ _) (witness_square _) hL
  rw [hm] at hb
  refine ⟨le_of_mul_le_mul_left hb.1 hL, ?_⟩
  calc
    err W hσ = value s t ↔ L * value s t = L * err W hσ := by
      rw [mul_right_inj' hL.ne', eq_comm]
    _ ↔ (H * X).PosSemidef := hb.2
    _ ↔ (H * diff s t ρ).PosSemidef := by
      rw [hd]
      refine ⟨fun h ↦ h.smul (by positivity), fun h ↦ ?_⟩
      have hx := h.smul (show 0 ≤ (3 : ℂ)⁻¹ by positivity)
      rwa [inv_smul_smul₀ (by norm_num : (3 : ℂ) ≠ 0)] at hx
    _ ↔ ρ = target s t := product_iff hs ht hn hp hρ
    _ ↔ σ = f.optimizer := f.optimizer_iff

end Frame

omit [DecidableEq B] in
theorem err_of_erasedRef (h : erasedRef V = erasedRef W) (hσ : σ.PosSemidef) :
    err V hσ = err W hσ := by
  unfold err
  exact trace_congr _ _ (congrArg (· - decoupled σ) h)
where
  trace_congr {X Y : Matrix (A × I) (A × I) ℂ} (hx : X.IsHermitian) (hy : Y.IsHermitian)
      (he : X = Y) : traceNorm hx = traceNorm hy := by subst Y; rfl

/-- One choice of basis and one optimal density work before quantifying over all
first-cut targets. Equality at the global lower bound additionally forces `s*t = 0`. -/
theorem envelope [DecidableEq C] (hV : Vᴴ * V = 1) (hA : Fintype.card A = 2)
    (hB : Fintype.card B = 2) (hC : Fintype.card C = 2) (hI : Fintype.card I = 3)
    (hτ : τ.PosSemidef) (ht : τ.trace = 1) (he : err (other V) hτ = 0) :
    ∃ (W : Matrix (A × C) I ℂ) (s t : ℝ) (f : Frame W s t),
      Wᴴ * W = 1 ∧ erasedRef V = erasedRef W ∧ 0 ≤ s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 = 1 ∧
      f.optimizer.PosSemidef ∧ f.optimizer.trace = 1 ∧
      ∀ {σ : Matrix A A ℂ} (hσ : σ.PosSemidef), σ.trace = 1 →
        value s t ≤ err V hσ ∧ (err V hσ = value s t ↔ σ = f.optimizer) ∧
        (err V hσ = (1 + Real.sqrt 5) / 3 ↔ s * t = 0 ∧ σ = f.optimizer) := by
  obtain ⟨W, hw, hd⟩ := factor hV hB (by simp [hA, hC]) hI hτ ht he
  obtain ⟨s, t, hs, ht', hn, ⟨f⟩⟩ := exists_frame hw hA hC hI
  obtain ⟨hp, htr⟩ := f.optimizer_state hs ht' hn
  refine ⟨W, s, t, f, hw, hd, hs, ht', hn, hp, htr, ?_⟩
  intro σ hσ hσt
  rw [err_of_erasedRef hd hσ]
  obtain ⟨hb, heq⟩ := f.optimum hw hI hs ht' hn hσ hσt
  obtain ⟨hl, hprod⟩ := least_value hs ht'
  refine ⟨hb, heq, ?_⟩
  rw [← heq, ← hprod]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h, h'⟩ ↦ h'.trans h⟩

end TDCSG.Physics.SurplusMemory.JointTail.Perfect
