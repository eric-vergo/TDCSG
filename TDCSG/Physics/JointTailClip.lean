/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.JointTailClipBasic
public import TDCSG.Physics.JointTailPurify
import Mathlib.Tactic

/-!
# A two-cut bound from comparisons with reduced squared norm
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexOrder Kronecker

namespace TDCSG.Physics.SurplusMemory.JointTail

open MemoryTail

variable {A B C I S : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype S]
  [DecidableEq A] [DecidableEq B] [DecidableEq I] [Nonempty I]

private lemma traceNorm_congr {D T : Matrix A A ℂ} (hd : D.IsHermitian) (ht : T.IsHermitian)
    (he : D = T) : traceNorm hd = traceNorm ht := by
  subst T
  rfl

private lemma reduced [DecidableEq S] {V : Matrix (A × S) I ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) (hs : σ.trace = 1) :
    ∃ (R : Matrix A A ℂ) (U : Matrix (A × I) S ℂ), R.PosSemidef ∧
      (R * R).trace.re = (Fintype.card I : ℝ)⁻¹ ∧ (1 - Uᴴ * U).PosSemidef ∧
      pairing (comparison R U) (comparison R U) ≤ 1 - err V hσ / 2 ∧
      pairing (amplitude V) (comparison R U) = 1 - err V hσ / 2 := by
  obtain ⟨R, hr, hsq⟩ := root_exists
    (hσ.smul (show (0 : ℂ) ≤ (Fintype.card I : ℂ)⁻¹ by positivity))
  let T := R ⊗ₖ (1 : Matrix I I ℂ)
  have hT : T.PosSemidef := hr.kronecker PosSemidef.one
  have ht : T * T = decoupled (I := I) σ := by
    unfold T
    rw [← mul_kronecker_mul, Matrix.one_mul, hsq, decoupled, smul_kronecker, kronecker_smul]
  have h := Clip.comparison (X := amplitude V) (decoupled_posSemidef hσ)
    hT.isHermitian ht (by rw [trace_decoupled, hs]) (by rw [amplitude_gram, erasedRef_trace hV])
  have he := traceNorm_congr
    ((posSemidef_self_mul_conjTranspose (amplitude V)).isHermitian.sub
      (decoupled_posSemidef hσ).isHermitian)
    ((erasedRef_posSemidef V).isHermitian.sub (decoupled_posSemidef hσ).isHermitian)
    (by rw [amplitude_gram])
  dsimp only at h
  rw [he] at h
  obtain ⟨U, hu, hm, hn⟩ := h
  refine ⟨R, U, hr, ?_, hu, hn, hm⟩
  rw [hsq, trace_smul, hs, smul_eq_mul, mul_one, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.ofReal_re]

private lemma quadratic {u q : ℝ} (hq : 0 ≤ q) (h : u ≤ Real.sqrt (u + 2 * q)) :
    2 * u - 1 ≤ Real.sqrt (1 + 8 * q) := by
  by_cases hu : 0 ≤ u
  · have hh := (Real.le_sqrt hu (by positivity : 0 ≤ u + 2 * q)).mp h
    exact Real.le_sqrt_of_sq_le (by linarith)
  · linarith [Real.sqrt_nonneg (1 + 8 * q)]

/-- Combined unhalved trace error for two prescribed targets, independent of
both erased dimensions. The comparisons spend at most their overlap in squared norm. -/
theorem clip_bound {V : Matrix (A × B × C) I ℂ} (hV : Vᴴ * V = 1)
    {σ : Matrix A A ℂ} {τ : Matrix B B ℂ} (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (hs : σ.trace = 1) (ht : τ.trace = 1) :
    3 - Real.sqrt (1 + 8 * (Fintype.card C : ℝ) / Fintype.card I) ≤
      err V hσ + err (other V) hτ := by
  classical
  obtain ⟨R, U, hr, hm, hu, hn, he⟩ := reduced hV hσ hs
  obtain ⟨T, W, ht', hk, hw, hn', he'⟩ := reduced (other_isometry hV) hτ ht
  let X := amplitude V
  let Y := comparison R U
  let Z := exchange (comparison T W)
  let u := 2 - (err V hσ + err (other V) hτ) / 2
  let q := (Fintype.card C : ℝ) / Fintype.card I
  have hX : pairing X X = 1 := by
    rw [pairing, show X = _ from rfl, amplitude_gram, erasedRef_trace hV, Complex.one_re]
  have hZ : pairing Z Z ≤ 1 - err (other V) hτ / 2 := by
    rw [show Z = _ from rfl, pairing_exchange]
    exact hn'
  have hYZ : 2 * pairing Y Z ≤ 2 * q := by
    have h := cross hu hw hr ht'
    rw [hm, hk] at h
    apply h.trans
    exact le_of_eq (by unfold q; ring)
  have hsum : pairing (Y + Z) (Y + Z) ≤ u + 2 * q := by
    rw [pairing_square_sum]
    unfold u
    linarith only [hn, hZ, hYZ]
  have hB : pairing X Z = 1 - err (other V) hτ / 2 := by
    rw [← pairing_exchange X Z, show exchange Z = comparison T W from rfl]
    exact he'
  have hXY : pairing X (Y + Z) = u := by
    rw [pairing_add, hB]
    unfold u
    linarith only [he]
  have hb := (pairing_le_sqrt (Y := Y + Z) hX).trans (Real.sqrt_le_sqrt hsum)
  rw [hXY] at hb
  have h := quadratic (q := q) (by unfold q; positivity) hb
  rw [mul_div_assoc]
  unfold u at h
  linarith only [h]

end TDCSG.Physics.SurplusMemory.JointTail
