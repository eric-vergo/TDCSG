/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MemoryTailErasure
public import TDCSG.Physics.CrossCellRecovery
import Mathlib.Tactic

/-!
# Route and reference on the nine-row cell
-/

@[expose] public noncomputable section

open Finset Matrix
open scoped Matrix ComplexConjugate ComplexOrder Kronecker

namespace TDCSG.Physics.ReflectionCost

open SurplusMemory SurplusMemory.MemoryTail

/-- Reversal in the packed coordinates of the first route. -/
def J := RouteOverlap.write (Fin.rev : Fin 9 → Fin 9)

theorem J_hermitian : J.IsHermitian := by
  change Jᴴ = J
  ext x y
  have h : x.rev = y ↔ y.rev = x :=
    (by decide : ∀ x y : Fin 9, x.rev = y ↔ y.rev = x) x y
  simp [J, RouteOverlap.write_apply, h]

theorem J_gram : Jᴴ * J = 1 :=
  RouteOverlap.write_gram _ (show Function.Involutive (Fin.rev : Fin 9 → Fin 9)
    from Fin.rev_rev).injective

private theorem rank_shift (s : ℂ) (hs : s * s = 1) :
    (1 + s • J).rank ≤ 5 := by
  let kept : Bool → Fin 9 → Fin 9 := fun b i ↦ if b then i.rev else i
  have h : RouteOverlap.overlap kept = J := by
    ext i j
    simp [RouteOverlap.overlap_apply, kept, J, RouteOverlap.write_apply, eq_comm]
  rw [← h]
  exact (RouteOverlap.rank_shift_le_of_involution kept
    (show Function.Involutive (Fin.rev : Fin 9 → Fin 9) from Fin.rev_rev).injective
    Fin.rev Fin.rev_rev (fun x ↦ by simp [kept]) CrossCell.orbit CrossCell.representative
    CrossCell.orbit_representative s hs).trans_eq (Fintype.card_fin 5)

/-- Amplitudes of the two hidden routes. -/
def amplitude (p : ℝ) (r : Bool) : ℂ :=
  if r then Real.sqrt (1 - p) else Real.sqrt p

/-- The pure route state of a symmetric input. -/
def pureRoute (p : ℝ) := vecMulVec (amplitude p) (star (amplitude p))

theorem pureRoute_posSemidef (p : ℝ) : (pureRoute p).PosSemidef :=
  posSemidef_vecMulVec_self_star _

/-- Receiver map on each branch. -/
def path (r : Bool) : Matrix (Fin 9) (Fin 9) ℂ := if r then J else 1

/-- Fixed dilation, with the hidden route first and the survivor second. -/
def route (p : ℝ) : Matrix (Bool × Fin 9) (Fin 9) ℂ :=
  of fun r x ↦ amplitude p r.1 * path r.1 r.2 x

variable {p : ℝ} {K : ℕ}

theorem trace_pureRoute (hp : 0 ≤ p) (hp' : p ≤ 1) : (pureRoute p).trace = 1 := by
  simp [trace, pureRoute, vecMulVec_apply, amplitude, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hp, Real.mul_self_sqrt (sub_nonneg.mpr hp')]

theorem route_gram (hp : 0 ≤ p) (hp' : p ≤ 1) : (route p)ᴴ * route p = 1 := by
  have h (r : Bool) : (path r)ᴴ * path r = 1 := by
    cases r <;> simp [path, J_gram]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ r, (amplitude p r * star (amplitude p r)) * ((path r)ᴴ * path r) i j := by
      refine sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.mul_apply, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [route, of_apply, conjTranspose_apply, star_mul]
      ring
    _ = (1 : Matrix (Fin 9) _ ℂ) i j := by
      simp only [h, ← sum_mul]
      change (pureRoute p).trace * _ = _
      rw [trace_pureRoute hp hp', one_mul]

variable (V : Matrix (Fin 9) (Fin K) ℂ)

/-- The transpose acts on the logical reference. -/
def compression := (Vᴴ * J * V)ᵀ

theorem compression_hermitian : (compression V).IsHermitian :=
  (isHermitian_conjTranspose_mul_mul V J_hermitian).transpose

theorem compression_rank (hV : Vᴴ * V = 1) (s : ℂ) (hs : s * s = 1) :
    (1 + s • compression V).rank ≤ 5 := by
  have h : (Vᴴ * (1 + s • J) * V)ᵀ = 1 + s • compression V := by
    simp [Matrix.mul_add, Matrix.add_mul, hV, compression]
  rw [← h, rank_transpose]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_shift s hs))

/-- Partial trace over the survivor, including off-diagonal logical entries. -/
theorem erased_entries (hV : Vᴴ * V = 1) (p : ℝ) (r t : Bool) (i j : Fin K) :
    erasedRef (route p * V) (r, i) (t, j) =
      (K : ℂ)⁻¹ * pureRoute p r t *
        (if r = t then (1 : Matrix (Fin K) _ ℂ) else compression V) i j := by
  have hm (r : Bool) (x : Fin 9) (i : Fin K) :
      (route p * V) (r, x) i = amplitude p r * (path r * V) x i := by
    simp only [route, Matrix.mul_apply, of_apply, mul_sum, mul_assoc]
  have hg : (path t * V)ᴴ * (path r * V) =
      if r = t then 1 else Vᴴ * J * V := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (path t)ᴴ]
    cases r <;> cases t <;> simp [path, J_gram, hV] <;>
      simp [J_hermitian.eq, Matrix.mul_assoc]
  calc
    _ = (K : ℂ)⁻¹ * pureRoute p r t * ((path t * V)ᴴ * (path r * V)) j i := by
      rw [erasedRef, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.mul_apply (M := (path t * V)ᴴ)]
      simp only [reshape, Fintype.card_fin, of_apply, conjTranspose_apply, hm,
        pureRoute, vecMulVec_apply, Pi.star_apply, star_mul, mul_sum]
      exact sum_congr rfl fun x _ ↦ by ring
    _ = _ := by
      rw [hg]
      split_ifs <;> simp [compression, Matrix.one_apply, eq_comm]

/-- Swap the route labels. -/
def flipRoute : Matrix Bool Bool ℂ := of fun r t ↦ if r = t then 0 else 1

/-- The error separates into an arbitrary route shift and a swap weighted by
the transposed compression minus the identity. -/
theorem difference (hV : Vᴴ * V = 1) (hp : 0 ≤ p) (σ : Matrix Bool Bool ℂ) :
    erasedRef (route p * V) - decoupled σ =
      (((K : ℂ)⁻¹ • (pureRoute p - σ)) ⊗ₖ (1 : Matrix (Fin K) _ ℂ)) +
      ((↑(Real.sqrt (p * (1 - p)) / K) : ℂ) • (flipRoute ⊗ₖ (compression V - 1))) := by
  ext ⟨r, i⟩ ⟨t, j⟩
  simp only [decoupled, Matrix.sub_apply, erased_entries V hV, Matrix.add_apply, kronecker_apply,
    Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, flipRoute, of_apply, Real.sqrt_mul hp,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_inv, div_eq_mul_inv]
  by_cases h : r = t
  · simp only [h, ↓reduceIte]
    ring
  · have ht : pureRoute p r t = (Real.sqrt p : ℂ) * Real.sqrt (1 - p) := by
      cases r <;> cases t <;> simp_all [pureRoute, vecMulVec_apply, amplitude, mul_comm]
    simp only [h, ht, ↓reduceIte]
    ring

/-- Unhalved trace norm for the maximally entangled logical input. -/
def cost [NeZero K] (p : ℝ) (V : Matrix (Fin 9) (Fin K) ℂ)
    {σ : Matrix Bool Bool ℂ} (hσ : σ.PosSemidef) : ℝ :=
  traceNorm ((erasedRef_posSemidef (route p * V)).isHermitian.sub
    (decoupled_posSemidef hσ).isHermitian)

end TDCSG.Physics.ReflectionCost
