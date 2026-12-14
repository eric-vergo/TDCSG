/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.DyadicReturn
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Tactic.Module

/-!
# The dyadic substitution for centered marked records

The substitution is an identity of formal power series with rational
coefficients. Each series coefficient is a finite weighted record count.
-/

@[expose] public section

open Matrix PowerSeries
open scoped Matrix PowerSeries

namespace TDCSG.Physics.DyadicReturn

open RadialScan (edge)

/-- The ordinary generating function with one coefficient per marked half-step length. -/
def recordSeries {n : ℕ} (w : Fin (n + 1) → ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk (recordMoment w)

/-- The doubling map `2X/(1-X²)`, using the formal inverse of the denominator. -/
noncomputable def doublingSubst : ℚ⟦X⟧ :=
  PowerSeries.invOfUnit (1 - X ^ 2) 1 * (2 * X)

theorem doublingSubst_mul_denominator :
    (1 - X ^ 2) * doublingSubst = (2 * X : ℚ⟦X⟧) := by
  rw [doublingSubst, ← mul_assoc, PowerSeries.mul_invOfUnit _ _ (by simp), one_mul]

theorem constantCoeff_doublingSubst : constantCoeff doublingSubst = 0 := by
  simp [doublingSubst]

private def matrixSeries {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) :
    Matrix ι ι ℚ⟦X⟧ :=
  Matrix.of fun i j ↦ PowerSeries.mk fun p ↦ (A ^ p) i j

private theorem matrixSeries_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) :
    (1 - (X : ℚ⟦X⟧) • A.map PowerSeries.C) * matrixSeries A = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext i j p
  cases p with
  | zero =>
    simp [matrixSeries, PowerSeries.coeff_zero_eq_constantCoeff, Matrix.one_apply]
  | succ p =>
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
      PowerSeries.coeff_succ_X_mul, Matrix.mul_apply, Matrix.map_apply, map_sum,
      PowerSeries.coeff_C_mul, matrixSeries, Matrix.of_apply, PowerSeries.coeff_mk]
    rw [← Matrix.mul_apply, ← pow_succ', sub_self]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, PowerSeries.coeff_one]

private theorem matrixSeries_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) :
    matrixSeries A * (1 - (X : ℚ⟦X⟧) • A.map PowerSeries.C) = 1 := by
  have ht : (matrixSeries Aᵀ)ᵀ = matrixSeries A := by
    ext i j p
    simp only [matrixSeries, Matrix.transpose_apply, Matrix.of_apply, PowerSeries.coeff_mk]
    exact congr_fun (congr_fun ((Matrix.transpose_pow A p).symm) j) i
  have h := congrArg Matrix.transpose (matrixSeries_left Aᵀ)
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_map, Matrix.transpose_transpose, Matrix.transpose_one, ht] using h

private theorem matrixSeries_weighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (w : ι → ℚ) :
    (∑ i, PowerSeries.C (w i) * matrixSeries A i i) =
      PowerSeries.mk (fun p ↦ ∑ i, w i * (A ^ p) i i) := by
  ext p
  simp [matrixSeries, map_sum, PowerSeries.coeff_C_mul]

private theorem blockResolvent {R : Type*} [CommRing R] {n : ℕ}
    (z : R) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hS : (1 - z • (edge R n + edge R n)) * S = 1 + z ^ 2 • S) :
    (1 - z • doubleBlock R n) *
      Matrix.fromBlocks S (z • (S * reversal R n)) (z • (reversal R n * S))
        (1 + z ^ 2 • (reversal R n * S * reversal R n)) = 1 := by
  let J := reversal R n
  let U := (1 - z • (edge R n + edge R n))
  have hJ : J * J = 1 := by simpa only [pow_two] using reversal_sq (R := R) (n := n)
  change U * S = _ at hS
  have hblock : (1 - z • doubleBlock R n) = Matrix.fromBlocks U (-z • J) (-z • J) 1 := by
    rw [doubleBlock, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp [U, J, sub_eq_add_neg]
  rw [hblock, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · rw [hS, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
    module
  · rw [Matrix.mul_smul, ← Matrix.mul_assoc U S J, hS, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc J, ← Matrix.mul_assoc J J S, hJ, Matrix.one_mul]
    module
  · rw [Matrix.smul_mul, Matrix.one_mul]
    module
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, ← Matrix.mul_assoc, smul_smul]
    module

variable {n : ℕ}

private theorem edge_map_C :
    (edge ℚ n).map PowerSeries.C = edge ℚ⟦X⟧ n := by
  ext1 i j
  simp only [Matrix.map_apply, edge, apply_ite PowerSeries.C, map_zero, map_one, map_ofNat]

private theorem doubleBlock_map_C :
    (doubleBlock ℚ n).map PowerSeries.C = doubleBlock ℚ⟦X⟧ n := by
  have hJ : (reversal ℚ n).map PowerSeries.C = reversal ℚ⟦X⟧ n := by
    ext1 i j
    simp only [Matrix.map_apply, reversal, apply_ite PowerSeries.C, map_one, map_zero]
  ext1 (i | i) (j | j) <;>
    simp [doubleBlock, ← edge_map_C, ← hJ]

/-- Doubling the number of bins substitutes `2X/(1-X²)` into the centered series
when the two children of each bin receive the same weight. -/
theorem recordSeries_double (w : Fin (n + 1) → ℚ) (hw : ∑ i, w i = 0) :
    recordSeries (doubleWeight w) = (recordSeries w).subst doublingSubst := by
  let z : ℚ⟦X⟧ := X
  let v := PowerSeries.invOfUnit (1 - z ^ 2) 1
  have hv : (1 - z ^ 2) * v = 1 := PowerSeries.mul_invOfUnit _ _ (by simp [z])
  let g : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := PowerSeries.substAlgHom
    (HasSubst.of_constantCoeff_zero' constantCoeff_doublingSubst)
  let H := (matrixSeries (edge ℚ n)).map g
  let S := v • H
  let A := edge ℚ⟦X⟧ n
  let J := reversal ℚ⟦X⟧ n
  have hmap : (A.map g) = A := by
    ext1 i j
    simp only [A, edge, Matrix.map_apply, apply_ite g, map_zero, map_one, map_ofNat]
  have hsub : g z = doublingSubst := PowerSeries.substAlgHom_X _
  have hH : (1 - doublingSubst • A) * H = 1 := by
    have h := congrArg g.toRingHom.mapMatrix (matrixSeries_left (edge ℚ n))
    have hs : (z • A).map g = doublingSubst • A := by
      rw [Matrix.map_smul' _ _ _ (map_mul g), hsub, hmap]
    simp only [map_mul, map_sub, map_one, RingHom.mapMatrix_apply, edge_map_C] at h
    change (1 - (z • A).map g) * H = 1 at h
    rwa [hs] at h
  have hU : (1 - z • (A + A)) * S = 1 + z ^ 2 • S := by
    have h₀ : S - z ^ 2 • S = H := by
      calc
        _ = (1 - z ^ 2) • S := by simp [sub_smul]
        _ = ((1 - z ^ 2) * v) • H := smul_smul (1 - z ^ 2) v H
        _ = H := by rw [hv, one_smul]
    have hz : 2 * z * v = doublingSubst := mul_comm _ _
    have hm : A * S = v • (A * H) := Matrix.mul_smul _ _ _
    have h₁ : S - z ^ 2 • S - (2 * z) • (A * S) = 1 := by
      rw [h₀, hm, smul_smul, hz]
      simpa only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] using hH
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_mul, smul_add]
    rw [two_mul, add_smul] at h₁
    calc
      _ = (S - z ^ 2 • S - (z • (A * S) + z • (A * S))) + z ^ 2 • S := by abel
      _ = _ := by rw [h₁]
  let C := doubleBlock ℚ n
  let D := Matrix.fromBlocks S (z • (S * J)) (z • (J * S)) (1 + z ^ 2 • (J * S * J))
  have hD : matrixSeries C = D := by
    have h₁ : (1 - z • (doubleBlock ℚ⟦X⟧ n)) * D = 1 := blockResolvent z S hU
    have h₂ : matrixSeries C * (1 - z • (doubleBlock ℚ⟦X⟧ n)) = 1 := by
      simpa only [C, z, doubleBlock_map_C] using matrixSeries_right C
    calc
      matrixSeries C = matrixSeries C * ((1 - z • (doubleBlock ℚ⟦X⟧ n)) * D) := by
        rw [h₁, Matrix.mul_one]
      _ = D := by rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have htwo : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by decide)
  have hFine : recordSeries (doubleWeight w) =
      ∑ i, PowerSeries.C (Sum.elim w w i) * matrixSeries C i i := by
    rw [matrixSeries_weighted]
    exact congrArg PowerSeries.mk (funext (recordMoment_doubleBlock htwo w))
  have hsubC (q : ℚ) : g (PowerSeries.C q) = PowerSeries.C q :=
    g.commutes q
  have hCoarse : (recordSeries w).subst doublingSubst =
      ∑ i, PowerSeries.C (w i) * H i i := by
    have h : recordSeries w = ∑ i, PowerSeries.C (w i) * matrixSeries (edge ℚ n) i i := by
      rw [matrixSeries_weighted]
      exact congrArg PowerSeries.mk (funext (recordMoment_eq_sum w))
    rw [← PowerSeries.coe_substAlgHom (HasSubst.of_constantCoeff_zero'
      constantCoeff_doublingSubst)]
    change g (recordSeries w) = _
    rw [h, map_sum]
    simp only [map_mul, hsubC, H, Matrix.map_apply]
  have hrefH : (∑ i, PowerSeries.C (w i) * H i.rev i.rev) =
      -(∑ i, PowerSeries.C (w i) * H i i) := by
    have h :
        (∑ i, PowerSeries.C (w i) * matrixSeries (edge ℚ n) i.rev i.rev) =
          -(∑ i, PowerSeries.C (w i) * matrixSeries (edge ℚ n) i i) := by
      ext p
      simpa only [map_sum, map_neg, PowerSeries.coeff_C_mul, matrixSeries, Matrix.of_apply,
        PowerSeries.coeff_mk, recordMoment_eq_sum] using centered_rev w hw p
    simpa only [H, Matrix.map_apply, map_sum, map_mul, map_neg, hsubC] using congrArg g h
  rw [hFine, hCoarse, hD, Fintype.sum_sum_type]
  simp only [D, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr,
    Matrix.add_apply, Matrix.one_apply, ite_true, Matrix.smul_apply, smul_eq_mul, J, mul_reversal,
    reversal_mul, mul_add, mul_one, Finset.sum_add_distrib, ← map_sum, hw, map_zero, zero_add]
  simp_rw [S, Matrix.smul_apply, smul_eq_mul, mul_left_comm (PowerSeries.C (w _)),
    ← Finset.mul_sum]
  have hv' : v - z ^ 2 * v = 1 := by simpa only [sub_mul, one_mul] using hv
  rw [hrefH]
  linear_combination hv' * (∑ i, PowerSeries.C (w i) * H i i)

/-- A fixed fractional cut has exactly the same centered substitution law. -/
theorem cutSeries_double {B : ℕ} (hB : B ≤ n + 1) :
    recordSeries (cutWeight (2 * n + 1) (2 * B)) =
      (recordSeries (cutWeight n B)).subst doublingSubst := by
  rw [← doubleWeight_cutWeight]
  exact recordSeries_double _ (sum_cutWeight hB)

theorem coeff_one_doublingSubst : PowerSeries.coeff 1 doublingSubst = 2 := by
  have h := congrArg (PowerSeries.coeff 1) doublingSubst_mul_denominator
  rw [PowerSeries.coeff_one_mul, constantCoeff_doublingSubst] at h
  simpa [PowerSeries.coeff_ofNat_mul] using h

/-- The compositional inverse of the doubling map recovers the coarse series. -/
noncomputable def halvingSubst : ℚ⟦X⟧ :=
  doublingSubst.substInvOfIsUnit (by
    rw [coeff_one_doublingSubst]
    exact isUnit_iff_ne_zero.mpr (by decide))

/-- The coarse centered count series is recovered exactly from the doubled measurements. -/
theorem recordSeries_recover (w : Fin (n + 1) → ℚ) (hw : ∑ i, w i = 0) :
    (recordSeries (doubleWeight w)).subst halvingSubst = recordSeries w := by
  have h₁ : IsUnit (PowerSeries.coeff 1 doublingSubst) := by
    rw [coeff_one_doublingSubst]
    exact isUnit_iff_ne_zero.mpr (by decide)
  have hh : halvingSubst.constantCoeff = 0 :=
    PowerSeries.constantCoeff_substInvOfIsUnit _ h₁
  rw [recordSeries_double w hw,
    PowerSeries.subst_comp_subst_apply
      (HasSubst.of_constantCoeff_zero' constantCoeff_doublingSubst)
      (HasSubst.of_constantCoeff_zero' hh)]
  change (recordSeries w).subst (doublingSubst.subst halvingSubst) = _
  rw [show doublingSubst.subst halvingSubst = X from
    PowerSeries.subst_substInvOfIsUnit_right _ constantCoeff_doublingSubst h₁, X_subst]

end TDCSG.Physics.DyadicReturn
