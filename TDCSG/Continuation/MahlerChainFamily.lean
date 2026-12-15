/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.MahlerChain
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Rational combinations of finitely many Mahler readings
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.Mahler

open Polynomial

variable {b : ℕ} {x : ℝ} {ι : Type*} {r : ι → ℚ[X]}

section Fintype

variable [Fintype ι]

/-- The weighted sum distributes over rational linear combinations of summands. -/
theorem weighted_sum_smul (hb : 2 ≤ b) (hr : ∀ i, (r i).coeff 0 = 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (w : ι → ℚ) :
    weighted b (∑ i, w i • r i) x = ∑ i, (w i : ℝ) * weighted b (r i) x := by
  have hn : ‖x‖ < 1 := by simpa only [Real.norm_of_nonneg hx.1.le] using hx.2
  have hs := hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
    (hasSum_weighted hb (hr i) hn).mul_left (w i : ℝ)
  simpa only [weighted, map_sum, map_smul, Rat.smul_def] using hs.tsum_eq

/-- Positive coefficient chains commute with rational linear combinations. -/
theorem chainCoeff_sum_smul (hb : 2 ≤ b) {m : ℕ} (hm : 0 < m) (w : ι → ℚ) :
    chainCoeff b (∑ i, w i • r i) m = ∑ i, w i * chainCoeff b (r i) m := by
  let D := Finset.univ.sup fun i ↦ (r i).natDegree
  have hD (i : ι) : (r i).natDegree ≤ D :=
    Finset.le_sup (f := fun i ↦ (r i).natDegree) (Finset.mem_univ i)
  have hsum : (∑ i, w i • r i).natDegree ≤ D :=
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_smul_le _ _).trans (hD i)
  rw [chainCoeff_eq_chainSumUpTo hb hm hsum]
  simp_rw [chainCoeff_eq_chainSumUpTo hb hm (hD _), chainSumUpTo, finsetSum_coeff,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- A rational linear combination is algebraic precisely when all its chain totals cancel. -/
theorem isAlgebraic_sum_weighted_iff (hb : 2 ≤ b) (hr : ∀ i, (r i).coeff 0 = 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) (w : ι → ℚ) :
    IsAlgebraic ℚ (∑ i, (w i : ℝ) * weighted b (r i) x) ↔
      ∀ m : ℕ, 0 < m → ¬ b ∣ m → ∑ i, w i * chainCoeff b (r i) m = 0 := by
  have hs : (∑ i, w i • r i).coeff 0 = 0 := by simp [hr]
  rw [← weighted_sum_smul hb hr hx, isAlgebraic_weighted_iff_chainTest hb hs hx hxa,
    chainTest_eq_true_iff hb]
  exact forall_congr' fun m ↦ forall_congr' fun hm ↦ by rw [chainCoeff_sum_smul hb hm]

/-- The column of the finite chain matrix for a summand. Rows with zero exponent or
exponent divisible by `b` are kept as zero rows. -/
def chainColumn (b D : ℕ) (r : ℚ[X]) (m : Fin (D + 1)) : ℚ :=
  if 0 < (m : ℕ) ∧ ¬ b ∣ (m : ℕ) then chainCoeff b r m else 0

/-- The finite matrix detects exactly the rational combinations with algebraic value. -/
theorem isAlgebraic_sum_weighted_iff_chainColumn (hb : 2 ≤ b)
    (hr : ∀ i, (r i).coeff 0 = 0) {D : ℕ} (hD : ∀ i, (r i).natDegree ≤ D)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) (w : ι → ℚ) :
    IsAlgebraic ℚ (∑ i, (w i : ℝ) * weighted b (r i) x) ↔
      Fintype.linearCombination ℚ (fun i ↦ chainColumn b D (r i)) w = 0 := by
  rw [isAlgebraic_sum_weighted_iff hb hr hx hxa]
  simp only [Fintype.linearCombination_apply, funext_iff, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]
  constructor
  · intro h m
    by_cases hm : 0 < (m : ℕ) ∧ ¬ b ∣ (m : ℕ)
    · simpa [chainColumn, hm] using h m hm.1 hm.2
    · simp only [chainColumn, ite_eq_right hm, mul_zero, Finset.sum_const_zero]
  · intro h m hm hd
    by_cases hDm : m < D + 1
    · simpa [chainColumn, hm, hd] using h ⟨m, hDm⟩
    · apply Finset.sum_eq_zero
      intro i _
      rw [chainCoeff_eq_zero_of_lt hb (show (r i).natDegree < m by have := hD i; omega), mul_zero]

/-- The class of a real number modulo the rational subspace of algebraic real numbers. -/
def modAlgebraic : ℝ →ₗ[ℚ] ℝ ⧸ (algebraicClosure ℚ ℝ).toSubalgebra.toSubmodule :=
  (algebraicClosure ℚ ℝ).toSubalgebra.toSubmodule.mkQ

/-- The zero class consists exactly of the algebraic reals. -/
theorem modAlgebraic_eq_zero_iff {y : ℝ} : modAlgebraic y = 0 ↔ IsAlgebraic ℚ y := by
  change y ∈ LinearMap.ker modAlgebraic ↔ IsAlgebraic ℚ y
  rw [modAlgebraic, Submodule.ker_mkQ]
  exact mem_algebraicClosure_iff

/-- The span of the readings modulo algebraic reals is isomorphic to the column span
of the finite rational coefficient matrix. -/
def chainColumnSpanEquiv (hb : 2 ≤ b) (hr : ∀ i, (r i).coeff 0 = 0) {D : ℕ}
    (hD : ∀ i, (r i).natDegree ≤ D) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) :
    Submodule.span ℚ (Set.range fun i ↦ chainColumn b D (r i)) ≃ₗ[ℚ]
      Submodule.span ℚ (Set.range fun i ↦ modAlgebraic (weighted b (r i) x)) := by
  let f := Fintype.linearCombination ℚ fun i ↦ chainColumn b D (r i)
  let g := Fintype.linearCombination ℚ fun i ↦ modAlgebraic (weighted b (r i) x)
  have hker : f.ker = g.ker := by
    ext w
    change f w = 0 ↔ g w = 0
    have hg : g w = modAlgebraic (∑ i, (w i : ℝ) * weighted b (r i) x) := by
      simp [g, Fintype.linearCombination_apply, map_sum, ← map_smul, Algebra.smul_def]
    rw [hg, modAlgebraic_eq_zero_iff]
    exact (isAlgebraic_sum_weighted_iff_chainColumn hb hr hD hx hxa w).symm
  have e : f.range ≃ₗ[ℚ] g.range :=
    f.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans g.quotKerEquivRange)
  exact (LinearEquiv.ofEq _ _ (Fintype.range_linearCombination _ _).symm).trans
    (e.trans (LinearEquiv.ofEq _ _ (Fintype.range_linearCombination _ _)))

end Fintype

/-- The matrix rank is the dimension of the rational span modulo algebraic reals. -/
theorem finrank_weighted_modAlgebraic [Finite ι] (hb : 2 ≤ b)
    (hr : ∀ i, (r i).coeff 0 = 0) {D : ℕ}
    (hD : ∀ i, (r i).natDegree ≤ D) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦ modAlgebraic (weighted b (r i) x))) =
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦ chainColumn b D (r i))) := by
  let := Fintype.ofFinite ι
  exact (chainColumnSpanEquiv hb hr hD hx hxa).finrank_eq.symm

/-- Distinct chain heads give distinct unit columns for the corresponding monomials. -/
theorem chainCoeff_X_pow_of_not_dvd {m n : ℕ} (hn : ¬ b ∣ n) :
    chainCoeff b (X ^ n) m = if m = n then 1 else 0 := by
  unfold chainCoeff chainSumUpTo
  rw [Finset.sum_range_succ']
  rw [Finset.sum_eq_zero]
  · simp [coeff_X_pow]
  · intro j _
    rw [coeff_X_pow, ite_eq_right]
    intro h
    apply hn
    rw [← h, pow_succ, ← Nat.mul_assoc]
    exact dvd_mul_left _ _

private theorem linearIndependent_weighted_monomials_fintype [Finite ι] (hb : 2 ≤ b)
    {m : ι → ℕ} (hm : ∀ i, ¬ b ∣ m i) (hinj : Function.Injective m)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) :
    LinearIndependent ℚ (fun i ↦ modAlgebraic (weighted b (X ^ m i) x)) := by
  classical
  let := Fintype.ofFinite ι
  rw [linearIndependent_iff_injective_fintypeLinearCombination, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro w hw
  rw [Fintype.linearCombination_apply, ← map_zero modAlgebraic] at hw
  have hcomb : modAlgebraic (∑ i, (w i : ℝ) * weighted b (X ^ m i) x) = 0 := by
    simpa [map_sum, ← map_smul, Algebra.smul_def] using hw
  have hmpos (i : ι) : 0 < m i := Nat.pos_of_ne_zero (fun he ↦ hm i (he.symm ▸ dvd_zero b))
  have hr (i : ι) : (X ^ m i : ℚ[X]).coeff 0 = 0 := by
    simp [coeff_X_pow, (hmpos i).ne'.symm]
  have h := (isAlgebraic_sum_weighted_iff hb hr hx hxa w).mp (modAlgebraic_eq_zero_iff.mp hcomb)
  ext i
  specialize h (m i) (hmpos i) (hm i)
  simp only [chainCoeff_X_pow_of_not_dvd (hm _), hinj.eq_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h

/-- Monomials at distinct chain heads give rationally independent classes of readings
modulo algebraic reals. -/
theorem linearIndependent_weighted_monomials (hb : 2 ≤ b) {m : ι → ℕ}
    (hm : ∀ i, ¬ b ∣ m i) (hinj : Function.Injective m)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) :
    LinearIndependent ℚ (fun i ↦ modAlgebraic (weighted b (X ^ m i) x)) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  exact linearIndependent_weighted_monomials_fintype hb (m := m ∘ (Subtype.val : s → ι))
    (fun i ↦ hm i) (hinj.comp Subtype.val_injective) hx hxa

section Fintype

variable [Fintype ι]

/-- A kernel vector of the chain matrix gives a normalized polynomial expression
for the corresponding combination on the whole positive open unit interval. -/
theorem sum_weighted_eq_aeval_chainPrimitive (hb : 2 ≤ b)
    (hr : ∀ i, (r i).coeff 0 = 0) {D : ℕ} (hD : ∀ i, (r i).natDegree ≤ D)
    (w : ι → ℚ) (hw : Fintype.linearCombination ℚ (fun i ↦ chainColumn b D (r i)) w = 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ i, (w i : ℝ) * weighted b (r i) x) =
      aeval x (chainPrimitive b (∑ i, w i • r i)) := by
  have hzero : (∑ i, w i • r i).coeff 0 = 0 := by simp [hr]
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hahalf : IsAlgebraic ℚ (1 / 2 : ℝ) := by
    simpa using isAlgebraic_algebraMap (A := ℝ) (1 / 2 : ℚ)
  have halg := (isAlgebraic_sum_weighted_iff_chainColumn hb hr hD hhalf hahalf w).mpr hw
  rw [← weighted_sum_smul hb hr hhalf] at halg
  have ht := (isAlgebraic_weighted_iff_chainTest hb hzero hhalf hahalf).mp halg
  rw [← weighted_sum_smul hb hr hx, weighted_eq_aeval_chainPrimitive hb hzero hx ht]

/-- Polynomial identities with rational weights on `(0,1)` are exactly the normalized
polynomial expressions coming from the finite chain matrix. -/
theorem exists_polynomial_sum_weighted_iff (hb : 2 ≤ b)
    (hr : ∀ i, (r i).coeff 0 = 0) {D : ℕ} (hD : ∀ i, (r i).natDegree ≤ D) (w : ι → ℚ) :
    (∃ q : ℚ[X], ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑ i, (w i : ℝ) * weighted b (r i) t) = aeval t q) ↔
        Fintype.linearCombination ℚ (fun i ↦ chainColumn b D (r i)) w = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hahalf : IsAlgebraic ℚ (1 / 2 : ℝ) := by
      simpa using isAlgebraic_algebraMap (A := ℝ) (1 / 2 : ℚ)
    apply (isAlgebraic_sum_weighted_iff_chainColumn hb hr hD hhalf hahalf w).mp
    rw [hq _ hhalf]
    by_contra h
    exact (transcendental_aeval_iff.mp h).1 hahalf
  · intro hw
    exact ⟨_, fun _ hx ↦ sum_weighted_eq_aeval_chainPrimitive hb hr hD w hw hx⟩

/-- A nonzero kernel vector gives a nonzero polynomial relation over `ℚ` at an
algebraic argument. -/
theorem exists_polynomial_relation_of_chainColumn (hb : 2 ≤ b)
    (hr : ∀ i, (r i).coeff 0 = 0) {D : ℕ} (hD : ∀ i, (r i).natDegree ≤ D)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) {w : ι → ℚ} (hw : w ≠ 0)
    (hker : Fintype.linearCombination ℚ (fun i ↦ chainColumn b D (r i)) w = 0) :
    ∃ P : MvPolynomial ι ℚ, P ≠ 0 ∧
      MvPolynomial.aeval (fun i ↦ weighted b (r i) x) P = 0 := by
  classical
  let L : MvPolynomial ι ℚ := ∑ i, MvPolynomial.C (w i) * MvPolynomial.X i
  let y : ℝ := ∑ i, (w i : ℝ) * weighted b (r i) x
  have hy : IsAlgebraic ℚ y :=
    (isAlgebraic_sum_weighted_iff_chainColumn hb hr hD hx hxa w).mpr hker
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    contrapose! hw
    exact funext hw
  let f : ι → ℚ[X] := Pi.single j (C (w j)⁻¹ * X)
  have he : MvPolynomial.aeval f L = X := by
    simp_rw [L, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, f,
      Pi.single_apply, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), ← mul_assoc,
      ← Polynomial.C_eq_algebraMap, ← map_mul, mul_inv_cancel₀ hj, map_one, one_mul]
  refine ⟨aeval L (minpoly ℚ y), ?_, ?_⟩
  · intro hP
    apply minpoly.ne_zero hy.isIntegral
    have h := congrArg (MvPolynomial.aeval f) hP
    simpa only [map_zero, ← aeval_algHom_apply, he, aeval_X_left_apply] using h
  · rw [← aeval_algHom_apply]
    have h : MvPolynomial.aeval (fun i ↦ weighted b (r i) x) L = y := by
      simp [L, y]
    rw [h, minpoly.aeval]

end Fintype

/-- Algebraic independence of the values requires independent columns in the chain matrix. -/
theorem linearIndependent_chainColumn_of_algebraicIndependent [Finite ι] (hb : 2 ≤ b)
    (hr : ∀ i, (r i).coeff 0 = 0) {D : ℕ} (hD : ∀ i, (r i).natDegree ≤ D)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x)
    (h : AlgebraicIndependent ℚ (fun i ↦ weighted b (r i) x)) :
    LinearIndependent ℚ (fun i ↦ chainColumn b D (r i)) := by
  let := Fintype.ofFinite ι
  rw [linearIndependent_iff_injective_fintypeLinearCombination, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro w hker
  by_contra hw
  obtain ⟨P, hn, hP⟩ := exists_polynomial_relation_of_chainColumn hb hr hD hx hxa hw hker
  exact hn (h.eq_zero_of_aeval_eq_zero P hP)

end TDCSG.Continuation.Mahler
