/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Vandermonde
public import TDCSG.CriticalRadius.LagWalk
import Mathlib.Data.Nat.Choose.Sum
import TDCSG.CriticalRadius.CosetWalk

/-!
# Monomial rank tests on physical switch orbits

At every complex position we use the vector of monomial evaluations through degree `C`.
Translation by the negative of an initial position makes the vector at a later position
record their displacement. The corresponding square sampling matrices have Vandermonde
determinants, so their nonvanishing detects distinct points or distinct displacements.
-/

@[expose] public section

open Complex Set
open scoped Finset Real

namespace TDCSG.CriticalRadius

/-- The monomial evaluation vector through degree `C`, in the copy of `ℂ^(C+1)` over `z`. -/
def monomialVector (C : ℕ) (z : ℂ) : Fin (C + 1) → ℂ :=
  fun k ↦ z ^ (k : ℕ)

/-- The binomial change of coordinates for translation by `d`. Row `k` collects the
coefficients of the polynomial `(X + d)^k`. -/
noncomputable def monomialTranslation (C : ℕ) (d : ℂ) :
    (Fin (C + 1) → ℂ) →ₗ[ℂ] (Fin (C + 1) → ℂ) :=
  (Matrix.of fun (k i : Fin (C + 1)) ↦
    if i ≤ k then (Nat.choose k i : ℂ) * d ^ ((k : ℕ) - i) else 0).mulVecLin

/-- Translating a monomial evaluation vector evaluates at the translated point. -/
theorem monomialTranslation_apply (C : ℕ) (d z : ℂ) :
    monomialTranslation C d (monomialVector C z) = monomialVector C (z + d) := by
  ext k
  simp only [monomialTranslation, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, monomialVector]
  calc
    _ = ∑ i ∈ Finset.range (C + 1),
        (if i ≤ (k : ℕ) then (Nat.choose (k : ℕ) i : ℂ) * d ^ ((k : ℕ) - i) else 0) *
          z ^ i := by
      rw [← Fin.sum_univ_eq_sum_range]
      rfl
    _ = ∑ i ∈ Finset.range ((k : ℕ) + 1),
        (if i ≤ (k : ℕ) then (Nat.choose (k : ℕ) i : ℂ) * d ^ ((k : ℕ) - i) else 0) *
          z ^ i := by
      symm
      apply Finset.sum_subset (Finset.range_mono k.isLt)
      intro i _ hi
      simp [show ¬ i ≤ (k : ℕ) by simpa [Nat.lt_succ_iff] using hi]
    _ = (z + d) ^ (k : ℕ) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      ac_rfl

/-- Translating to the initial point as origin evaluates on the physical displacement. -/
theorem monomialTranslation_neg_apply (C : ℕ) (x y : ℂ) :
    monomialTranslation C (-x) (monomialVector C y) = monomialVector C (y - x) := by
  rw [monomialTranslation_apply, sub_eq_add_neg]

/-- At lag `j`, each row samples the vector at the later point, translated by the negative
of the point at the sampled index. -/
noncomputable def lagEvaluationMatrix (t : ℕ → ℂ) (j C : ℕ) (s : Fin (C + 1) → ℕ) :
    Matrix (Fin (C + 1)) (Fin (C + 1)) ℂ :=
  Matrix.of fun i ↦ monomialTranslation C (-t (s i)) (monomialVector C (t (s i + j)))

/-- The matrix of translated evaluations is a Vandermonde matrix on the sampled displacements. -/
theorem lagEvaluationMatrix_eq_vandermonde (t : ℕ → ℂ) (j C : ℕ) (s : Fin (C + 1) → ℕ) :
    lagEvaluationMatrix t j C s = Matrix.vandermonde (fun i ↦ t (s i + j) - t (s i)) := by
  ext i k
  rw [lagEvaluationMatrix, Matrix.of_apply, monomialTranslation_neg_apply]
  rfl

/-- Lag `j` is rank deficient in dimension `C + 1` if every square sample is singular. -/
def LagRankDeficient (t : ℕ → ℂ) (j C : ℕ) : Prop :=
  ∀ s : Fin (C + 1) → ℕ, (lagEvaluationMatrix t j C s).det = 0

/-- Singular samples at a lag are equivalent to at most `C` distinct displacements there.
The finiteness requirement excludes infinite displacement sets, whose `ncard` is zero. -/
theorem lagRankDeficient_iff (t : ℕ → ℂ) (j C : ℕ) :
    LagRankDeficient t j C ↔ (lagDisplacements t j).Finite ∧ (lagDisplacements t j).ncard ≤ C := by
  classical
  have hex :
      (∃ s : Fin (C + 1) → ℕ, (lagEvaluationMatrix t j C s).det ≠ 0) ↔
        ((C + 1 : ℕ) : ℕ∞) ≤ (lagDisplacements t j).encard := by
    rw [Set.le_encard_iff_exists_fin_injective]
    simp only [lagEvaluationMatrix_eq_vandermonde, Matrix.det_vandermonde_ne_zero_iff]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨_, fun i ↦ mem_range_self (s i), hs⟩
    · rintro ⟨f, hf, hf_injective⟩
      choose s hs using hf
      exact ⟨s, by simpa only [hs] using hf_injective⟩
  have hle : ¬ ((C + 1 : ℕ) : ℕ∞) ≤ (lagDisplacements t j).encard ↔
      (lagDisplacements t j).encard ≤ C := by
    rw [Set.encard_le_coe_iff_finite_ncard_le]
    by_cases hfinite : (lagDisplacements t j).Finite
    · rw [← hfinite.cast_ncard_eq, ENat.natCast_le_natCast]
      simp [hfinite]
    · simp [Set.encard_eq_top_iff.mpr hfinite, hfinite]
  rw [← Set.encard_le_coe_iff_finite_ncard_le, ← hle, ← hex]
  simp [LagRankDeficient]

/-- There is some dimension in which the rank deficient lags have positive upper density. -/
def HasDeficientLagRankOnDenseLags (t : ℕ → ℂ) : Prop :=
  ∃ C K : ℕ, ∀ m : ℕ, ∃ N ≥ m, ∃ J : Finset ℕ,
    J ⊆ Finset.range (N + 1) ∧ (∀ j ∈ J, LagRankDeficient t j C) ∧ N + 1 ≤ K * #J

/-- Positive upper density of rank deficiency is equivalent to positive upper density
of bounded displacement counts. -/
theorem hasDeficientLagRankOnDenseLags_iff (t : ℕ → ℂ) :
    HasDeficientLagRankOnDenseLags t ↔ HasBoundedLagDisplacementsOnDenseLags t := by
  simp only [HasDeficientLagRankOnDenseLags, HasBoundedLagDisplacementsOnDenseLags,
    lagRankDeficient_iff]

/-- Vectors sampled on the orbit and expressed in coordinates relative to its seed. -/
def orbitEvaluationMatrix (p : ℂ) (C : ℕ) (s : Fin (C + 1) → ℂ) :
    Matrix (Fin (C + 1)) (Fin (C + 1)) ℂ :=
  Matrix.of fun i ↦ monomialVector C (s i - p)

/-- One orbit is infinite exactly when a sample from it yields an invertible evaluation matrix
in each dimension. -/
theorem infinite_orbit_iff_exists_orbitEvaluationMatrix_det_ne_zero (n : ℕ) (r : ℝ) (p : ℂ) :
    (orbit n n r r p).Infinite ↔ ∀ C : ℕ, ∃ s : Fin (C + 1) → ℂ,
      (∀ i, s i ∈ orbit n n r r p) ∧ (orbitEvaluationMatrix p C s).det ≠ 0 := by
  have hdet (C : ℕ) (s : Fin (C + 1) → ℂ) :
      (orbitEvaluationMatrix p C s).det ≠ 0 ↔ Function.Injective s := by
    change (Matrix.vandermonde (fun i ↦ s i - p)).det ≠ 0 ↔ _
    rw [Matrix.det_vandermonde_sub, Matrix.det_vandermonde_ne_zero_iff]
  simp only [hdet, ← Set.le_encard_iff_exists_fin_injective]
  constructor
  · intro hinf C
    rw [Set.encard_eq_top_iff.mpr hinf]
    exact le_top
  · intro h hfinite
    have hlarge := h (orbit n n r r p).ncard
    rw [← hfinite.cast_ncard_eq, ENat.natCast_le_natCast] at hlarge
    exact Nat.not_succ_le_self _ hlarge

/-- Every physical evaluation of a switch walk stays in the orbit of its first evaluation. -/
theorem SwitchWalk.eval_range_subset_orbit {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    (range fun i ↦ c i + p - a i) ⊆ orbit n n r r (c 0 + p - a 0) := by
  have hmem (i : ℕ) : c i + p - a i ∈ orbit n n r r (c 0 + p - a 0) := by
    induction i with
    | zero => exact mem_orbit_self _ _ _ _ _
    | succ i ih =>
      obtain ⟨k, hk⟩ := hstep i
      rw [← orbit_eq_of_mem ih]
      simpa only [sub_eq_add_neg, add_assoc] using
        CosetWalk.switch_eval_mem_orbit (hcenter i) (hcenter (i + 1))
          (hactive i) (hactive (i + 1)) hk
  exact range_subset_iff.mpr hmem

/-- The physical evaluations of a switch walk have infinite range exactly when the
pulled-back centres do. -/
theorem SwitchWalk.infinite_range_eval_iff {p : ℂ} {a c : ℕ → ℂ}
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    (range fun i ↦ c i + p - a i).Infinite ↔ (range a).Infinite := by
  let F : Set ℂ := {leftCenter, rightCenter}
  have hF : F.Finite := (finite_singleton rightCenter).insert leftCenter
  have transfer (b : ℕ → ℂ) (hb : (range b).Finite) :
      (range fun i ↦ c i + p - b i).Finite := by
    refine ((hF.prod hb).image (fun z : ℂ × ℂ ↦ z.1 + p - z.2)).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨(c i, b i), ⟨hcenter i, mem_range_self i⟩, rfl⟩
  refine ⟨fun heval ha ↦ heval (transfer _ ha), fun ha heval ↦ ha ?_⟩
  simpa only [sub_sub_cancel] using transfer _ heval

/-- A bounded lag walk is exactly an infinite-range switch walk whose physical evaluations
have deficient rank in a fixed dimension at every lag. -/
theorem hasBoundedLagWalk_iff_exists_deficient_eval_rank (n : ℕ) (r : ℝ) :
    HasBoundedLagWalk n r ↔
      ∃ (p : ℂ) (a c : ℕ → ℂ), (range fun i ↦ c i + p - a i).Infinite ∧
        (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, dist p (a i) ≤ r) ∧
        (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
        ∃ C, ∀ j, LagRankDeficient (fun i ↦ c i + p - a i) j C := by
  rw [hasBoundedLagWalk_iff_exists_bounded_eval_lags]
  constructor <;> rintro ⟨p, a, c, hinf, hcenter, hactive, hstep, hbound⟩
  · exact ⟨p, a, c, (SwitchWalk.infinite_range_eval_iff hcenter).2 hinf,
      hcenter, hactive, hstep, by
        simpa only [lagRankDeficient_iff, HasBoundedLagDisplacements] using hbound⟩
  · exact ⟨p, a, c, (SwitchWalk.infinite_range_eval_iff hcenter).1 hinf,
      hcenter, hactive, hstep, by
        simpa only [lagRankDeficient_iff, HasBoundedLagDisplacements] using hbound⟩

/-- At nonzero order it suffices to have deficient rank on a set of lags of
positive upper density. -/
theorem hasBoundedLagWalk_iff_exists_deficient_eval_rank_onDenseLags {n : ℕ} (hn : n ≠ 0)
    (r : ℝ) :
    HasBoundedLagWalk n r ↔
      ∃ (p : ℂ) (a c : ℕ → ℂ), (range fun i ↦ c i + p - a i).Infinite ∧
        (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, dist p (a i) ≤ r) ∧
        (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
        HasDeficientLagRankOnDenseLags (fun i ↦ c i + p - a i) := by
  rw [hasBoundedLagWalk_iff_exists_dense_eval_lags hn]
  constructor <;> rintro ⟨p, a, c, hinf, hcenter, hactive, hstep, hbound⟩
  · exact ⟨p, a, c, (SwitchWalk.infinite_range_eval_iff hcenter).2 hinf,
      hcenter, hactive, hstep, (hasDeficientLagRankOnDenseLags_iff _).2 hbound⟩
  · exact ⟨p, a, c, (SwitchWalk.infinite_range_eval_iff hcenter).1 hinf,
      hcenter, hactive, hstep, (hasDeficientLagRankOnDenseLags_iff _).1 hbound⟩

/-- At a transcendental critical radius, the lags admitting a full rank physical evaluation
matrix have density one in every fixed dimension on each infinite-range switch walk.
For any integer `K > 0`, eventually every set of deficient lags in `{0, …, N}`
contains less than a fraction `1 / K` of that interval. -/
theorem density_one_full_eval_rank_of_not_isAlgebraic_criticalRadius {n : ℕ} (hn : n ≠ 0)
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n)) {p : ℂ} {a c : ℕ → ℂ}
    (hinf : (range fun i ↦ c i + p - a i).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (C K : ℕ) :
    ∃ m : ℕ, ∀ N ≥ m, ∀ J : Finset ℕ, J ⊆ Finset.range (N + 1) →
      (∀ j ∈ J, LagRankDeficient (fun i ↦ c i + p - a i) j C) → K * #J < N + 1 := by
  classical
  by_contra! hdense
  apply hr
  apply isAlgebraic_criticalRadius_of_hasBoundedLagWalk hn
  exact (hasBoundedLagWalk_iff_exists_deficient_eval_rank_onDenseLags hn _).2
    ⟨p, a, c, hinf, hcenter, hactive, hstep, C, K, hdense⟩

end TDCSG.CriticalRadius
