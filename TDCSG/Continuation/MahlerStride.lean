/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerStrideRecovery
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Conjugate samples and rational rank of Mahler readings
-/

@[expose] public section

open Polynomial Set ComplexConjugate

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles.Stride

variable {b d D N : ℕ} {p : ℚ[X]} {x : ℝ}

/-- The positive indices supply the negative indices at no further cost. -/
theorem dirichlet_neg (b : ℕ) (p : ℚ[X]) (k : ℤ) :
    dirichlet p (mode b (-k)) = conj (dirichlet p (mode b k)) := by
  simp only [dirichlet, term, mode, map_sum, map_mul, map_ratCast, ← Complex.exp_conj, map_neg,
    map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast, Int.cast_neg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  ring

/-- The sample includes index zero. Knowing any bound of the form `2 * N + 1` on
the number of surviving chains allows the test to stop at index `d * N`. -/
theorem chainTest_iff_centered (hb : 2 ≤ b) (hd : 0 < d) (hg : Good b d)
    (hp : p.coeff 0 = 0) (hN : (residual b p).support.card ≤ 2 * N + 1) :
    chainTest b p = true ↔ Tests b d 0 p (N + 1) := by
  refine ⟨fun ht _ _ ↦ (removable_iff hb).mpr (dirichlet_eq_zero_of_chainTest hb hp ht _),
    fun h ↦ (chainTest_iff_tests hb hd hg hp hN (-↑(d * N))).mpr ?_⟩
  intro j hj
  have hh (i : ℕ) (hi : i ≤ N) : dirichlet p (mode b ↑(d * i)) = 0 := by
    simpa only [zero_add] using (removable_iff hb).mp (h i (Nat.lt_succ_of_le hi))
  rw [removable_iff hb]
  rcases le_total N j with hj' | hj'
  · rw [show -↑(d * N) + (↑(d * j) : ℤ) = ↑(d * (j - N)) by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj']; ring]
    exact hh _ (by omega)
  · rw [show -↑(d * N) + (↑(d * j) : ℤ) = -↑(d * (N - j)) by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj']; ring,
      dirichlet_neg, hh _ (by omega), map_zero]

theorem chainTest_iff_half (hb : 2 ≤ b) (hd : 0 < d) (hg : Good b d)
    (hp : p.coeff 0 = 0) :
    chainTest b p = true ↔ Tests b d 0 p ((residual b p).support.card / 2 + 1) :=
  chainTest_iff_centered hb hd hg hp (by omega)

/-- Counting possible heads excludes every positive multiple of the base. -/
theorem card_residual_le_degree (hb : 2 ≤ b) (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) :
    (residual b p).support.card ≤ D - D / b := by
  have hs : (residual b p).support ⊆ {m ∈ Finset.Ioc 0 D | ¬b ∣ m} := by
    intro m hm
    have hn := not_dvd_of_mem_residual hb hp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨pos_of_mem_support
      (coeff_zero_residual hb hp) hm, ?_⟩, hn⟩
    by_contra! h
    exact mem_support_iff.mp hm ((coeff_residual hb hn).trans (chainCoeff_eq_zero_of_lt hb
      (hD.trans_lt h)))
  have he := Finset.card_filter_add_card_filter_not (s := Finset.Ioc 0 D) (fun m ↦ b ∣ m)
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ioc] at he
  exact (Finset.card_le_card hs).trans (by omega)

variable {ι : Type*} {r : ι → ℚ[X]}

/-- One column contains the nonnegative samples up to and including `d * N`. -/
def column (b d N : ℕ) (p : ℚ[X]) (j : Fin (N + 1)) : ℂ := residue b p ↑(d * j.val)

/-- Vanishing of a rational combination of sampled columns detects algebraicity. -/
theorem isAlgebraic_sum_iff_column [Fintype ι] (hb : 2 ≤ b) (hd : 0 < d) (hg : Good b d)
    (hr : ∀ i, (r i).coeff 0 = 0) (hD : ∀ i, (r i).natDegree ≤ D)
    (hN : D - D / b ≤ 2 * N + 1) (hx : x ∈ Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x)
    (w : ι → ℚ) : IsAlgebraic ℚ (∑ i, (w i : ℝ) * weighted b (r i) x) ↔
      Fintype.linearCombination ℚ (fun i ↦ column b d N (r i)) w = 0 := by
  have hp : (∑ i, w i • r i).coeff 0 = 0 := by simp [hr]
  have hdeg : (∑ i, w i • r i).natDegree ≤ D :=
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_smul_le _ _).trans (hD i)
  rw [← weighted_sum_smul hb hr hx, isAlgebraic_weighted_iff_chainTest hb hp hx hxa,
    chainTest_iff_centered hb hd hg hp ((card_residual_le_degree hb hp hdeg).trans hN)]
  simp only [Tests, zero_add, removable_iff hb, Fintype.linearCombination_apply, funext_iff,
    Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, column, ← residue_sum_smul]
  simp only [residue, div_eq_zero_iff, log_ne_zero hb, or_false]
  exact ⟨fun h j ↦ h j j.isLt, fun h j hj ↦ h ⟨j, hj⟩⟩

/-- Half the available heads, rounded down, plus one sample determine the rational
dimension of the readings modulo algebraic numbers. -/
theorem finrank_weighted_eq_column [Finite ι] (hb : 2 ≤ b) (hd : 0 < d) (hg : Good b d)
    (hr : ∀ i, (r i).coeff 0 = 0) (hD : ∀ i, (r i).natDegree ≤ D)
    (hN : D - D / b ≤ 2 * N + 1) (hx : x ∈ Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦ modAlgebraic (weighted b (r i) x))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦ column b d N (r i))) := by
  let := Fintype.ofFinite ι
  let f := Fintype.linearCombination ℚ fun i ↦ chainColumn b D (r i)
  let g := Fintype.linearCombination ℚ fun i ↦ column b d N (r i)
  have he : f.ker = g.ker := by
    ext w
    exact (isAlgebraic_sum_weighted_iff_chainColumn hb hr hD hx hxa w).symm.trans
      (isAlgebraic_sum_iff_column hb hd hg hr hD hN hx hxa w)
  rw [finrank_weighted_modAlgebraic hb hr hD hx hxa,
    ← Fintype.range_linearCombination, ← Fintype.range_linearCombination]
  apply Nat.add_right_cancel (m := Module.finrank ℚ f.ker)
  exact f.finrank_range_add_finrank_ker.trans (by rw [he, g.finrank_range_add_finrank_ker])

end TDCSG.Continuation.Mahler.Poles.Stride
