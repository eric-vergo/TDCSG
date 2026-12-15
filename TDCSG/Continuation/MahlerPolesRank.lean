/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerPolesRecovery
public import TDCSG.Continuation.MahlerChainFamily

/-!
# Rational rank of a block of residues
-/

@[expose] public section

open Polynomial Filter Set Topology

noncomputable section

namespace TDCSG.Continuation.Mahler.Poles

variable {b : ℕ} {p : ℚ[X]} {k : ℤ} {s : ℂ}

variable {ι : Type*} {r : ι → ℚ[X]} {x : ℝ} {D : ℕ}

/-- A common degree bound provides a common block length. -/
theorem card_support_le (hp : p.coeff 0 = 0) (hD : p.natDegree ≤ D) :
    p.support.card ≤ D := by
  have hs : p.support ⊆ Finset.Icc 1 D := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨pos_of_mem_support hp hn, (le_natDegree_of_ne_zero
      (mem_support_iff.mp hn)).trans hD⟩
  simpa using Finset.card_le_card hs

/-- At fixed starting index, each summand contributes one finite column of residues. -/
def residueColumn (b D : ℕ) (k : ℤ) (p : ℚ[X]) (j : Fin D) : ℂ := residue b p (k + j.val)

section Fintype

variable [Fintype ι]

/-- The residues commute with rational linear combinations. -/
theorem residue_sum_smul (b : ℕ) (r : ι → ℚ[X]) (w : ι → ℚ) (k : ℤ) :
    residue b (∑ i, w i • r i) k = ∑ i, w i • residue b (r i) k := by
  simp only [residue, ← dirichletLinear_apply, map_sum, map_smul, Finset.sum_div, smul_div_assoc]

/-- Exactly the rational relations between the residue columns give algebraic sums. -/
theorem isAlgebraic_sum_weighted_iff_residueColumn (hb : 2 ≤ b)
    (hr : ∀ i, (r i).coeff 0 = 0) (hD : ∀ i, (r i).natDegree ≤ D)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) (k : ℤ) (w : ι → ℚ) :
    IsAlgebraic ℚ (∑ i, (w i : ℝ) * weighted b (r i) x) ↔
      Fintype.linearCombination ℚ (fun i ↦ residueColumn b D k (r i)) w = 0 := by
  have hp : (∑ i, w i • r i).coeff 0 = 0 := by simp [hr]
  have hd : (∑ i, w i • r i).natDegree ≤ D :=
    natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_smul_le _ _).trans (hD i)
  rw [← weighted_sum_smul hb hr hx, isAlgebraic_weighted_iff_chainTest hb hp hx hxa,
    chainTest_iff_block hb hp ((card_residual_le hb hp).trans (card_support_le hp hd)) k]
  simp only [Fintype.linearCombination_apply, funext_iff, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, residueColumn, ← residue_sum_smul, removable_iff hb]
  simp only [residue,
    div_eq_zero_iff, log_ne_zero hb, or_false]
  exact ⟨fun h j ↦ h j j.isLt, fun h j hj ↦ h ⟨j, hj⟩⟩

/-- A block of complex residues and the rational chain matrix have the same rational
relations. The equivalence itself has no input point among its parameters. -/
def residueColumnSpanEquiv (hb : 2 ≤ b)
    (hr : ∀ i, (r i).coeff 0 = 0) (hD : ∀ i, (r i).natDegree ≤ D) (k : ℤ) :
    Submodule.span ℚ (Set.range fun i ↦ residueColumn b D k (r i)) ≃ₗ[ℚ]
      Submodule.span ℚ (Set.range fun i ↦ chainColumn b D (r i)) := by
  let f := Fintype.linearCombination ℚ fun i ↦ residueColumn b D k (r i)
  let g := Fintype.linearCombination ℚ fun i ↦ chainColumn b D (r i)
  have hker : f.ker = g.ker := by
    ext w
    have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have ha : IsAlgebraic ℚ (1 / 2 : ℝ) := by
      simpa using isAlgebraic_algebraMap (A := ℝ) (1 / 2 : ℚ)
    exact (isAlgebraic_sum_weighted_iff_residueColumn hb hr hD hx ha k w).symm.trans
      (isAlgebraic_sum_weighted_iff_chainColumn hb hr hD hx ha w)
  have e : f.range ≃ₗ[ℚ] g.range :=
    f.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans g.quotKerEquivRange)
  exact (LinearEquiv.ofEq _ _ (Fintype.range_linearCombination _ _).symm).trans
    (e.trans (LinearEquiv.ofEq _ _ (Fintype.range_linearCombination _ _)))

end Fintype

/-- The rational rank is independent of the block origin. -/
theorem finrank_residueColumn [Finite ι] (hb : 2 ≤ b)
    (hr : ∀ i, (r i).coeff 0 = 0) (hD : ∀ i, (r i).natDegree ≤ D) (k : ℤ) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦ residueColumn b D k (r i))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦ chainColumn b D (r i))) := by
  let := Fintype.ofFinite ι
  exact (residueColumnSpanEquiv hb hr hD k).finrank_eq

/-- Reading dimension modulo algebraic reals equals the rational rank of the residue block. -/
theorem finrank_weighted_eq_residue [Finite ι] (hb : 2 ≤ b)
    (hr : ∀ i, (r i).coeff 0 = 0) (hD : ∀ i, (r i).natDegree ≤ D)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) (k : ℤ) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦ modAlgebraic (weighted b (r i) x))) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦ residueColumn b D k (r i))) :=
  (finrank_weighted_modAlgebraic hb hr hD hx hxa).trans (finrank_residueColumn hb hr hD k).symm

end TDCSG.Continuation.Mahler.Poles
