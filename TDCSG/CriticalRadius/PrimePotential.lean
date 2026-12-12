/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CenteredPotential
public import TDCSG.CriticalRadius.SevenUpper

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis

/-!
# Exact folded potentials at prime orders

At prime orders, an unrestricted solution for the unit weight comes from the linear
independence of the powers of a primitive root below its cyclotomic degree. Centering
this solution gives a bounded exact potential precisely when the disk group is finite.
-/

@[expose] public section

open Polynomial

namespace TDCSG.CriticalRadius

private theorem exists_unrestricted_unitWeight_solution {n : ℕ} (hn : n.Prime) :
    ∃ g : ℂ → ℝ, ∀ (k : ℕ) z,
      g z + g (FoldedWalk.zeta n ^ k - z) = unitWeight (FoldedWalk.zeta n ^ k) := by
  let ζ := FoldedWalk.zeta n
  have hζ : IsPrimitiveRoot ζ n := by
    simpa only [ζ, FoldedWalk.zeta_eq_exp] using Complex.isPrimitiveRoot_exp n hn.ne_zero
  have hdeg : (minpoly ℚ ζ).natDegree = n - 1 := by
    rw [← cyclotomic_eq_minpoly_rat hζ hn.pos, natDegree_cyclotomic, Nat.totient_prime hn]
  let v (i : Fin (n - 1)) := ζ ^ (i : ℕ)
  have hv : LinearIndependent ℚ v := by
    dsimp only [v]
    rw [← hdeg]
    exact linearIndependent_pow ζ
  -- Separate the constant power from the span of the remaining independent powers.
  let S : Set (Fin (n - 1)) := {i | 0 < (i : ℕ)}
  let W := Submodule.span ℚ (v '' S)
  let i₀ : Fin (n - 1) := ⟨0, Nat.sub_pos_of_lt hn.one_lt⟩
  have hone : (1 : ℂ) ∉ W := by
    simpa [W, v, i₀] using hv.notMem_span_image (s := S) (x := i₀) (by simp [S, i₀])
  obtain ⟨L, hL, hLone⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[ℚ] ℝ) hone 1
  have hLzero (j : ℕ) (hj : 0 < j) (hjn : j < n - 1) : L (ζ ^ j) = 0 := by
    have hmem : ζ ^ j ∈ W := Submodule.subset_span ⟨⟨j, hjn⟩, hj, rfl⟩
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun hL ⟨ζ ^ j, hmem⟩
  have hden : 1 - ζ ≠ 0 := sub_ne_zero.2 (hζ.ne_one hn.one_lt).symm
  let A (k : ℕ) := L ((ζ ^ k - ζ) / (1 - ζ))
  have hA : ∀ k : ℕ, 0 < k → k < n → A k = 0 := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _ hk
      rcases k.eq_zero_or_pos with rfl | hpos
      · simp [A]
      · have he : (ζ ^ (k + 1) - ζ) / (1 - ζ) = (ζ ^ k - ζ) / (1 - ζ) - ζ ^ k := by
          field_simp
          rw [pow_succ]
          ring
        change L ((ζ ^ (k + 1) - ζ) / (1 - ζ)) = 0
        rw [he, map_sub, hLzero k hpos (by omega), sub_zero]
        exact ih hpos (by omega)
  have hsmall (k : ℕ) (hk : k < n) : A k = unitWeight (ζ ^ k) := by
    rcases k.eq_zero_or_pos with rfl | hpos
    · simp [A, unitWeight, div_self hden, hLone]
    · have hpow : ζ ^ k ≠ 1 := fun he ↦
        (Nat.le_of_dvd hpos ((hζ.pow_eq_one_iff_dvd k).1 he)).not_gt hk
      simp [hA k hpos hk, unitWeight, hpow]
  have hvalue (k : ℕ) : A k = unitWeight (ζ ^ k) := by
    simpa only [A, ← pow_eq_pow_mod k hζ.pow_eq_one] using hsmall (k % n) (Nat.mod_lt k hn.pos)
  refine ⟨fun z ↦ L (z / (1 - ζ)) - L (ζ / (1 - ζ)) / 2, fun k z ↦ ?_⟩
  rw [show unitWeight (FoldedWalk.zeta n ^ k) = A k from (hvalue k).symm]
  change _ = L ((ζ ^ k - ζ) / (1 - ζ))
  simp only [sub_div, map_sub]
  ring

/-- At prime orders, the disk group is finite exactly when it admits a bounded exact folded
potential for the weight counting switches with rotation factor `1`. -/
theorem finite_GG_iff_hasFoldedPotential_unitWeight {n : ℕ} (hn : n.Prime) (r : ℝ) :
    Finite (GG n n r r) ↔ HasFoldedPotential n r 0 unitWeight := by
  exact ⟨fun hfinite ↦ hasFoldedPotential_of_finite_GG hn.ne_zero hfinite
    (exists_unrestricted_unitWeight_solution hn),
    finite_GG_of_hasFoldedPotential_unitWeight hn.ne_zero⟩

/-- At prime orders with an attained critical radius, bounded exact folded potentials for the
unit weight exist precisely at radii strictly below the critical radius. -/
theorem hasFoldedPotential_unitWeight_iff_lt_criticalRadius {n : ℕ} (hn : n.Prime)
    (hne : (infiniteRadii n).Nonempty) (r : ℝ) :
    HasFoldedPotential n r 0 unitWeight ↔ r < criticalRadius n := by
  rw [← finite_GG_iff_hasFoldedPotential_unitWeight hn r, ← not_infinite_iff_finite,
    ← mem_infiniteRadii, infiniteRadii_eq_Ici hne, Set.mem_Ici, not_le]

end TDCSG.CriticalRadius

namespace TDCSG.Seven

open CriticalRadius

/-- The order-seven critical radius equals the candidate exactly when there is a bounded exact
folded potential for the unit weight at every smaller radius. -/
theorem criticalRadius_eq_candidate_iff_forall_lt_hasFoldedPotential :
    criticalRadius 7 = candidate ↔ ∀ r < candidate, HasFoldedPotential 7 r 0 unitWeight := by
  have hne : (infiniteRadii 7).Nonempty :=
    ⟨candidate, mem_infiniteRadii.2 infinite_GG_candidate⟩
  have hp (r : ℝ) := hasFoldedPotential_unitWeight_iff_lt_criticalRadius (by decide) hne r
  refine ⟨fun h r hr ↦ (hp r).2 (hr.trans_le h.ge),
    fun h ↦ criticalRadius_le_candidate.antisymm ?_⟩
  exact le_of_not_gt fun hlt ↦ (lt_irrefl _) ((hp _).1 (h _ hlt))

/-- The infinite group at the candidate precludes a bounded exact folded potential there. -/
theorem not_hasFoldedPotential_candidate : ¬ HasFoldedPotential 7 candidate 0 unitWeight := by
  intro h
  exact not_finite_iff_infinite.2 infinite_GG_candidate
    (finite_GG_of_hasFoldedPotential_unitWeight (by decide) h)

end TDCSG.Seven

end
