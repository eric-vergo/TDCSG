/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FoldedWalk

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis

/-!
# Order-seven directions in a subgroup with a proper integer height

A complex subgroup with a proper integer height and a finite family of extra generators
lifts to a discrete subgroup of a real space. The height and the generator coefficients
supply integer coordinates. With one extra generator, this gives at most four of the
seven directions.
-/

@[expose] public section

open Polynomial Set
open scoped BigOperators

namespace TDCSG.CriticalRadius

/-- A complex additive subgroup with a proper integer height, together with a finite family
of extra generators, has at most three plus the number of extra generators independent
integer directions. -/
theorem card_le_three_add_card_of_proper_height {ι J : Type*} [Fintype ι] [Fintype J]
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (u : J → ℂ) (a : ι → H) (m : ι → J → ℤ)
    (hind : LinearIndependent ℤ (fun i ↦ (a i : ℂ) + ∑ j, m i j • u j)) :
    Fintype.card ι ≤ 3 + Fintype.card J := by
  let E := ℂ × ℝ × (J → ℝ)
  let F : H × (J → ℤ) →+ E :=
    { toFun := fun x ↦ ((x.1 : ℂ) + ∑ j, x.2 j • u j, (h x.1 : ℝ), fun j ↦ (x.2 j : ℝ))
      map_zero' := by ext <;> simp [E]
      map_add' := fun x y ↦ by
        ext <;> simp [E, add_mul, Finset.sum_add_distrib, add_add_add_comm] }
  let b (i : ι) := F (a i, m i)
  let L := Submodule.span ℤ (range b)
  have hL : L ≤ F.range.toIntSubmodule :=
    Submodule.span_le.2 (range_subset_iff.2 fun i ↦ ⟨(a i, m i), rfl⟩)
  -- In the unit ball the integer coordinates vanish, leaving finitely many lifts.
  let T : Set E := (fun z : H ↦ F (z, 0)) '' {z : H | |h z| ≤ 0 ∧ ‖(z : ℂ)‖ ≤ 1}
  have hT : T.Finite := (hproper 0 1).image _
  have hdiscrete : DiscreteTopology L := by
    rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_induced_iff]
    refine ⟨Metric.ball 0 1 \ (T \ {0}), Metric.isOpen_ball.sdiff hT.sdiff.isClosed, ?_⟩
    ext x
    change (x : E) ∈ Metric.ball 0 1 \ (T \ {0}) ↔ x ∈ ({0} : Set L)
    constructor
    · rintro ⟨hxball, hxT⟩
      obtain ⟨⟨z, k⟩, hx⟩ := hL x.property
      change F (z, k) = (x : E) at hx
      have hxnorm : ‖F (z, k)‖ < 1 := by rwa [hx, ← mem_ball_zero_iff]
      have hk : k = 0 := by
        funext j
        have hkabs : |(k j : ℝ)| < 1 :=
          ((norm_le_pi_norm (F (z, k)).2.2 j).trans
            ((norm_snd_le (F (z, k)).2).trans (norm_snd_le _))).trans_lt hxnorm
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast hkabs)
      subst k
      have hzabs : |(h z : ℝ)| < 1 :=
        ((norm_fst_le (F (z, 0)).2).trans (norm_snd_le _)).trans_lt hxnorm
      have hz : h z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hzabs)
      have hzR : ‖(z : ℂ)‖ ≤ 1 := by
        simpa [F] using ((norm_fst_le (F (z, 0))).trans_lt hxnorm).le
      have hmem : (x : E) ∈ T := ⟨z, ⟨by simp [hz], hzR⟩, hx⟩
      exact mem_singleton_iff.2 (Subtype.ext (by_contra fun he ↦ hxT ⟨hmem, he⟩))
    · intro hx
      rw [mem_singleton_iff.mp hx]
      simp
  have hb : LinearIndependent ℤ b :=
    LinearIndependent.of_comp (LinearMap.fst ℤ ℂ (ℝ × (J → ℝ))) hind
  calc
    Fintype.card ι = (range b).finrank ℤ := (finrank_span_eq_card hb).symm
    _ = (range b).finrank ℝ := (Real.finrank_eq_int_finrank_of_discrete hdiscrete).symm
    _ ≤ Module.finrank ℝ E := (Submodule.span ℝ (range b)).finrank_le
    _ = 3 + Fintype.card J := by
      simp [E, Module.finrank_prod, Complex.finrank_real_complex, ← add_assoc]

/-- The first six powers of the primitive seventh root are rationally independent. -/
theorem linearIndependent_seven_zeta_pow :
    LinearIndependent ℚ (fun i : Fin 6 ↦ FoldedWalk.zeta 7 ^ (i : ℕ)) := by
  let ζ := FoldedWalk.zeta 7
  have hprime : Nat.Prime 7 := by decide
  have hζ : IsPrimitiveRoot ζ 7 := by
    simpa only [ζ, FoldedWalk.zeta_eq_exp] using Complex.isPrimitiveRoot_exp 7 hprime.ne_zero
  have hdeg : (minpoly ℚ ζ).natDegree = 6 := by
    rw [← cyclotomic_eq_minpoly_rat hζ hprime.pos, natDegree_cyclotomic, Nat.totient_prime hprime]
  change LinearIndependent ℚ (fun i : Fin 6 ↦ ζ ^ (i : ℕ))
  rw [← hdeg]
  exact linearIndependent_pow ζ

private theorem card_le_four_of_proper_height {ι : Type*} [Fintype ι]
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (u : ℂ) (a : ι → H) (m : ι → ℤ)
    (hind : LinearIndependent ℤ (fun i ↦ (a i : ℂ) + m i • u)) : Fintype.card ι ≤ 4 := by
  have hcard := card_le_three_add_card_of_proper_height (J := Unit) h hproper
    (fun _ ↦ u) a (fun i _ ↦ m i) (by simpa using hind)
  simpa using hcard

private theorem linearIndependent_five_seven_directions {f : Fin 5 → Fin 7}
    (hf : Function.Injective f) :
    LinearIndependent ℚ (fun i ↦ 2 * FoldedWalk.zeta 7 ^ (f i : ℕ)) := by
  let ζ := FoldedWalk.zeta 7
  have hprime : Nat.Prime 7 := by decide
  have hζ : IsPrimitiveRoot ζ 7 := by
    simpa only [ζ, FoldedWalk.zeta_eq_exp] using Complex.isPrimitiveRoot_exp 7 hprime.ne_zero
  have hbase : LinearIndependent ℚ (fun i : Fin 6 ↦ ζ ^ (i : ℕ)) :=
    linearIndependent_seven_zeta_pow
  -- Rotate the selected exponents so the missing exponent becomes the last one.
  obtain ⟨k, hk⟩ : ∃ k : Fin 7, ∀ i, f i ≠ k := by
    by_contra! hsurj
    simpa using Fintype.card_le_of_surjective f hsurj
  let t := Fin.last 6 - k
  have ht : t + k = Fin.last 6 := sub_add_cancel _ _
  have hlast (i : Fin 5) : t + f i ≠ Fin.last 6 :=
    fun he ↦ hk i (add_left_cancel (he.trans ht.symm))
  let j (i : Fin 5) : Fin 6 := (t + f i).castPred (hlast i)
  have hj : Function.Injective j := fun i i' he ↦
    hf (add_left_cancel (Fin.castPred_inj.1 he))
  have hpow : LinearIndependent ℚ (fun i ↦ ζ ^ (f i : ℕ)) := by
    apply LinearIndependent.of_comp (LinearMap.mulLeft ℚ (ζ ^ (t : ℕ)))
    simpa only [Function.comp_def, LinearMap.mulLeft_apply, j, Fin.coe_castPred, Fin.val_add,
      ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_add] using hbase.comp j hj
  exact hpow.map_injOn (LinearMap.mulLeft ℚ 2) (mul_right_injective₀ (two_ne_zero' ℂ)).injOn

/-- At order seven, at most four directions lie in a complex subgroup with a proper integer
height after adjoining the integer multiples of a single vector. -/
theorem ncard_seven_directions_le_four {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) (u : ℂ) :
    {i : Fin 7 | ∃ m : ℤ, 2 * FoldedWalk.zeta 7 ^ (i : ℕ) - m • u ∈ H}.ncard ≤ 4 := by
  let S : Set (Fin 7) := {i | ∃ m : ℤ, 2 * FoldedWalk.zeta 7 ^ (i : ℕ) - m • u ∈ H}
  change S.ncard ≤ 4
  by_contra! hcard
  have hfive : (5 : ℕ∞) ≤ S.encard := by
    rw [← S.toFinite.cast_ncard_eq]
    exact_mod_cast (show 5 ≤ S.ncard by omega)
  obtain ⟨f, hfS, hf⟩ := (le_encard_iff_exists_fin_injective S 5).1 hfive
  choose m hm using hfS
  let a (i : Fin 5) : H := ⟨2 * FoldedWalk.zeta 7 ^ (f i : ℕ) - m i • u, hm i⟩
  have hind : LinearIndependent ℤ (fun i ↦ (a i : ℂ) + m i • u) := by
    simpa [a] using (linearIndependent_five_seven_directions hf).restrict_scalars' ℤ
  simpa using card_le_four_of_proper_height h hproper u a m hind

end TDCSG.CriticalRadius

end
