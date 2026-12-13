/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenThreeCosets

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.RootsOfUnity.Complex
import TDCSG.CriticalRadius.SevenDirections

/-!
# Indicator sequences for four order-seven cosets

A four-coset cover that uses all seven directions has three independent representative
differences modulo the covering subgroup. The seven nonempty subsets of the three
representatives other than the initial one give distinct indicator sequences. Each has
an alternating increment determined by the switch direction alone.
-/

@[expose] public section

open Set
open scoped BigOperators

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7

private theorem eq_zero_of_direction_coordinates {J : Type*} [Fintype J] {H : AddSubgroup ℂ}
    (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hcard : Fintype.card J ≤ 3) (x : J → ℂ) (e : Fin 7 → J → ℤ)
    (he : ∀ d : Fin 7, 2 * ζ ^ (d : ℕ) - Fintype.linearCombination ℤ x (e d) ∈ H)
    {v : J → ℤ} (hv : Fintype.linearCombination ℤ x v ∈ H) : v = 0 := by
  classical
  by_contra! hzero
  have hex : ∃ j, v j ≠ 0 := by
    by_contra! hz
    exact hzero (funext hz)
  obtain ⟨j, hj⟩ := hex
  let T := ↥((Finset.univ : Finset J).erase j)
  let E (d : Fin 6) : J → ℤ := v j • e d.castSucc - e d.castSucc j • v
  let u (t : T) : ℂ := x t
  let m (d : Fin 6) (t : T) : ℤ := E d t
  have hEzero (d : Fin 6) : E d j = 0 := by
    simp [E, zsmul_eq_mul, mul_comm]
  have hEsum (d : Fin 6) : Fintype.linearCombination ℤ x (E d) = ∑ t, m d t • u t := by
    rw [Fintype.linearCombination_apply]
    calc
      ∑ l : J, E d l • x l = ∑ l ∈ (Finset.univ : Finset J).erase j, E d l • x l := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hEzero, zero_smul, add_zero]
      _ = ∑ t, m d t • u t :=
        (Finset.sum_coe_sort ((Finset.univ : Finset J).erase j) (fun l ↦ E d l • x l)).symm
  have hmem (d : Fin 6) : v j • (2 * ζ ^ (d : ℕ)) - ∑ t, m d t • u t ∈ H := by
    rw [← hEsum]
    dsimp only [E]
    rw [map_sub, map_smul, map_smul]
    have hd := H.zsmul_mem (he d.castSucc) (v j)
    rw [Fin.val_castSucc, smul_sub] at hd
    have hrel := H.zsmul_mem hv (e d.castSucc j)
    convert H.add_mem hd hrel using 1
    abel
  let z (d : Fin 6) : H := ⟨v j • (2 * ζ ^ (d : ℕ)) - ∑ t, m d t • u t, hmem d⟩
  have hscaled : LinearIndependent ℚ (fun d : Fin 6 ↦ v j • (2 * ζ ^ (d : ℕ))) := by
    have hne : (v j : ℂ) * 2 ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hj) (two_ne_zero' ℂ)
    have hli :=
      linearIndependent_seven_zeta_pow.map_injOn (LinearMap.mulLeft ℚ ((v j : ℂ) * 2))
        (mul_right_injective₀ hne).injOn
    change LinearIndependent ℚ (fun d : Fin 6 ↦ ((v j : ℂ) * 2) * ζ ^ (d : ℕ)) at hli
    simpa only [zsmul_eq_mul, mul_assoc] using hli
  have hind : LinearIndependent ℤ (fun d ↦ (z d : ℂ) + ∑ t, m d t • u t) :=
    by simpa [z] using hscaled.restrict_scalars' ℤ
  have hbound := card_le_three_add_card_of_proper_height h hproper u z m hind
  have hT : Fintype.card T ≤ 2 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    omega
  simp only [Fintype.card_fin] at hbound
  omega

private theorem sum_direction_displacements : ∑ d : Fin 7, (2 * ζ ^ (d : ℕ)) = 0 := by
  have hζ : IsPrimitiveRoot ζ 7 := by
    simpa only [FoldedWalk.zeta_eq_exp] using Complex.isPrimitiveRoot_exp 7 (by decide)
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, hζ.geom_sum_eq_zero (by decide), mul_zero]

private def sumSubset {J : Type*} (S : Finset J) : (J → ℤ) →+ ℤ where
  toFun x := ∑ j ∈ S, x j
  map_zero' := Finset.sum_const_zero
  map_add' _ _ := Finset.sum_add_distrib

open Classical in
private theorem sumSubset_coordinate {J : Type*} {M : Type*} (f : J → M)
    (hf : Function.Injective f) (S : Finset J) (b : M) :
    sumSubset S (fun j ↦ if f j = b then 1 else 0) =
      if ∃ j ∈ S, f j = b then 1 else 0 := by
  change (∑ j ∈ S, if f j = b then (1 : ℤ) else 0) = _
  split_ifs with hb
  · obtain ⟨j, hj, he⟩ := hb
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [he]
    · intro l _ hl
      have hne : f l ≠ b := fun h ↦ hl (hf (h.trans he.symm))
      simp [hne]
  · exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun h ↦ hb ⟨j, hj, h⟩

/-- From a cover by at most four proper-height cosets of a walk using all seven directions,
the nonempty subsets of representatives other than the initial one give seven distinct
nonzero direction functions. Each sums to zero over the directions, and its alternating
increments have partial sums in `{0, 1}`. -/
theorem exists_coset_indicator_traces_of_all_directions {a : ℕ → ℂ} {k : ℕ → Fin 7}
    {positive : ℕ → Bool} {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hA : A.card ≤ 4) (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hpositive : ∀ i, positive (i + 1) = !(positive i))
    (hstep : ∀ i, a (i + 1) - a i = (if positive i then (2 : ℂ) else -2) * ζ ^ (k i : ℕ))
    (hsurj : Function.Surjective k) :
    ∃ t : Fin 7 → Fin 7 → ℤ, ∃ u : Fin 7 → ℕ → ℤ,
      Function.Injective t ∧ (∀ b, t b ≠ 0) ∧
      (∀ b d, t b d = -1 ∨ t b d = 0 ∨ t b d = 1) ∧ (∀ b, ∑ d, t b d = 0) ∧
      (∀ b, u b 0 = 0) ∧ (∀ b i, u b i = 0 ∨ u b i = 1) ∧
      ∀ b i, u b (i + 1) = u b i + (if positive i then t b (k i) else -t b (k i)) := by
  classical
  choose b hb hoffset using hcoset
  let B := A.filter fun c ↦ c ∈ range b
  have hBcover (i : ℕ) : ∃ c ∈ B, a i - c ∈ H :=
    ⟨b i, Finset.mem_filter.2 ⟨hb i, mem_range_self i⟩, hoffset i⟩
  let c (i : ℕ) := if positive i then leftCenter else rightCenter
  have hc (i : ℕ) : c i ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    cases hp : positive i <;> simp [c, hp]
  have hswitch (i : ℕ) : c (i + 1) ≠ c i := by
    cases hp : positive i <;> norm_num [c, hpositive i, hp, leftCenter, rightCenter]
  have hdir (i : ℕ) : a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ) := by
    rw [hstep]
    cases hp : positive i <;> norm_num [c, hpositive i, hp, leftCenter, rightCenter]
  have hBcard := four_le_card_dense_coset_cover_of_all_directions h hproper hBcover hc
    hswitch hdir hsurj
  have hBA : B = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hA.trans hBcard)
  have hAcard : A.card = 4 := le_antisymm hA (hBA ▸ hBcard)
  have hused (x : ℂ) (hx : x ∈ A) : ∃ i, b i = x := by
    have hxB : x ∈ B := hBA.symm ▸ hx
    exact ((Finset.mem_filter (p := fun c ↦ c ∈ range b)).1 hxB).2
  let J := ↥(A.erase (b 0))
  have hJ : Fintype.card J = 3 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (hb 0), hAcard]
  let U (j : J) : ℂ := (j : ℂ) - b 0
  let mark (i : ℕ) (j : J) : ℤ := if (j : ℂ) = b i then 1 else 0
  have hmark (i : ℕ) : Fintype.linearCombination ℤ U (mark i) = b i - b 0 := by
    rw [Fintype.linearCombination_apply]
    change ∑ j : J, (if (j : ℂ) = b i then (1 : ℤ) else 0) • ((j : ℂ) - b 0) = _
    by_cases hi : b i = b 0
    · rw [hi, sub_self]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [(Finset.mem_erase.1 j.2).1]
    · let j₀ : J := ⟨b i, Finset.mem_erase.2 ⟨hi, hb i⟩⟩
      rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hj
        have hne : (j : ℂ) ≠ b i := fun he ↦ hj (Subtype.ext he)
        simp [hne]
      · simp
  let f (i : ℕ) : J → ℤ :=
    if positive i then mark (i + 1) - mark i else mark i - mark (i + 1)
  have hf (i : ℕ) : 2 * ζ ^ (k i : ℕ) - Fintype.linearCombination ℤ U (f i) ∈ H := by
    cases hp : positive i with
    | false =>
      have hd : a (i + 1) - a i = -2 * ζ ^ (k i : ℕ) := by simpa [hp] using hstep i
      rw [show f i = mark i - mark (i + 1) by simp [f, hp], map_sub, hmark, hmark]
      convert H.sub_mem (hoffset i) (hoffset (i + 1)) using 1
      linear_combination hd
    | true =>
      have hd : a (i + 1) - a i = 2 * ζ ^ (k i : ℕ) := by simpa [hp] using hstep i
      rw [show f i = mark (i + 1) - mark i by simp [f, hp], map_sub, hmark, hmark]
      convert H.sub_mem (hoffset (i + 1)) (hoffset i) using 1
      linear_combination -hd
  choose occurrence hoccurrence using hsurj
  let e (d : Fin 7) := f (occurrence d)
  have he (d : Fin 7) : 2 * ζ ^ (d : ℕ) - Fintype.linearCombination ℤ U (e d) ∈ H := by
    simpa only [e, hoccurrence d] using hf (occurrence d)
  have hrel {v : J → ℤ} (hv : Fintype.linearCombination ℤ U v ∈ H) : v = 0 :=
    eq_zero_of_direction_coordinates h hproper hJ.le U e he hv
  have hcoords (i : ℕ) : e (k i) = f i := by
    apply sub_eq_zero.mp (hrel ?_)
    rw [map_sub]
    convert H.sub_mem (hf i) (he (k i)) using 1
    abel
  have hsum : ∑ d : Fin 7, e d = 0 := by
    apply hrel
    rw [map_sum]
    have hsum_mem : (∑ d : Fin 7, (2 * ζ ^ (d : ℕ) -
        Fintype.linearCombination ℤ U (e d))) ∈ H := H.sum_mem fun d _ ↦ he d
    rw [Finset.sum_sub_distrib, sum_direction_displacements, zero_sub] at hsum_mem
    exact H.neg_mem_iff.1 hsum_mem
  let S := (Finset.univ : Finset J).powerset.erase ∅
  have hScard : Fintype.card ↥S = 7 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
      Finset.card_powerset, Finset.card_univ, hJ]
    norm_num
  let enum : Fin 7 ≃ ↥S := (Fintype.equivFinOfCardEq hScard).symm
  let t (q d : Fin 7) := sumSubset (enum q).1 (e d)
  let u (q : Fin 7) (i : ℕ) := sumSubset (enum q).1 (mark i)
  have hu (q : Fin 7) (i : ℕ) : u q i =
      if ∃ j ∈ (enum q).1, (j : ℂ) = b i then 1 else 0 :=
    sumSubset_coordinate (fun j : J ↦ (j : ℂ)) Subtype.val_injective (enum q).1 (b i)
  have huAt (q : Fin 7) (j : J) (i : ℕ) (hi : b i = (j : ℂ)) :
      u q i = if j ∈ (enum q).1 then 1 else 0 := by
    rw [hu, hi]
    have hm : (∃ l ∈ (enum q).1, (l : ℂ) = (j : ℂ)) ↔ j ∈ (enum q).1 := by
      constructor
      · rintro ⟨l, hl, he⟩
        rwa [Subtype.ext he] at hl
      · intro hj
        exact ⟨j, hj, rfl⟩
    exact if_congr hm rfl rfl
  have hu0 (q : Fin 7) : u q 0 = 0 := by
    rw [hu]
    refine ite_eq_right ?_
    rintro ⟨j, _, hj⟩
    exact (Finset.mem_erase.1 j.2).1 hj
  have hub (q : Fin 7) (i : ℕ) : u q i = 0 ∨ u q i = 1 := by
    rw [hu]
    split_ifs <;> simp
  have hrec (q : Fin 7) (i : ℕ) :
      u q (i + 1) = u q i + (if positive i then t q (k i) else -t q (k i)) := by
    have ht : t q (k i) = sumSubset (enum q).1 (f i) := by
      change sumSubset (enum q).1 (e (k i)) = _
      rw [hcoords]
    cases hp : positive i <;> simp [ht, f, hp, u]
  refine ⟨t, u, ?_, ?_, ?_, ?_, hu0, hub, hrec⟩
  · intro p q ht
    have htrace (i : ℕ) : u p i = u q i := by
      induction i with
      | zero => rw [hu0, hu0]
      | succ i ih => rw [hrec, hrec, ht, ih]
    apply enum.injective
    apply Subtype.ext
    ext j
    obtain ⟨i, hi⟩ := hused j (Finset.mem_erase.1 j.2).2
    have he := (huAt p j i hi).symm.trans ((htrace i).trans (huAt q j i hi))
    by_cases hp : j ∈ (enum p).1 <;> by_cases hq : j ∈ (enum q).1 <;> simp [hp, hq] at he ⊢
  · intro q ht
    have hz (i : ℕ) : u q i = 0 := by
      induction i with
      | zero => exact hu0 q
      | succ i ih => rw [hrec, ih, ht]; simp
    have hne := (Finset.mem_erase.1 (enum q).2).1
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hne
    obtain ⟨i, hi⟩ := hused j (Finset.mem_erase.1 j.2).2
    have hu1 := huAt q j i hi
    simp [hj, hz i] at hu1
  · intro q d
    have h := hrec q (occurrence d)
    rw [hoccurrence d] at h
    have hb₀ := hub q (occurrence d)
    have hb₁ := hub q (occurrence d + 1)
    cases hp : positive (occurrence d) <;> simp [hp] at h <;> omega
  · intro q
    change ∑ d : Fin 7, sumSubset (enum q).1 (e d) = 0
    rw [← map_sum, hsum, map_zero]

end TDCSG.Seven

end
