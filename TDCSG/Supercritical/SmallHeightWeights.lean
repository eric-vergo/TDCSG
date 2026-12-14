/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.HeightBasic
import TDCSG.CriticalRadius.QuarticCosets
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis

/-! # Cyclotomic heights for the two small odd orders -/

@[expose] public section

namespace TDCSG.Supercritical.Height.Small

open Polynomial TDCSG.CriticalRadius

/-- A clockwise root with a signed index. -/
noncomputable def root (n : ℕ) (j : ℤ) : ℂ := Letter.factor n .a ^ j

variable {n : ℕ} [NeZero n]

/-- Reduce a signed index to a position in a weight vector. -/
def index (j : ℤ) : Fin n :=
  ⟨(j % n).toNat, Int.natMod_lt (NeZero.ne n)⟩

lemma index_add (j p : ℤ) : index ((↑(index (n := n) j).val : ℤ) + p) = index (n := n) (j + p) := by
  apply Fin.ext
  change ((((j % n).toNat : ℤ) + p) % n).toNat = ((j + p) % n).toNat
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne n)), Int.emod_add_emod]

lemma root_pow (j : ℤ) : root n j ^ n = 1 := by
  rw [root, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    (isPrimitiveRoot_factor (NeZero.ne n)).pow_eq_one, one_zpow]

lemma root_add (j p : ℤ) : root n (j + p) = root n j * Letter.factor n .a ^ p :=
  zpow_add₀ ((isPrimitiveRoot_factor (NeZero.ne n)).ne_zero (NeZero.ne n)) j p

private lemma root_eq_pow (j : ℤ) : root n j = Letter.factor n .a ^ (index (n := n) j).val := by
  let ω := Letter.factor n .a
  have hω := isPrimitiveRoot_factor (NeZero.ne n)
  let u := Units.mk0 ω (hω.ne_zero (NeZero.ne n))
  have hu : u ^ n = 1 := Units.ext hω.pow_eq_one
  have he := congrArg (fun v : ℂˣ ↦ (v : ℂ)) (zpow_eq_zpow_emod' j hu)
  simp only [Units.val_zpow_eq_zpow_val] at he
  rw [root, ← zpow_natCast, index,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne n))]
  exact he

/-- Periodic weights with vanishing sum on each residue class modulo three. -/
def nineWeights : Fin 9 → ℤ := ![0, 1, -1, 1, -2, 2, -1, 1, -1]

/-- Periodic weights with vanishing sum. -/
def elevenWeights : Fin 11 → ℤ := ![0, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1]

private lemma exists_height_basis {m : ℕ} (hm : n.totient = m) (A : ℕ → ℝ) :
    ∃ F : ℂ →+ ℝ, ∀ j < m, F (Letter.factor n .a ^ j) = A j := by
  let ω := Letter.factor n .a
  have hω := isPrimitiveRoot_factor (NeZero.ne n)
  have hdeg : (minpoly ℚ ω).natDegree = m := by
    rw [← cyclotomic_eq_minpoly_rat hω (NeZero.pos n), natDegree_cyclotomic, hm]
  let v (i : Fin m) := ω ^ i.val
  have hv : LinearIndependent ℚ v := by
    dsimp only [v]
    rw [← hdeg]
    exact linearIndependent_pow ω
  let L := (Finsupp.linearCombination ℚ (fun i : Fin m ↦ A i.val)).comp hv.repr
  obtain ⟨F, hF⟩ := LinearMap.exists_extend L
  refine ⟨F.toAddMonoidHom, fun j hj ↦ ?_⟩
  let i : Fin m := ⟨j, hj⟩
  let x : Submodule.span ℚ (Set.range v) := ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  change F x.val = A i.val
  rw [show F x.val = L x from LinearMap.congr_fun hF x]
  simp [L, hv.repr_eq_single i x rfl]

/-- An additive functional with the order-nine weight vector. -/
lemma exists_nine_height : ∃ F : ℂ →+ ℝ, ∀ j : ℤ, F (root 9 j) = nineWeights (index j) := by
  let ω := Letter.factor 9 .a
  let A (j : ℕ) := (nineWeights ⟨j % 9, Nat.mod_lt _ (by decide)⟩ : ℝ)
  have htot : (9 : ℕ).totient = 6 := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, Nat.totient_prime_pow_succ Nat.prime_three 1]
    decide
  obtain ⟨F, hF⟩ := exists_height_basis htot A
  have hω := isPrimitiveRoot_factor (n := 9) (by decide)
  have hrel : ω ^ 6 + ω ^ 3 + 1 = 0 := by
    have h : (ω ^ 6 + ω ^ 3 + 1) * (ω ^ 3 - 1) = 0 := by
      rw [show (ω ^ 6 + ω ^ 3 + 1) * (ω ^ 3 - 1) = ω ^ 9 - 1 by ring,
        show ω ^ 9 = 1 from hω.pow_eq_one, sub_self]
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr fun he ↦
      (by decide : ¬ 9 ∣ 3) ((hω.pow_eq_one_iff_dvd 3).mp he))
  have hs (j : ℕ) : ω ^ (j + 6) = -(ω ^ j + ω ^ (j + 3)) := by
    rw [pow_add, show ω ^ (j + 3) = ω ^ j * ω ^ 3 from pow_add ..]
    linear_combination ω ^ j * hrel
  have hf (j : ℕ) (hj : j < 9) : F (ω ^ j) = A j := by
    by_cases h : j < 6
    · exact hF j h
    have he : j = j - 6 + 6 := by omega
    calc
      F (ω ^ j) = F (ω ^ (j - 6 + 6)) := by rw [← he]
      _ = -(A (j - 6) + A (j - 6 + 3)) := by
        rw [hs, map_neg, map_add, hF _ (by omega), hF _ (by omega)]
      _ = A j := by
        interval_cases j <;> norm_num [A, nineWeights]
  refine ⟨F, fun j ↦ ?_⟩
  rw [root_eq_pow, hf _ (index j).isLt]
  simp [A, Nat.mod_eq_of_lt (index (n := 9) j).isLt]

/-- An additive functional with the order-eleven weight vector. -/
lemma exists_eleven_height : ∃ F : ℂ →+ ℝ, ∀ j : ℤ, F (root 11 j) = elevenWeights (index j) := by
  let ω := Letter.factor 11 .a
  let A (j : ℕ) := (elevenWeights ⟨j % 11, Nat.mod_lt _ (by decide)⟩ : ℝ)
  have htot : (11 : ℕ).totient = 10 := Nat.totient_prime (by decide)
  obtain ⟨F, hF⟩ := exists_height_basis htot A
  have hω := isPrimitiveRoot_factor (n := 11) (by decide)
  have hrel : ω ^ 10 = -(∑ i ∈ Finset.range 10, ω ^ i) := by
    have h := hω.geom_sum_eq_zero (by decide : 1 < 11)
    rw [show 11 = 10 + 1 by decide, Finset.sum_range_succ] at h
    change (∑ i ∈ Finset.range 10, ω ^ i) + ω ^ 10 = 0 at h
    linear_combination h
  have hlast : F (ω ^ 10) = A 10 := by
    rw [hrel, map_neg, map_sum]
    have hsum : (∑ i ∈ Finset.range 10, F (ω ^ i)) = ∑ i ∈ Finset.range 10, A i :=
      Finset.sum_congr rfl (fun i hi ↦ hF i (Finset.mem_range.mp hi))
    rw [hsum]
    norm_num [Finset.sum_range_succ, A, elevenWeights]
  refine ⟨F, fun j ↦ ?_⟩
  rw [root_eq_pow]
  let i := index (n := 11) j
  change F (ω ^ i.val) = _
  have hi : F (ω ^ i.val) = A i.val := by
    by_cases h : i.val < 10
    · exact hF _ h
    have he : i.val = 10 := by have := i.isLt; omega
    simpa only [he] using hlast
  rw [hi]
  simp [A, i, Nat.mod_eq_of_lt (index (n := 11) j).isLt]

end TDCSG.Supercritical.Height.Small
