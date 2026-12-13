/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetBudgetScaling
public import TDCSG.CriticalRadius.CosetWalk
public import Mathlib.Data.Nat.Totient
import TDCSG.CriticalRadius.CosetBudgetAttainment
import TDCSG.CriticalRadius.CyclotomicSize

/-!
# A quantitative scaling obstruction in the doubled rotation ring

Among the first `2M + 1` states of an injective walk covered by `M` cosets, two states share
a representative and a physical centre. Their distinct pulled-back centres differ by a
nonzero element of the covering subgroup. When that subgroup is contained in the scaled doubled
rotation ring, the complex embeddings of this difference give bounds on the scale.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace TDCSG.CriticalRadius

private theorem cyclotomicSize_of_scaled_double {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k)
    {x : ℂ} (hx : x ∈ Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ)) {B : ℝ}
    (hsize : CyclotomicSize n (2 * B) (2 * ((k : ℂ) * x))) :
    CyclotomicSize n (B / k) x := by
  have hxK : x ∈ cyclotomicField n := by
    have hle : Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ) ≤
        (cyclotomicField n).toSubalgebra.restrictScalars ℤ :=
      Algebra.adjoin_le (singleton_subset_iff.2
        (IntermediateField.subset_adjoin _ _ (mem_singleton _)))
    exact hle hx
  have hfactor : IsIntegral ℤ (Letter.factor n .a) := by
    apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
    rw [(isPrimitiveRoot_factor hn).pow_eq_one]
    exact isIntegral_one
  have hxint : IsIntegral ℤ x := by
    have hle : Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ) ≤ integralClosure ℤ ℂ :=
      Algebra.adjoin_le (singleton_subset_iff.2 hfactor)
    exact hle hx
  let u : cyclotomicField n := ⟨x, hxK⟩
  obtain ⟨v, hv, _, hb⟩ := hsize
  have hvu : v = 2 * ((k : cyclotomicField n) * u) := by
    apply Subtype.ext
    change (v : ℂ) = (cyclotomicField n).val.toRingHom (2 * ((k : cyclotomicField n) * u))
    rw [map_mul, map_mul, map_ofNat, map_natCast]
    exact hv
  refine ⟨u, rfl, (isIntegral_algebraMap_iff (B := ℂ)).1 hxint, fun φ ↦ ?_⟩
  have hbound := hb φ
  rw [hvu, map_mul, map_mul, map_ofNat, map_natCast, norm_mul, norm_mul, norm_ofNat,
    Complex.norm_natCast] at hbound
  rw [le_div_iff₀ (Nat.cast_pos.2 hk)]
  linarith only [hbound]

/-- For an infinite walk in at most `M` cosets of a `k`-fold multiple of a subgroup in the
doubled rotation ring, the scale `k` is at most `2M`. The actual radius improves the bound via
the norm of a nonzero cyclotomic integer from a repeated label. -/
theorem nsmul_le_of_mem_cosetWalkRadii_of_le_twiceRotationRing {n M k : ℕ} (hn : 3 ≤ n)
    (hk : 0 < k) {H : AddSubgroup ℂ} (hH : H ≤ twiceRotationRing n)
    {A : Finset ℂ} (hA : A.card ≤ M) {r : ℝ}
    (hr : r ∈ cosetWalkRadii n A (nsmulCosetSubgroup k H)) :
    k ≤ 2 * M ∧ (k : ℝ) ^ (n.totient / 2) ≤ r * (2 * (M : ℝ)) ^ (n.totient / 2 - 1) := by
  classical
  have hn₀ : n ≠ 0 := by omega
  obtain ⟨p, a, c, l, hinj, hcenter, hactive, hstep, hcover⟩ :=
    exists_injective_walk_of_mem_cosetWalkRadii hn₀ hr
  let C : Finset ℂ := {leftCenter, rightCenter}
  let f (i : Fin (2 * M + 1)) : ↥A × ↥C := ⟨l i, ⟨c i, by simpa [C] using hcenter i⟩⟩
  have hcardC : C.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hninj : ¬ Function.Injective f := by
    intro hf
    have hcard := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] at hcard
    have := hcard.trans ((Nat.mul_le_mul hA hcardC).trans_eq (Nat.mul_comm M 2))
    omega
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hninj
  have hl : (l i : ℂ) = l j := congrArg (fun u : ↥A × ↥C ↦ (u.1 : ℂ)) hij
  have hc : c i = c j := congrArg (fun u : ↥A × ↥C ↦ (u.2 : ℂ)) hij
  have hd₀ : a i - a j ≠ 0 := fun hd ↦
    hne (Fin.ext (hinj (Prod.ext (sub_eq_zero.1 hd) hc)))
  let J := nsmulCosetSubgroup k H
  have hd : a i - a j ∈ J := by
    have h := J.sub_mem (hcover i) (hcover j)
    rwa [← hl, sub_sub_sub_cancel_right] at h
  obtain ⟨z, hz, hzd⟩ := AddSubgroup.mem_map.1 hd
  obtain ⟨x, hx, hzx⟩ := mem_twiceRotationRing_iff.1 (hH hz)
  have hdx : a i - a j = 2 * ((k : ℂ) * x) := by
    calc
      a i - a j = k • z := hzd.symm
      _ = 2 * ((k : ℂ) * x) := by rw [nsmul_eq_mul, hzx]; ring
  have hx₀ : x ≠ 0 := fun he ↦ hd₀ (by simp [hdx, he])
  have hnormd : ‖a i - a j‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    exact (dist_triangle_left _ _ p).trans (by
      simpa only [← two_mul] using add_le_add (hactive i) (hactive j))
  have hnormx : ‖x‖ ≤ r / (k : ℝ) := by
    rw [hdx, norm_mul, norm_mul, norm_ofNat, Complex.norm_natCast] at hnormd
    rw [le_div_iff₀ (Nat.cast_pos.2 hk)]
    linarith only [hnormd]
  have hi : (i : ℕ) ≤ 0 + 2 * M := by have := i.isLt; omega
  have hj : (j : ℕ) ≤ 0 + 2 * M := by have := j.isLt; omega
  have hsize :=
    cyclotomicSize_sub_of_switch hn₀ hcenter hstep (Nat.zero_le _) hi (Nat.zero_le _) hj
  rw [hdx] at hsize
  have hxsize : CyclotomicSize n (2 * (M : ℝ) / (k : ℝ)) x :=
    cyclotomicSize_of_scaled_double hn₀ hk hx (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsize)
  have hsep := hxsize.one_le_mul_pow hn hx₀
  have hnφ : 0 < n.totient / 2 := by
    have hpos := Nat.totient_pos.2 (Nat.pos_of_ne_zero hn₀)
    have hne : n.totient ≠ 1 := fun he ↦ by rcases Nat.totient_eq_one_iff.1 he with h | h <;> omega
    omega
  let e := n.totient / 2 - 1
  have he : e + 1 = n.totient / 2 := by dsimp only [e]; omega
  have hsep' : (k : ℝ) ^ (n.totient / 2) ≤ ‖x‖ * k * (2 * (M : ℝ)) ^ e := by
    have h := mul_le_mul_of_nonneg_right hsep (show 0 ≤ (k : ℝ) ^ e by positivity)
    change 1 * (k : ℝ) ^ e ≤ (‖x‖ * ((2 * (M : ℝ)) / k) ^ e) * (k : ℝ) ^ e at h
    rw [one_mul, mul_assoc, ← mul_pow, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hk.ne')] at h
    rw [← he, pow_succ]
    nlinarith only [h, mul_le_mul_of_nonneg_right h (show 0 ≤ (k : ℝ) by positivity)]
  have hnormK : ‖x‖ * k ≤ r := (le_div_iff₀ (Nat.cast_pos.2 hk)).1 hnormx
  have hnormM : ‖x‖ * k ≤ 2 * (M : ℝ) := (le_div_iff₀ (Nat.cast_pos.2 hk)).1 hxsize.norm_le
  refine ⟨?_, hsep'.trans (mul_le_mul_of_nonneg_right hnormK (by positivity))⟩
  have hm := hsep'.trans (mul_le_mul_of_nonneg_right hnormM (by positivity))
  rw [← pow_succ', he] at hm
  exact_mod_cast (le_of_pow_le_pow_left₀ hnφ.ne' (by positivity) hm : (k : ℝ) ≤ 2 * (M : ℝ))

end TDCSG.CriticalRadius
