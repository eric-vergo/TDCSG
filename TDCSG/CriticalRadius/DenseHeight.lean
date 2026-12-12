/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Proper integer heights on dense complex subgroups

Nonzero kernel vectors and nonzero-height vectors are noncollinear. An additive subgroup
that meets a bounded part of the dense subgroup in infinitely many points must contain
one vector of nonzero height and two noncollinear kernel vectors.
-/

@[expose] public section

open Set

namespace TDCSG.CriticalRadius

/-- A nonzero-height vector and a nonzero kernel vector of a proper integer height on a
dense complex subgroup are noncollinear over `ℝ`. -/
theorem div_im_ne_zero_of_height_ne_zero {H : AddSubgroup ℂ} {h : H →+ ℤ}
    (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {v k : H} (hv : h v ≠ 0) (hk : k ≠ 0) (hk₀ : h k = 0) :
    ((v : ℂ) / (k : ℂ)).im ≠ 0 := by
  intro hcollinear
  have hk' : (k : ℂ) ≠ 0 := fun he ↦ hk (Subtype.ext he)
  have hv' : (h v : ℝ) ≠ 0 := by exact_mod_cast hv
  let F (z : ℂ) := (h v : ℝ) * (z / (k : ℂ)).im
  let S : Set H := {u | |h u| ≤ 0 ∧ ‖(u : ℂ)‖ ≤ 2 * ‖(k : ℂ)‖}
  let T := (fun u : H ↦ ((u : ℂ) / (k : ℂ)).im) '' S
  have hT : T.Finite := (hproper _ _).image _
  obtain ⟨t, ht⟩ := ((Ioo_infinite zero_lt_one).sdiff hT).nonempty
  have hF : Continuous F :=
    continuous_const.mul (Complex.continuous_im.comp (continuous_id.div_const (k : ℂ)))
  have hnonempty : (F ⁻¹' (Ioo 0 1 \ T)).Nonempty := by
    refine ⟨((t / (h v : ℝ) : ℝ) : ℂ) * Complex.I * (k : ℂ), ?_⟩
    change F _ ∈ Ioo 0 1 \ T
    convert ht using 1
    simp [F, hk', Complex.mul_im, hv', mul_div_cancel₀, mul_comm]
  obtain ⟨z, hzH, hz⟩ := hdense.exists_mem_open
    ((isOpen_Ioo.sdiff hT.isClosed).preimage hF) hnonempty
  change F z ∈ Ioo 0 1 \ T at hz
  -- Cancel the height, then subtract a multiple of `k` to reduce the real part of the quotient.
  let z' : H := ⟨z, hzH⟩
  let w : H := h v • z' - h z' • v
  let u : H := w - ⌊((w : ℂ) / (k : ℂ)).re⌋ • k
  have hw : h w = 0 := by simp [w, mul_comm]
  have hu : h u = 0 := by simp [u, hw, hk₀]
  have huratio : (u : ℂ) / (k : ℂ) = (w : ℂ) / (k : ℂ) -
      (⌊((w : ℂ) / (k : ℂ)).re⌋ : ℤ) := by
    simp [u, zsmul_eq_mul, sub_div, hk']
  have hre : ((u : ℂ) / (k : ℂ)).re = Int.fract (((w : ℂ) / (k : ℂ)).re) := by
    simp only [huratio, Complex.sub_re, Complex.intCast_re, Int.fract]
  have him : ((u : ℂ) / (k : ℂ)).im = F z := by
    simp [huratio, w, z', F, Complex.sub_im, zsmul_eq_mul, sub_div, mul_div_assoc,
      Complex.mul_im, hcollinear]
  have hnorm : ‖(u : ℂ) / (k : ℂ)‖ ≤ 2 := by
    calc
      ‖(u : ℂ) / (k : ℂ)‖ ≤ |((u : ℂ) / (k : ℂ)).re| + |((u : ℂ) / (k : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 + 1 := by
        rw [hre, Int.abs_fract, him, abs_of_pos hz.1.1]
        exact add_le_add (Int.fract_lt_one _).le hz.1.2.le
      _ = 2 := by norm_num
  have hnorm' : ‖(u : ℂ)‖ ≤ 2 * ‖(k : ℂ)‖ := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hk')] at hnorm
    exact hnorm
  exact hz.2 ⟨u, ⟨by simp [hu], hnorm'⟩, him⟩

/-- If a disk contains infinitely many points common to an additive subgroup and a dense
subgroup with a proper integer height, their intersection contains a vector of nonzero height
and two noncollinear kernel vectors. -/
theorem exists_height_ne_zero_and_noncollinear_ker_of_infinite {H D : AddSubgroup ℂ}
    {h : H →+ ℤ} (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {R : ℝ} (hinf : {z : H | (z : ℂ) ∈ D ∧ ‖(z : ℂ)‖ ≤ R}.Infinite) :
    ∃ v k l : H, (v : ℂ) ∈ D ∧ (k : ℂ) ∈ D ∧ (l : ℂ) ∈ D ∧
      h v ≠ 0 ∧ h k = 0 ∧ h l = 0 ∧ k ≠ 0 ∧ ((l : ℂ) / (k : ℂ)).im ≠ 0 := by
  have hbounded (C : ℝ) (hb : ∀ z : H, (z : ℂ) ∈ D → ‖(z : ℂ)‖ ≤ R →
      |(h z : ℝ)| ≤ C) : False := by
    obtain ⟨B, hB⟩ := exists_int_ge C
    refine hinf ((hproper B R).subset fun z hz ↦ ⟨?_, hz.2⟩)
    exact_mod_cast (hb z hz.1 hz.2).trans hB
  obtain ⟨v, hvD, hv⟩ : ∃ v : H, (v : ℂ) ∈ D ∧ h v ≠ 0 := by
    by_contra! hV
    exact hbounded 0 fun z hz _ ↦ by simp [hV z hz]
  let w (z : H) := h v • z - h z • v
  have hwD (z : H) (hz : (z : ℂ) ∈ D) : (w z : ℂ) ∈ D :=
    D.sub_mem (D.zsmul_mem hz _) (D.zsmul_mem hvD _)
  have hw₀ (z : H) : h (w z) = 0 := by simp [w, mul_comm]
  obtain ⟨k, hkD, hk, hk₀⟩ : ∃ k : H, (k : ℂ) ∈ D ∧ k ≠ 0 ∧ h k = 0 := by
    by_contra! hK
    have hvnorm : 0 < ‖(v : ℂ)‖ := norm_pos_iff.2 fun he ↦
      hv (by rw [show v = 0 from Subtype.ext he, map_zero])
    refine hbounded (|(h v : ℝ)| * R / ‖(v : ℂ)‖) fun z hz hzR ↦ ?_
    -- If the kernel in `D` is trivial, comparing the two terms of `w z` bounds `h z`.
    have hw : w z = 0 := by
      by_contra hne
      exact hK (w z) (hwD z hz) hne (hw₀ z)
    have he := congrArg (fun u : H ↦ (u : ℂ)) hw
    simp only [w, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, ZeroMemClass.coe_zero,
      sub_eq_zero] at he
    have hn := congrArg (fun u : ℂ ↦ ‖u‖) he.symm
    simp only [norm_zsmul ℝ, Real.norm_eq_abs] at hn
    exact (le_div_iff₀ hvnorm).2 (hn.le.trans (mul_le_mul_of_nonneg_left hzR (abs_nonneg _)))
  have hk' : (k : ℂ) ≠ 0 := fun he ↦ hk (Subtype.ext he)
  have hvim : 0 < |((v : ℂ) / (k : ℂ)).im| :=
    abs_pos.2 (div_im_ne_zero_of_height_ne_zero hdense hproper hv hk hk₀)
  suffices ∃ l : H, (l : ℂ) ∈ D ∧ h l = 0 ∧ ((l : ℂ) / (k : ℂ)).im ≠ 0 by
    obtain ⟨l, hlD, hl₀, hlim⟩ := this
    exact ⟨v, k, l, hvD, hkD, hlD, hv, hk₀, hl₀, hk, hlim⟩
  by_contra! hL
  refine hbounded (|(h v : ℝ)| * (R / ‖(k : ℂ)‖) / |((v : ℂ) / (k : ℂ)).im|)
    fun z hz hzR ↦ ?_
  -- If the kernel in `D` lies on the line of `k`, compare imaginary parts after dividing by `k`.
  have he := hL (w z) (hwD z hz) (hw₀ z)
  have hi : (h v : ℝ) * ((z : ℂ) / (k : ℂ)).im =
      (h z : ℝ) * ((v : ℂ) / (k : ℂ)).im := by
    simpa [w, zsmul_eq_mul, sub_div, mul_div_assoc, Complex.sub_im, Complex.mul_im,
      sub_eq_zero] using he
  have hn : |((z : ℂ) / (k : ℂ)).im| ≤ R / ‖(k : ℂ)‖ := calc
    _ ≤ ‖(z : ℂ) / (k : ℂ)‖ := Complex.abs_im_le_norm _
    _ ≤ _ := by
      rw [norm_div]
      exact div_le_div_of_nonneg_right hzR (norm_nonneg _)
  apply (le_div_iff₀ hvim).2
  rw [← abs_mul, ← hi, abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

/-- No two vectors of a dense complex subgroup with a proper integer height can differ
by an irrational real scalar factor unless both are zero. -/
theorem ne_irrational_smul_of_ne_zero {H : AddSubgroup ℂ} {h : H →+ ℤ}
    (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {x y : H} (hy : y ≠ 0) {α : ℝ} (hα : Irrational α) : (x : ℂ) ≠ α • (y : ℂ) := by
  intro hxy
  have hy' : (y : ℂ) ≠ 0 := fun he ↦ hy (Subtype.ext he)
  let F := (LinearMap.toSpanSingleton ℝ ℂ (y : ℂ)).toAddMonoidHom
  let G := H.comap F
  have hαG : α ∈ G := by
    change α • (y : ℂ) ∈ H
    rw [← hxy]
    exact x.2
  have h₁G : 1 ∈ G := by
    change (1 : ℝ) • (y : ℂ) ∈ H
    simpa only [one_smul] using y.2
  have hdG : Dense (G : Set ℝ) := by
    have hd : Dense (AddSubgroup.closure {α, (1 : ℝ)} : Set ℝ) :=
      dense_addSubgroupClosure_pair_iff.2 (by simpa only [div_one] using hα)
    exact hd.mono ((AddSubgroup.closure_le G).2 (pair_subset_iff.2 ⟨hαG, h₁G⟩))
  let S : Set G := {t | (t : ℝ) ∈ Ioo 0 1}
  have hS : S.Infinite := by
    intro hfin
    let T := (Subtype.val : G → ℝ) '' S
    have hT : T.Finite := hfin.image _
    obtain ⟨t, htG, ht⟩ := hdG.exists_mem_open (isOpen_Ioo.sdiff hT.isClosed)
      ((Ioo_infinite zero_lt_one).sdiff hT).nonempty
    exact ht.2 ⟨⟨t, htG⟩, ht.1, rfl⟩
  let f (t : G) : H := ⟨F (t : ℝ), t.2⟩
  have hf : Function.Injective f := fun t s he ↦
    Subtype.ext (smul_left_injective ℝ hy' (congrArg (fun z : H ↦ (z : ℂ)) he))
  have hinf : {z : H | (z : ℂ) ∈ F.range ∧ ‖(z : ℂ)‖ ≤ ‖(y : ℂ)‖}.Infinite := by
    refine (hS.image hf.injOn).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨t, rfl⟩, ?_⟩
    change ‖(t : ℝ) • (y : ℂ)‖ ≤ ‖(y : ℂ)‖
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  obtain ⟨_, k, l, _, hkD, hlD, _, _, _, _, him⟩ :=
    exists_height_ne_zero_and_noncollinear_ker_of_infinite hdense hproper hinf
  obtain ⟨s, hs⟩ := hkD
  obtain ⟨t, ht⟩ := hlD
  apply him
  rw [← hs, ← ht]
  change ((t • (y : ℂ)) / (s • (y : ℂ))).im = 0
  rw [Complex.real_smul, Complex.real_smul, mul_div_mul_right _ _ hy', ← Complex.ofReal_div,
    Complex.ofReal_im]

end TDCSG.CriticalRadius
