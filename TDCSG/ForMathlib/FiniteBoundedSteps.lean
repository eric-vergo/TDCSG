/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.UnitInterval

/-!
# Bounded paths with finitely many displacements

Rounding the coordinates along a segment gives a path of individual displacements
whose deviation from the segment is bounded by the sum of the displacement norms.
-/

@[expose] public section

namespace TDCSG

open Set
open scoped BigOperators unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An integer sum of a finite family of displacements lies in `P` if `P` contains zero and
each displacement preserves membership between points of norm at most the norm of the target
sum plus the sum of the displacement norms. -/
theorem sum_zsmul_mem_of_bounded_steps {ι : Type*} [Fintype ι] {P : Set E}
    (v : ι → E) (c : ι → ℤ) (hzero : 0 ∈ P)
    (hstep : ∀ i z, ‖z‖ ≤ ‖∑ j, c j • v j‖ + ∑ j, ‖v j‖ →
      ‖z + v i‖ ≤ ‖∑ j, c j • v j‖ + ∑ j, ‖v j‖ → (z ∈ P ↔ z + v i ∈ P)) :
    (∑ i, c i • v i) ∈ P := by
  classical
  let F (d : ι → ℤ) : E := ∑ i, d i • v i
  let Close (t : I) (d : ι → ℤ) : Prop := ∀ i, |(d i : ℝ) - (t : ℝ) * c i| < 1
  let R := ‖F c‖ + ∑ i, ‖v i‖
  have hbound {t : I} {d : ι → ℤ} (ht : Close t d) : ‖F d‖ ≤ R := by
    have heq : F d - (t : ℝ) • F c = ∑ i, ((d i : ℝ) - (t : ℝ) * c i) • v i := by
      simp only [F, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, mul_smul,
        Int.cast_smul_eq_zsmul]
    have herr : ‖F d - (t : ℝ) • F c‖ ≤ ∑ i, ‖v i‖ := by
      rw [heq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (ht i).le
    have htF : ‖(t : ℝ) • F c‖ ≤ ‖F c‖ := by
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    calc
      ‖F d‖ = ‖(t : ℝ) • F c + (F d - (t : ℝ) • F c)‖ := by
        rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add htF herr)
  have hone {t : I} {d e : ι → ℤ} (hd : Close t d) (he : Close t e) (i : ι)
      (hagree : ∀ j ≠ i, d j = e j) : F d ∈ P ↔ F e ∈ P := by
    have hde : (d i : ℝ) < (e i : ℝ) + 2 := by
      linarith [(abs_lt.mp (hd i)).2, (abs_lt.mp (he i)).1]
    have hed : (e i : ℝ) < (d i : ℝ) + 2 := by
      linarith [(abs_lt.mp (he i)).2, (abs_lt.mp (hd i)).1]
    have hde' : d i < e i + 2 := by exact_mod_cast hde
    have hed' : e i < d i + 2 := by exact_mod_cast hed
    have hsum : (∑ j ∈ Finset.univ.erase i, d j • v j) =
        ∑ j ∈ Finset.univ.erase i, e j • v j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hagree j (Finset.mem_erase.1 hj).1]
    let z := ∑ j ∈ Finset.univ.erase i, d j • v j
    have hdF : F d = z + d i • v i :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    have heF : F e = z + e i • v i := by
      dsimp [F, z]
      rw [hsum, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rcases (show d i = e i ∨ e i = d i + 1 ∨ d i = e i + 1 by omega) with h | h | h
    · rw [hdF, heF, h]
    · have heq : F d + v i = F e := by
        rw [hdF, heF, h, add_zsmul, one_zsmul, add_assoc]
      simpa only [heq] using hstep i _ (hbound hd) (heq.symm ▸ hbound he)
    · have heq : F e + v i = F d := by
        rw [hdF, heF, h, add_zsmul, one_zsmul, add_assoc]
      simpa only [heq] using (hstep i _ (hbound he) (heq.symm ▸ hbound hd)).symm
  have hmem {t : I} {d e : ι → ℤ} (hd : Close t d) (he : Close t e) :
      F d ∈ P ↔ F e ∈ P := by
    let mix (S : Finset ι) (i : ι) := if i ∈ S then e i else d i
    have hmix (S : Finset ι) : Close t (mix S) := by
      intro i
      by_cases hi : i ∈ S
      · simpa [mix, hi] using he i
      · simpa [mix, hi] using hd i
    have hmem_mix (S : Finset ι) : F d ∈ P ↔ F (mix S) ∈ P := by
      induction S using Finset.induction_on with
      | empty => simp [mix]
      | insert i S hi ih =>
        refine ih.trans (hone (hmix S) (hmix (insert i S)) i fun j hj ↦ ?_)
        simp [mix, hj]
    simpa [mix] using hmem_mix Finset.univ
  have hopen (d : ι → ℤ) : IsOpen {t : I | Close t d} := by
    have heq : {t : I | Close t d} = ⋂ i, {t : I | |(d i : ℝ) - (t : ℝ) * c i| < 1} := by
      ext t
      simp [Close]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_const.sub (continuous_subtype_val.mul continuous_const)).abs
        continuous_const
  let U : Set I := {t | ∃ d : ι → ℤ, Close t d ∧ F d ∈ P}
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨d, hd, hm⟩
    exact Filter.mem_of_superset ((hopen d).mem_nhds hd) (fun _ ht ↦ ⟨d, ht, hm⟩)
  have hUcompl : IsOpen Uᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro t ht
    let d (i : ι) := ⌊(t : ℝ) * c i⌋
    have hd : Close t d := by
      intro i
      dsimp [d]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact Int.fract_lt_one _
    apply Filter.mem_of_superset ((hopen d).mem_nhds hd)
    rintro s hs ⟨e, he, hm⟩
    exact ht ⟨d, hd, (hmem hs he).mpr hm⟩
  have hUzero : (0 : I) ∈ U := ⟨fun _ ↦ 0, by simp [Close], by simpa [F] using hzero⟩
  have hUuniv : U = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hUcompl, hU⟩ ⟨0, hUzero⟩
  obtain ⟨d, hd, hm⟩ : (1 : I) ∈ U := hUuniv.symm ▸ mem_univ _
  have hc : Close 1 c := by simp [Close]
  exact (hmem hc hd).mpr hm

end TDCSG

end
