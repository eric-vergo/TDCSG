/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Suspension.TorusCover
public import TDCSG.Suspension.ItineraryValidity
import TDCSG.CriticalRadius.Statements
import TDCSG.Suspension.ClockWords

/-!
# Obstruction to extending the section covering to disk actions
-/

@[expose] public section

open scoped Real goldenRatio
open Set Metric

namespace TDCSG.Suspension

open CriticalRadius

noncomputable section

/-- Horizontal coordinate of the projected point in the half-open chart. -/
def project (x : ℝ) : ℝ := Int.fract (-(5 * x))

/-- The actual tenfold disk point at normalized phase `x`. -/
def tenSeed (x : ℝ) : ℂ := tenChord.point (tenChord.phase x)

def tenWord (x : ℝ) : List Letter := tenChord.word (tenChord.phase x)

def tenCost (x : ℝ) : ℝ := Continuation.wordCost 10 (tenWord x) (tenSeed x)

def Descends {Y : Type*} (f : ℝ → Y) : Prop :=
  ∃ g : ℝ → Y, ∀ x ∈ Ico (0 : ℝ) 1, f x = g (project x)

theorem cover_section (x : ℝ) : cover (↑x, 0) = (↑(project x), 0) := by
  have hz (n : ℤ) : (↑(n : ℝ) : Circle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨n, by simp⟩
  refine Prod.ext ?_ rfl
  simp only [cover, project, Int.fract, AddCircle.coe_sub, hz, sub_zero, smul_zero, zero_sub,
    ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat, AddCircle.coe_neg]

theorem project_fifth (i : ℕ) : project (i / 5) = 0 := by
  apply Int.fract_eq_zero_iff.mpr
  exact ⟨-(i : ℤ), by push_cast; ring⟩

@[simp]
theorem project_zero : project 0 = 0 := by simp [project]

theorem project_beta : project beta = alpha := by
  have he : -(5 * beta) = alpha - (↑(2 : ℤ) : ℝ) := by
    push_cast
    linarith [alpha_add_five_beta]
  rw [project, he, Int.fract_sub_intCast, Int.fract_eq_self.mpr]
  exact ⟨alpha_mem_Ioo.1.le, alpha_mem_Ioo.2⟩

private theorem seed_re (x : ℝ) :
    (tenSeed x).re = (2 * x - 1) * (2 * φ - 1) * (-φ / 2) := by
  change (((2 * x - 1) * (2 * φ - 1)) • Five.Cyc.embed Ten.dirU).re = _
  rw [Complex.smul_re, Ten.embed_dirU, Five.re_zeta_sq, smul_eq_mul]

private theorem ratio_lower : 3 / 2 < φ := by
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

private theorem radius_upper : criticalRadius 10 < 8 / 5 := by
  rw [criticalRadius_ten, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 8 / 5)]
  linarith [ratio_lower]

theorem genA_tenSeed_zero : genA 10 (criticalRadius 10) (tenSeed 0) = tenSeed 0 := by
  apply diskRotation_of_notMem
  rw [mem_closedBall, dist_eq_norm, leftCenter, not_le]
  refine radius_upper.trans_le (le_trans ?_ (Complex.re_le_norm _))
  rw [Complex.sub_re, seed_re, Complex.neg_re, Complex.one_re]
  nlinarith [Real.goldenRatio_sq, ratio_lower]

theorem genB_tenSeed_four_fifths :
    genB 10 (criticalRadius 10) (tenSeed (4 / 5)) = tenSeed (4 / 5) := by
  apply diskRotation_of_notMem
  rw [mem_closedBall, dist_comm, dist_eq_norm, rightCenter, not_le]
  refine radius_upper.trans_le (le_trans ?_ (Complex.re_le_norm _))
  rw [Complex.sub_re, seed_re, Complex.one_re]
  nlinarith [Real.goldenRatio_sq, ratio_lower]

theorem tenSeed_beta_mem_orbit :
    tenSeed beta ∈ orbit 10 10 (criticalRadius 10) (criticalRadius 10) (tenSeed 0) := by
  have he := tenChord.applyWord_eq (tenChord.phase_mem (show (0 : ℝ) ∈ Ico 0 1 by simp))
  rw [tenChord.next_phase (by simp), zero_add, tenChord_tau,
    Int.fract_eq_self.mpr ⟨beta_mem_Ioo.1.le, beta_mem_Ioo.2⟩] at he
  unfold tenSeed
  rw [← he]
  exact applyWord_mem_orbit (tenWord 0) (mem_orbit_self _ _ _ _ (tenSeed 0))

/-- Even arbitrary target maps force the two projected phases to have the same image. -/
theorem collapse_of_semiconj {Y : Type*} {F : ℂ → Y} {A B : Y → Y}
    (hA : Function.Semiconj F (genA 10 (criticalRadius 10)) A)
    (hB : Function.Semiconj F (genB 10 (criticalRadius 10)) B)
    (he : F (tenSeed 0) = F (tenSeed (4 / 5))) :
    F (tenSeed beta) = F (tenSeed 0) := by
  let S := {z | F z = F (tenSeed 0)}
  have h₀ : tenSeed 0 ∈ S := rfl
  refine orbit_subset h₀ ?_ ?_ tenSeed_beta_mem_orbit
  · refine mem_preserving_of_mapsTo (by decide : 10 ≠ 0) (iterate_genA_self (by decide) _)
      fun z hz => ?_
    change F (genA _ _ z) = _
    rw [hA z, show F z = F (tenSeed 0) from hz, ← hA, genA_tenSeed_zero]
  · refine mem_preserving_of_mapsTo (by decide : 10 ≠ 0) (iterate_genB_self (by decide) _)
      fun z hz => ?_
    change F (genB _ _ z) = _
    rw [hB z, show F z = F (tenSeed 0) from hz, he, ← hB, genB_tenSeed_four_fifths]

theorem no_full_action_extension :
    ¬ ∃ (F : ℂ → ℂ) (A B : ℂ → ℂ),
      (∀ x ∈ Ico (0 : ℝ) 1, F (tenSeed x) = fiveChord.point (fiveChord.phase (project x))) ∧
      Function.Semiconj F (genA 10 (criticalRadius 10)) A ∧
      Function.Semiconj F (genB 10 (criticalRadius 10)) B := by
  rintro ⟨F, A, B, hF, hA, hB⟩
  have hf : project (4 / 5) = 0 := by simpa using project_fifth 4
  have h₀ := hF 0 (by simp)
  have he := collapse_of_semiconj hA hB (by
    rw [h₀, hF (4 / 5) (by norm_num), hf, project_zero])
  rw [hF beta ⟨beta_mem_Ioo.1.le, beta_mem_Ioo.2⟩, h₀, project_zero, project_beta] at he
  have h := smul_left_injective ℝ fiveChord.dir_ne he
  have ht := mul_right_cancel₀ fiveChord.half_pos.ne' h
  linarith [alpha_mem_Ioo.1]

end

end TDCSG.Suspension
