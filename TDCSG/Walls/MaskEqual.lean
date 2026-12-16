/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskEqualSharp
import TDCSG.Walls.MaskPowerLower
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Three translations with equal tap moduli

The cubic identity for three commuting variables gives a positive walk on
absolute values. Its steps vanish exactly at the midpoints of the other taps.
-/

namespace TDCSG.Walls.MaskEqual

open Finset

private theorem norm_three (x y z : ℂ) : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
  (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)

private theorem cubic {a b d u v w : ℂ} (hv : ‖v‖ = ‖u‖) (hw : ‖w‖ = ‖u‖)
    (hu : 0 < ‖u‖) {c : ℂ → ℂ} {ε : ℝ}
    (he : ∀ z, ‖u * c (z - a) + v * c (z - b) + w * c (z - d)‖ ≤ ε) (x : ℂ) :
    3 * ‖c x‖ ≤ 6 * (ε / ‖u‖) + ‖c (x + (b + d - 2 * a))‖ +
      ‖c (x + (a + d - 2 * b))‖ + ‖c (x + (a + b - 2 * d))‖ := by
  let R (z : ℂ) := u * c (z - a) + v * c (z - b) + w * c (z - d)
  let z := x + a + b + d
  let P := u ^ 2 * R (z - a - a) + v ^ 2 * R (z - b - b) + w ^ 2 * R (z - d - d)
  let Q := u * v * R (z - a - b) + u * w * R (z - a - d) + v * w * R (z - b - d)
  have hP : ‖P‖ ≤ 3 * (‖u‖ ^ 2 * ε) := by
    refine (norm_three ..).trans ?_
    simp only [norm_mul, norm_pow, hv, hw]
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
    unfold R
    gcongr <;> exact he _
  have hQ : ‖Q‖ ≤ 3 * (‖u‖ ^ 2 * ε) := by
    refine (norm_three ..).trans ?_
    simp only [norm_mul, hv, hw, ← sq]
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
    unfold R
    gcongr <;> exact he _
  have h : 3 * u * v * w * c (z - a - b - d) =
      (u ^ 3 * c (z - a - a - a) + v ^ 3 * c (z - b - b - b) +
        w ^ 3 * c (z - d - d - d)) - (P - Q) := by
    simp only [P, Q, R, sub_right_comm]
    ring
  rw [show z - a - b - d = x by unfold z; ring,
    show z - a - a - a = x + (b + d - 2 * a) by unfold z; ring,
    show z - b - b - b = x + (a + d - 2 * b) by unfold z; ring,
    show z - d - d - d = x + (a + b - 2 * d) by unfold z; ring] at h
  have h' := (congrArg norm h).trans_le ((norm_sub_le ..).trans
    (add_le_add (norm_three ..) ((norm_sub_le ..).trans (add_le_add hP hQ))))
  simp only [norm_mul, norm_pow, hv, hw, show ‖(3 : ℂ)‖ = 3 by norm_num] at h'
  apply le_of_mul_le_mul_left _ (pow_pos hu 3)
  rw [mul_add, mul_add, mul_add, show ‖u‖ ^ 3 * (6 * (ε / ‖u‖)) =
    6 * (‖u‖ ^ 2 * ε) by field_simp]
  linarith only [h']

private theorem three_step {A B D : ℂ} {c : ℂ → ℂ} {M δ : ℝ} (hc : Summable c)
    (hm : (∑' z, ‖c z‖) ≤ M) (hd : 0 ≤ δ)
    (h : ∀ z, 3 * ‖c z‖ ≤ 6 * δ + ‖c (z + A)‖ + ‖c (z + B)‖ + ‖c (z + D)‖)
    (hAB : A = 0 → B ≠ 0) (hAD : A = 0 → D ≠ 0) (hBD : B = 0 → D ≠ 0)
    (x : ℂ) :
    ‖c x‖ ^ 3 ≤ (if A ≠ 0 ∧ B ≠ 0 ∧ D ≠ 0 then 2 * δ else 3 * δ) * M ^ 2 := by
  refine pair_transfer hc.norm (fun _ ↦ norm_nonneg _) hm (by split <;> positivity) ?_ x
  intro S T
  let G (U : Finset ℂ) (a : ℂ) := ∑ z ∈ U, ‖c (z + a)‖
  let F (a : ℂ) := G S a + G T a
  obtain ⟨a, ha, hmax⟩ := exists_max_image (insert 1 (({A, B, D} : Finset ℂ).erase 0))
    F (insert_nonempty ..)
  have ha0 : a ≠ 0 := (mem_insert.mp ha).elim (fun he ↦ he ▸ one_ne_zero) ne_of_mem_erase
  refine ⟨a, ha0, ?_⟩
  have hA (hn : A ≠ 0) : F A ≤ F a := hmax A (by simp [hn])
  have hB (hn : B ≠ 0) : F B ≤ F a := hmax B (by simp [hn])
  have hD (hn : D ≠ 0) : F D ≤ F a := hmax D (by simp [hn])
  have hsum (U : Finset ℂ) : 3 * (∑ z ∈ U, ‖c z‖) ≤
      U.card * (6 * δ) + G U A + G U B + G U D := by
    have hu := sum_le_sum (s := U) (fun z _ ↦ h z)
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hu
    exact hu
  have hzero : F 0 = (∑ z ∈ S, ‖c z‖) + ∑ z ∈ T, ‖c z‖ := by simp [F, G]
  have hS : 3 * F 0 ≤ (S.card + (T.card : ℝ)) * (6 * δ) + F A + F B + F D := by
    rw [hzero]
    unfold F
    linarith only [hsum S, hsum T]
  rw [← hzero, add_assoc]
  change _ ≤ _ + F a
  by_cases h₁ : A = 0
  · rw [ite_eq_right (fun h ↦ h.1 h₁)]
    rw [h₁] at hS
    linarith only [hS, hB (hAB h₁), hD (hAD h₁)]
  by_cases h₂ : B = 0
  · rw [ite_eq_right (fun h ↦ h.2.1 h₂)]
    rw [h₂] at hS
    linarith only [hS, hA h₁, hD (hBD h₂)]
  by_cases h₃ : D = 0
  · rw [ite_eq_right (fun h ↦ h.2.2 h₃)]
    rw [h₃] at hS
    linarith only [hS, hA h₁, hB h₂]
  rw [ite_eq_left ⟨h₁, h₂, h₃⟩]
  linarith only [hS, hA h₁, hB h₂, hD h₃]

private theorem equal_aux {a b d u v w : ℂ} (hab : a ≠ b)
    (hv : ‖v‖ = ‖u‖) (hw : ‖w‖ = ‖u‖)
    {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖u * c (z - a) + v * c (z - b) + w * c (z - d)‖ ≤ ε) (x : ℂ) :
    ‖u‖ * ‖c x‖ ^ 3 ≤
      (if b + d ≠ 2 * a ∧ a + d ≠ 2 * b ∧ a + b ≠ 2 * d then 2 else 3) *
        ε * M ^ 2 := by
  have hε := (norm_nonneg _).trans (he x)
  by_cases h : u = 0
  · rw [h, norm_zero, zero_mul]
    split <;> positivity
  have hu := norm_pos_iff.mpr h
  have h' := three_step hc hm (by positivity) (cubic hv hw hu he)
    (fun h₁ h₂ ↦ hab (by linear_combination (h₂ - h₁) / 3))
    (fun h₁ h₂ ↦ hab (by linear_combination -(2 * h₁ + h₂) / 3))
    (fun h₁ h₂ ↦ hab (by linear_combination (2 * h₁ + h₂) / 3)) x
  refine (mul_le_mul_of_nonneg_left h' hu.le).trans_eq ?_
  simp only [ne_eq, sub_eq_zero]
  split <;> field_simp

/-- Equal moduli give a cubic estimate for any three placements, provided
at least the first two differ. The phases are arbitrary. -/
public theorem equal {a b d u v w : ℂ} (hab : a ≠ b)
    (hv : ‖v‖ = ‖u‖) (hw : ‖w‖ = ‖u‖)
    {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖u * c (z - a) + v * c (z - b) + w * c (z - d)‖ ≤ ε) (x : ℂ) :
    ‖u‖ * ‖c x‖ ^ 3 ≤ 3 * ε * M ^ 2 := by
  have hε := (norm_nonneg _).trans (he x)
  refine (equal_aux hab hv hw hc hm he x).trans ?_
  gcongr
  split <;> norm_num

/-- If none of the three positions is a midpoint, all three cubic shifts
contribute to the transfer. -/
public theorem off_progression {a b d u v w : ℂ} (hab : a ≠ b)
    (ha : b + d ≠ 2 * a) (hb : a + d ≠ 2 * b) (hd : a + b ≠ 2 * d)
    (hv : ‖v‖ = ‖u‖) (hw : ‖w‖ = ‖u‖)
    {c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (he : ∀ z, ‖u * c (z - a) + v * c (z - b) + w * c (z - d)‖ ≤ ε) (x : ℂ) :
    ‖u‖ * ‖c x‖ ^ 3 ≤ 2 * ε * M ^ 2 := by
  simpa only [ite_eq_left (And.intro ha (And.intro hb hd))] using equal_aux hab hv hw hc hm he x

/-- The cubic estimate for any selected tap of an equal-modulus three-point mask. -/
public theorem equal_bound {a b d : ℂ} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    {w c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (hv : ‖w b‖ = ‖w a‖) (hw : ‖w d‖ = ‖w a‖)
    (he : ∀ z, ‖MaskPower.mask {a, b, d} w c z‖ ≤ ε)
    {t : ℂ} (ht : t ∈ ({a, b, d} : Finset ℂ)) (x : ℂ) :
    ‖w t‖ * ‖c x‖ ^ 3 ≤ 3 * ε * M ^ 2 := by
  have ht' : ‖w t‖ = ‖w a‖ := by
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · rfl
    · exact hv
    · exact hw
  rw [ht']
  refine equal hab hv hw hc hm (d := d) (fun z ↦ ?_) x
  have ha : a ∉ ({b, d} : Finset ℂ) := by simp [hab, had]
  simpa only [MaskPower.mask, sum_insert ha, sum_pair hbd, add_assoc] using he z

/-- No uniform linear bound holds, even with one fixed equal-modulus mask
at positions 0, 1 and 3. -/
public theorem equal_lower :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ 1 + ω + ω ^ 2 = 0 ∧
      ∀ K : ℝ, 0 < K → ∃ (c : ℂ → ℂ) (ε : ℝ), (Function.support c).Finite ∧ Summable c ∧
        (∑' z, ‖c z‖) ≤ 1 ∧ (∀ z, ‖c z + ω * c (z - 1) + ω ^ 2 * c (z - 3)‖ ≤ ε) ∧
        K * ε < ‖c 0‖ := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ))
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hn := hω.norm'_eq_one (by decide)
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    simpa [sum_range_succ] using hω.geom_sum_eq_zero (by decide)
  refine ⟨ω, hn, hsum, ?_⟩
  intro K hK
  obtain ⟨c, ε, hfin, hc, hm, he, hl⟩ :=
    MaskPower.lower (p := 1) (n := 1) le_rfl (show 0 < K * 3 by positivity)
  refine ⟨c, 3 * ε, hfin, hc, hm, ?_, by simpa only [mul_assoc, pow_one] using hl⟩
  have h (z : ℂ) : ‖c z - c (z - 1)‖ ≤ ε := by
    have ht : MaskPower.taps 1 = ({0, 1} : Finset ℂ) := by
      rw [MaskPower.taps, show range (1 + 1) = ({0, 1} : Finset ℕ) by decide]
      simp
    simpa [ht, MaskPower.mask, MaskPower.weight, sub_eq_add_neg] using he z
  intro z
  have hi : c z + ω * c (z - 1) + ω ^ 2 * c (z - 3) =
      (c z - c (z - 1)) - ω ^ 2 * ((c (z - 1) - c (z - 2)) + (c (z - 2) - c (z - 3))) :=
    by linear_combination c (z - 1) * hsum
  rw [hi]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, norm_pow, hn, one_pow, one_mul]
  have h₁ := h (z - 1)
  have h₂ := h (z - 2)
  rw [show z - 1 - 1 = z - 2 by ring] at h₁
  rw [show z - 2 - 1 = z - 3 by ring] at h₂
  exact (add_le_add (h z) ((norm_add_le ..).trans (add_le_add h₁ h₂))).trans_eq (by ring)

end TDCSG.Walls.MaskEqual
