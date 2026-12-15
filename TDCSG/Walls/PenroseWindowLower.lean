/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenDescentPenrose
public import TDCSG.Continuation.RadiusPatch
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# An irrational rotation from three full translation lenses

The steps ζ, ζ⁴ and −1 simulate a rotation on a real interval of length φ.
Even the intermediate points fit inside the disk of radius half the fivefold
critical radius. A larger test disk forces a radius margin at the anchor.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius TDCSG.Continuation TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio

namespace TDCSG.Walls.FiniteCut

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {r B b : ℝ} {c h d : ℂ}

/-- One word giving the indicated translation wherever both endpoints fit in the
scaled disk. The two norm tests use unscaled coordinates. -/
def FullLens (r B : ℝ) (c h d : ℂ) : Prop :=
  ∃ w, (∀ z, globalWord 5 w z = z + h * d) ∧
    ∀ p : ℂ, ‖p‖ ≤ B → ‖p + d‖ ≤ B →
      WordValid 5 r w (c + h * p) (c + h * p)

/-- The ten directed side tests from the transport condition, at one fixed scale. -/
def PenroseWindow (r B : ℝ) (c h : ℂ) : Prop :=
  ∀ (i : Fin 5) (f : Bool), FullLens r B c h (if f then dir i else -dir i)

/-- Restricting the lens preserves the same word at a smaller activation radius. -/
theorem FullLens.shrink (hl : FullLens r B c h d) (hh : h ≠ 0) (hb : b ≤ B) :
    FullLens (r - (B - b) * ‖h‖) b c h d := by
  rcases hb.eq_or_lt with rfl | hb
  · simpa using hl
  obtain ⟨w, hg, hw⟩ := hl
  have hp := norm_pos_iff.mpr hh
  refine ⟨w, hg, fun p h₁ h₂ ↦
    (wordValid_ball_iff (mul_pos (sub_pos.mpr hb) hp)).mp fun y hy ↦ ?_⟩
  let t := (y - (c + h * p)) / h
  have ht : ‖t‖ < B - b := by
    rw [mem_ball, dist_eq_norm] at hy
    rwa [show t = _ from rfl, norm_div, div_lt_iff₀ hp]
  have he : y = c + h * (p + t) := by
    rw [mul_add, show h * t = _ from mul_div_cancel₀ _ hh]
    abel
  rw [he]
  apply hw
  · exact (norm_add_le p t).trans (by linarith)
  · rw [add_right_comm]
    exact (norm_add_le (p + d) t).trans (by linarith)

/-- The word is an actual disk path at any valid source of the lens. -/
theorem FullLens.step (hl : FullLens r B c h d) {p : ℂ}
    (hp : ‖p‖ ≤ B) (hd : ‖p + d‖ ≤ B) (hm : c + h * p ∈ orbit 5 5 r r c) :
    c + h * (p + d) ∈ orbit 5 5 r r c := by
  obtain ⟨w, hg, hw⟩ := hl
  rw [mul_add, ← add_assoc, ← hg, ← IntervalWalk.applyWord_eq_globalWord_of_valid (hw p hp hd)]
  exact applyWord_mem_orbit w hm

private theorem real_point {t : ℝ} (ht : t ∈ Ico (-(φ / 2)) (φ / 2)) :
    ‖(t : ℂ)‖ ≤ R / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, criticalRadius_five]
  refine (abs_le.mpr ⟨ht.1, ht.2.le⟩).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact Real.le_sqrt_of_sq_le (by linarith [Real.goldenRatio_sq])

private theorem intermediate_point {t : ℝ} (ht : t ∈ Icc (-(φ / 2)) (1 - φ / 2)) :
    ‖(t : ℂ) + zeta‖ ≤ R / 2 := by
  have hn : 0 ≤ R := by rw [criticalRadius_five]; positivity
  have hsq : R ^ 2 = 3 + φ := by rw [criticalRadius_five, Real.sq_sqrt (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, norm_zeta, Complex.re_ofReal_mul, Complex.conj_re, re_zeta]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2), Real.goldenRatio_sq]

/-- A single scale and three directions suffice for an infinite orbit at the centre.
The step is addition of φ − 1 modulo φ, starting at zero. -/
theorem infinite_orbit_of_three_lenses (hh : h ≠ 0)
    (h₁ : FullLens r (R / 2) c h zeta) (h₂ : FullLens r (R / 2) c h (zeta ^ 4))
    (h₃ : FullLens r (R / 2) c h (-1)) : (orbit 5 5 r r c).Infinite := by
  have visit (k : ℕ) : ∃ t : ℝ, ∃ m : ℤ, t ∈ Ico (-(φ / 2)) (φ / 2) ∧
      t = m * φ - k ∧ c + h * t ∈ orbit 5 5 r r c := by
    induction k with
    | zero =>
      exact ⟨0, 0, ⟨by linarith [Real.goldenRatio_pos], by positivity⟩, by simp,
        by simp [mem_orbit_self]⟩
    | succ k ih =>
      obtain ⟨t, m, ht, he, hm⟩ := ih
      rcases lt_or_ge t (1 - φ / 2) with hl | hl
      · have hu : t + (φ - 1) ∈ Ico (-(φ / 2)) (φ / 2) :=
          ⟨by linarith [ht.1, Real.one_lt_goldenRatio], by linarith⟩
        refine ⟨_, m + 1, hu, by rw [he]; push_cast; ring, ?_⟩
        have hm' := intermediate_point ⟨ht.1, hl.le⟩
        have e : ((t + (φ - 1) : ℝ) : ℂ) = t + zeta + zeta ^ 4 := by
          rw [add_assoc, zeta_add_zeta_pow_four]
          push_cast
          rfl
        rw [e]
        exact h₂.step hm' (e ▸ real_point hu) (h₁.step (real_point ht) hm' hm)
      · have hu : t - 1 ∈ Ico (-(φ / 2)) (φ / 2) := ⟨by linarith, by linarith [ht.2]⟩
        refine ⟨_, m, hu, by rw [he]; push_cast; ring, ?_⟩
        have hn := real_point hu
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_eq_add_neg] at hn ⊢
        exact h₃.step (real_point ht) hn hm
  choose t m _ he hm using visit
  refine infinite_of_injective_forall_mem (f := fun k ↦ c + h * t k) ?_ hm
  intro k l hkl
  have ht := Complex.ofReal_injective (mul_left_cancel₀ hh (add_left_cancel hkl))
  rw [he k, he l] at ht
  by_cases e : m k = m l
  · rw [e] at ht
    exact_mod_cast sub_right_injective ht
  apply False.elim
  apply Real.goldenRatio_irrational.ne_rational ((k : ℤ) - l) (m k - m l)
  have hd : (m k : ℝ) - m l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e)
  push_cast
  rw [eq_div_iff hd]
  linear_combination ht

/-- The extra width of three full lenses is a lower bound on the activation
margin over the seed threshold at their common anchor. -/
theorem seedThreshold_add_le_of_three_lenses (hB : R / 2 ≤ B) (hh : h ≠ 0)
    (h₁ : FullLens r B c h zeta) (h₂ : FullLens r B c h (zeta ^ 4))
    (h₃ : FullLens r B c h (-1)) : T c + (B - R / 2) * ‖h‖ ≤ r := by
  have hi := infinite_orbit_of_three_lenses hh (h₁.shrink hh hB) (h₂.shrink hh hB)
    (h₃.shrink hh hB)
  exact le_sub_iff_add_le.mp ((infinite_orbit_iff_seedThreshold_le
    ⟨_, infinite_GG_of_infinite_orbit hi⟩).mp hi)

/-- Necessary activation radius for all ten directed words. -/
theorem PenroseWindow.seedThreshold_add_le (hw : PenroseWindow r B c h) (hB : R / 2 ≤ B)
    (hh : h ≠ 0) : T c + (B - R / 2) * ‖h‖ ≤ r := by
  apply seedThreshold_add_le_of_three_lenses hB hh
  · simpa [dir] using hw 1 true
  · simpa [dir] using hw 4 true
  · simpa [dir] using hw 0 false

end TDCSG.Walls.FiniteCut
