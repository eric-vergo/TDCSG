/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.GaussianThreshold
public import TDCSG.Tensor.GaussianPolar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Gaussian averages of logarithmic cut ranks

Changing the orientation exchanges the sides except at finitely many
thresholds. Radial scaling acts by substitution on the threshold integral.
-/

@[expose] public section

open MeasureTheory Real

namespace TDCSG.Tensor

noncomputable section

variable {F R : Type*} [Fintype F] [Field R] {D : F → Type*} [∀ x, Fintype (D x)]
  (z : F → ℂ) (T : (∀ x, D x) → R)

theorem continuous_integral_logRank :
    Continuous (fun t ↦ ∫ h, logRank T (above z t h)) :=
  (continuous_threshold T).comp (show Continuous (fun t x ↦ proj t (z x)) by
    unfold proj
    fun_prop)

theorem periodic_integral_logRank :
    Function.Periodic (fun t ↦ ∫ h, logRank T (above z t h)) π := by
  intro t
  have hneg := Measure.integral_comp_div (fun h ↦ logRank T (above z (t + π) h)) (-1)
  simp only [div_neg, div_one, abs_neg, abs_one, one_smul] at hneg
  refine hneg.symm.trans (integral_congr_ae ?_)
  have hn : ∀ᵐ h : ℝ, ∀ x, h ≠ proj t (z x) :=
    ae_all_iff.mpr fun x ↦ volume.ae_ne _
  filter_upwards [hn] with h hh
  have he : above z (t + π) (-h) = (above z t h)ᶜ := by
    ext x
    have hx := hh x
    simp only [above, Set.mem_ofPred_eq, Set.mem_compl_iff, proj, sin_add_pi, cos_add_pi] at *
    grind
  exact (congrArg (logRank T) he).trans (logRank_compl T _)

private theorem radial_logRank (r : ℝ) (hr : 0 < r) (t : ℝ) :
    (∫ h, logRank T (gaussianAbove z (Complex.polarCoord.symm (r, t)) h)) =
      r * ∫ h, logRank T (above z t h) := by
  have he (h : ℝ) : gaussianAbove z (Complex.polarCoord.symm (r, t)) h = above z t (h / r) := by
    ext x
    simp [gaussianAbove, above, proj, div_lt_iff₀ hr, -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring_nf
  simp_rw [he]
  simpa only [abs_of_pos hr, smul_eq_mul] using
    Measure.integral_comp_div (fun h ↦ logRank T (above z t h)) r

/-- Both integrals exist and the Gaussian average equals the angular value
for every finite tensor. -/
theorem gaussian_formula : GaussianFormula z T :=
  ⟨fun g ↦ integrable_threshold T (fun x ↦ (z x).re * g.re + (z x).im * g.im),
    gaussian_integrable (radial_logRank z T) (continuous_integral_logRank z T)
      (periodic_integral_logRank z T),
    gaussian_polar (radial_logRank z T) (continuous_integral_logRank z T)
      (periodic_integral_logRank z T)⟩

theorem gaussianCut_eq_cutValue : gaussianCut z T = cutValue z T :=
  (gaussian_formula z T).2.2

/-- Each shared label contributes the mean width of its sites times the
binary logarithm of its alphabet size. -/
theorem gaussianCut_shared {I : Type*} [Fintype I] (R : Type*) [Field R] (p : F → I)
    (L : I → Type*) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)] :
    gaussianCut z (shared R p L) = ∑ i, delta (sites z p i) * logb 2 (Fintype.card (L i)) := by
  rw [gaussianCut_eq_cutValue, cutValue_shared]

end

end TDCSG.Tensor
