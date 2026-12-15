/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.DiffuseWindowBasic
import Mathlib.MeasureTheory.Group.Integral

/-! # Diffuse codes of every positive finite dimension -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open TDCSG.CriticalRadius TDCSG.Walls.OrbitMeter

namespace TDCSG.Physics.DiffuseWindow

local notation "L" => ContinuousLinearMap.mul ℝ ℝ

theorem integral_conv {f g : ℂ → ℝ} (hf : Density f) (hg : Density g) :
    ∫ x, conv f g x = (∫ x, f x) * ∫ x, g x :=
  integral_convolution L hf.integrable hg.integrable

theorem density_conv {f g : ℂ → ℝ} (hf : Density f) (hg : Density g) (hc : Continuous g) :
    Density (conv f g) ∧ Continuous (conv f g) := by
  have h : Continuous (conv f g) :=
    hg.compact.continuous_convolution_right L hf.integrable.locallyIntegrable hc
  refine ⟨⟨h.measurable, hf.compact.convolution L hg.compact, ?_,
    hf.integrable.integrable_convolution L hg.integrable, ?_⟩, h⟩
  · intro x
    rw [conv, convolution_mul]
    exact integral_nonneg fun _ ↦ mul_nonneg (hf.nonneg _) (hg.nonneg _)
  · rw [integral_conv hf hg]
    exact mul_pos hf.positive hg.positive

/-- Associativity at every physical input, with the continuous factor on the right. -/
theorem conv_assoc {f g h : ℂ → ℝ} (hf : Density f) (hg : Density g) (hh : Density h)
    (hc : Continuous h) : conv (conv f g) h = conv f (conv g h) := by
  funext x
  refine convolution_assoc L L L L (fun a b c ↦ mul_assoc a b c)
    hf.integrable.aestronglyMeasurable hg.integrable.aestronglyMeasurable
    hh.integrable.aestronglyMeasurable (hf.integrable.ae_convolution_exists L hg.integrable)
    (hg.integrable.norm.ae_convolution_exists L hh.integrable.norm) ?_
  have hcont := hh.compact.norm.continuous_convolution_right L
    hg.integrable.norm.locallyIntegrable hc.norm
  exact (hg.compact.norm.convolution L hh.compact.norm).convolutionExists_right L
    hf.integrable.norm.locallyIntegrable hcont x

private theorem exists_bump : ∃ f : ℂ → ℝ, Density f ∧ Continuous f := by
  let f := fun x : ℂ ↦ max 0 (1 - ‖x‖)
  have hc : Continuous f := continuous_const.max (continuous_const.sub continuous_norm)
  have hk : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 1) fun x hx ↦ ?_
    exact max_eq_left (sub_nonpos.mpr (not_le.mp (mt mem_closedBall_zero_iff.mpr hx)).le)
  have hp : 0 ≤ f := fun x ↦ le_max_left _ _
  exact ⟨f, ⟨hc.measurable, hk, hp, hc.integrable_of_hasCompactSupport hk,
    hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hk hp (x := 0) (by simp [f])⟩, hc⟩

/-- A bump convolved with every window has a continuous complementary
density for each omitted window. -/
theorem common_density {ι : Type} (r : ι → ℝ) (hr : ∀ i, criticalRadius 5 < r i)
    (s : Finset ι) :
    ∃ F, Density F ∧ Continuous F ∧ ∀ i ∈ s,
      ∃ g, Density g ∧ Continuous g ∧ conv (window (r i)) g = F := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨f, hf, hc⟩ := exists_bump
    exact ⟨f, hf, hc, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨F, hF, hc, h⟩ := ih
    have hj := density_window (hr j)
    obtain ⟨hD, hC⟩ := density_conv hj hF hc
    refine ⟨_, hD, hC, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨F, hF, hc, rfl⟩
    obtain ⟨g, hg, hcg, rfl⟩ := h i hi
    obtain ⟨hD', hC'⟩ := density_conv hj hg hcg
    refine ⟨_, hD', hC', ?_⟩
    have hi' := density_window (hr i)
    rw [← conv_assoc hi' hj hg hcg, ← conv_assoc hj hi' hg hcg,
      conv_comm (window (r i)) (window (r j))]

/-- The amplitudes can be continuous, with sector probabilities inversely
proportional to the areas. Logical addition cycles the separated translates. -/
theorem exists_continuous {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr : ∀ i, criticalRadius 5 < r i) (hd : Function.Injective r) :
    ∃ C : Code r, (∀ k i, Continuous (C.amp k i)) ∧ ∀ i j,
      C.prior i * volume.real (closedSublevel (r i)) =
        C.prior j * volume.real (closedSublevel (r j)) := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨F, _, _, h⟩ := common_density r hr Finset.univ
  choose g hg hc hF using fun i ↦ h i (Finset.mem_univ _)
  obtain ⟨d, _, hsep⟩ := separate g hg
  let shift := fun i : Fin n ↦ (↑(i.val * d : ℝ) : ℂ)
  obtain ⟨C, hC⟩ := assemble hr hd g hg F hF shift (· + ·)
    (fun k ↦ (Equiv.addLeft k).bijective)
    (fun k l hkl i x ↦ hsep _ _ (fun e ↦ hkl (add_right_cancel (Fin.val_injective e))) i x)
  refine ⟨C, fun k i ↦ ?_, fun i j ↦ ?_⟩
  · have hsq : Continuous (fun x ↦ C.amp k i x ^ 2) := by
      simp_rw [hC]
      exact ((hc i).comp (continuous_id.sub continuous_const)).div_const _
    simpa only [Real.sqrt_sq (C.nonneg k i _)] using hsq.sqrt
  · have hp (u : Fin n) : C.prior u * volume.real (closedSublevel (r u)) =
        (∫ x, F x) / ∑ j, (∫ x, g j x) := by
      rw [← C.mass 0 u, ← hF u, integral_conv (density_window (hr u)) (hg u),
        integral_window]
      simp_rw [hC, integral_div, integral_sub_right_eq_self, div_mul_eq_mul_div]
      rw [mul_comm]
    exact (hp i).trans (hp j).symm

/-- One distinct above-critical radius per logical letter suffices. -/
theorem exists_finite {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr : ∀ i, criticalRadius 5 < r i) (hd : Function.Injective r) : Nonempty (Code r) := by
  obtain ⟨C, _⟩ := exists_continuous hn r hr hd
  exact ⟨C⟩

end TDCSG.Physics.DiffuseWindow
