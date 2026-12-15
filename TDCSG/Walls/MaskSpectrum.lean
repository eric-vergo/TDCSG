/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ArcTomography
public import TDCSG.Walls.MaskSpectrumStability

/-!
# Recovery of summable mixtures of fivefold occupation patterns

Apply finite-mask cancellation to the boundary jumps for each radius.
The exact result allows radii arbitrarily close to the critical value.
With a bound on total mass, one noise tolerance controls every coefficient
at or above a prescribed supercritical cutoff.
-/

public section

open Set TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.ArcTomography TDCSG.Walls.StarModel

namespace TDCSG.Walls.MaskSpectrum

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

universe u

variable {ι : Type u} {r : ι → ℝ} {δ c : ι → ℂ} {s t d : ℝ}

/-- Exact occupation readings determine each coefficient when the radius-offset
pairs are distinct. -/
theorem eq_zero_of_reading (hr : ∀ i, R < r i)
    (hinj : Function.Injective (fun i ↦ (r i, δ i))) (hc : Summable c)
    (hzero : ∀ a : Label, weight a = 0 → reading r δ c (2 * proj a) = 0) :
    ∀ i, c i = 0 :=
  ArcTomography.eq_zero_of_reading cancel hr hinj hc hzero

/-- With repeated rows, agreement with a continuous background on a dense set
forces the total coefficient at each radius-offset pair to vanish. -/
theorem slice_zero_of_continuous (hr : ∀ i, R < r i) (hc : Summable c)
    {D : Set ℂ} (hd : Dense D) {g : ℂ → ℂ} (hg : Continuous g)
    (hfit : EqOn (reading r δ c) g D) (hs : R < s) :
    ∀ z, slice r δ c s z = 0 :=
  ArcTomography.slice_zero_of_continuous cancel hr hc hd hg hfit hs

/-- Independence of distinct translated internal samples of infinite fivefold
orbits for summable coefficients. All four chart parameters can vary. -/
theorem eq_zero_of_chart {S : ι → Set ℂ} (hinj : Function.Injective S)
    (hchart : ∀ i, ∃ (s : ℝ) (x : ℂ) (j : Fin 5) (u : ℂ), R < s ∧ T x ≤ s ∧
      S i = (fun z ↦ z + u) '' sample x j s)
    (hc : Summable c) (hzero : ∀ p : ℂ, ∑' i, (S i).indicator (fun _ ↦ c i) p = 0) :
    ∀ i, c i = 0 :=
  ArcTomography.eq_zero_of_chart cancel hinj hchart hc hzero

/-- Grouping at a fixed radius cannot increase total absolute mass. -/
theorem slice_mass_le (r : ι → ℝ) (δ : ι → ℂ) (hc : Summable c) (s : ℝ) :
    ∑' y, ‖slice r δ c s y‖ ≤ ∑' i, ‖c i‖ := by
  have hf := hc.norm.hasSum.tsum_fiberwise (fun i ↦ (r i, δ i))
  refine le_trans ?_ hf.tsum_eq.le
  refine (summable_slice r δ hc s).norm.tsum_le_tsum_of_inj (Prod.mk s)
    (fun _ _ h ↦ (Prod.mk.inj h).2) (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    (fun _ ↦ ?_) hf.summable
  exact norm_tsum_le_tsum_norm (hc.norm.subtype _)

/-- Uniform stability for every radius at or above a fixed cutoff. Other rows
may approach the critical radius. The observation error is measured relative
to any continuous background on any dense set. -/
theorem uniform_slice (ht : R < t) (M : ℝ) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ι : Type u) (r : ι → ℝ) (δ c : ι → ℂ),
      (∀ i, R < r i) → Summable c → (∑' i, ‖c i‖) ≤ M →
      ∀ D : Set ℂ, Dense D → ∀ g : ℂ → ℂ, Continuous g →
        (∀ p ∈ D, ‖reading r δ c p - g p‖ ≤ ε) → ∀ s ≥ t, ∀ z, ‖slice r δ c s z‖ < d := by
  obtain ⟨U, hU⟩ := exists_diskCut_above ht
  obtain ⟨ε, hε, h⟩ := uniform_menu U M hd
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro ι r δ c hr hc hm D hD g hg hfit s hs
  obtain ⟨A, ha, hu, hb⟩ := exists_mask_bound_of_diskCut (ι := ι) (ht.trans_le hs) (hU s hs)
  refine h A ha hu _ (summable_slice r δ hc s) ((slice_mass_le r δ hc s).trans hm) ?_
  simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hb r δ c hr hc D hD g hg _ hfit

/-- A uniform bound on individual hidden weights at the selected radii, with
no bound on the number of distinct translated charts anywhere in the mixture. -/
theorem uniform_chart (ht : R < t) (M : ℝ) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ι : Type u) (S : ι → Set ℂ) (r : ι → ℝ) (x u c : ι → ℂ)
      (j : ι → Fin 5), Function.Injective S → (∀ i, R < r i) → (∀ i, T (x i) ≤ r i) →
      (∀ i, S i = (fun z ↦ z + u i) '' sample (x i) (j i) (r i)) →
      Summable c → (∑' i, ‖c i‖) ≤ M →
      (∀ p : ℂ, ‖∑' i, (S i).indicator (fun _ ↦ c i) p‖ ≤ ε) →
      ∀ i, t ≤ r i → ‖c i‖ < d := by
  obtain ⟨ε, hε, h⟩ := uniform_slice.{u} ht M hd
  refine ⟨ε, hε, ?_⟩
  intro ι S r x u c j hinj hr hx hS hc hm hfit i hi
  obtain ⟨G, hiG, δ, hp, hG⟩ := exists_aligned_group hinj hr hx hS i
  have hmG := (hc.norm.tsum_subtype_le _ G (fun _ ↦ norm_nonneg _)).trans hm
  have hb := h G (fun k ↦ r k) δ (fun k ↦ c k) (fun k ↦ hr k) (hc.subtype _)
    hmG _ dense_labels (fun _ ↦ 0) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      rw [sub_zero, hG c a ha]
      exact hfit _) (r i) hi (δ ⟨i, hiG⟩)
  rw [slice_eq hp _ ⟨i, hiG⟩] at hb
  exact hb

end TDCSG.Walls.MaskSpectrum
