/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskPowerLower
public import TDCSG.Walls.MaskSpectrum
public import TDCSG.Walls.OrbitMeterWindow

/-!
# Power estimates for summable mixtures of translated fivefold charts

The disk tests at the target radius determine the exponent. The number
of mixture terms and the placement of their offsets play no role.
-/

public section

open Metric Set TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Supercritical
open TDCSG.Walls.ArcTomography TDCSG.Walls.StarModel TDCSG.Walls.OrbitMeter

namespace TDCSG.Walls.MaskPower

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

variable {ι : Type*} {r : ι → ℝ} {δ c : ι → ℂ} {M ε s : ℝ} {U : Finset ℂ}

/-- Physical observations on a dense set control every grouped coefficient
at the chosen radius. The background may be any continuous function. -/
theorem slice_bound (hs : R < s) (hU : DiskCut (closedSublevel s) s U)
    (hr : ∀ i, R < r i) (hc : Summable c) (hm : (∑' i, ‖c i‖) ≤ M)
    {D : Set ℂ} (hd : Dense D) {g : ℂ → ℂ} (hg : Continuous g)
    (hfit : ∀ p ∈ D, ‖ArcTomography.reading r δ c p - g p‖ ≤ ε) (z : ℂ) :
    ‖slice r δ c s z‖ ^ power U.card ≤ factor U.card * (2 * ε) * M ^ (power U.card - 1) := by
  obtain ⟨A, ha, hu, he⟩ := exists_mask_bound_of_diskCut (ι := ι) hs hU
  exact unweighted ha hu (summable_slice r δ hc s)
    ((MaskSpectrum.slice_mass_le r δ hc s).trans hm) (he r δ c hr hc D hd g hg ε hfit) z

variable {S : ι → Set ℂ} {x u : ι → ℂ} {j : ι → Fin 5}

/-- A uniform single-site error bound controls a selected coefficient of
distinct translated fivefold charts. Only its radius needs the given disk tests. -/
theorem chart_bound (hinj : Function.Injective S) (hr : ∀ i, R < r i)
    (hx : ∀ i, T (x i) ≤ r i) (hS : ∀ i, S i = (fun z ↦ z + u i) '' sample (x i) (j i) (r i))
    (hc : Summable c) (hm : (∑' i, ‖c i‖) ≤ M)
    (hfit : ∀ p : ℂ, ‖∑' i, (S i).indicator (fun _ ↦ c i) p‖ ≤ ε)
    (i : ι) (hU : DiskCut (closedSublevel (r i)) (r i) U) :
    ‖c i‖ ^ power U.card ≤ factor U.card * (2 * ε) * M ^ (power U.card - 1) := by
  obtain ⟨G, hiG, δ, hp, hG⟩ := exists_aligned_group hinj hr hx hS i
  have hmG := (hc.norm.tsum_subtype_le _ G (fun _ ↦ norm_nonneg _)).trans hm
  have hb := slice_bound (δ := δ) (c := fun k : G ↦ c k) (ε := ε) (hr i) hU (fun k : G ↦ hr k)
    (hc.subtype (· ∈ G)) hmG dense_labels (g := fun _ ↦ 0) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      rw [sub_zero, hG c a ha]
      exact hfit _) (δ ⟨i, hiG⟩)
  rw [slice_eq hp _ ⟨i, hiG⟩] at hb
  exact hb

/-- At or above the necklace radius, the two closed disks suffice. -/
theorem necklace_cut (hs : necklaceRadius 5 ≤ s) :
    DiskCut (closedSublevel s) s {-1, 1} := by
  refine ⟨isClosed_closedSublevel s, ?_⟩
  rw [(closedSublevel_eq_closedUnion_iff
    (criticalRadius_five_lt_necklaceRadius.le.trans hs)).mpr hs]
  intro x y hx h
  simp only [closedUnion, diskUnion, mem_union, leftDisk, rightDisk, mem_closedBall,
    leftCenter, rightCenter] at hx ⊢
  exact hx.imp (h _ (by simp)) (h _ (by simp))

/-- A squared estimate with no free geometric constant for every chart
at or above the necklace radius. All other radii may approach the critical one. -/
theorem necklace_chart (hinj : Function.Injective S) (hr : ∀ i, R < r i)
    (hx : ∀ i, T (x i) ≤ r i) (hS : ∀ i, S i = (fun z ↦ z + u i) '' sample (x i) (j i) (r i))
    (hc : Summable c) (hm : (∑' i, ‖c i‖) ≤ M)
    (hfit : ∀ p : ℂ, ‖∑' i, (S i).indicator (fun _ ↦ c i) p‖ ≤ ε)
    (i : ι) (hi : necklaceRadius 5 ≤ r i) :
    ‖c i‖ ^ 2 ≤ 2 * ε * M := by
  have h := chart_bound hinj hr hx hS hc hm hfit i (necklace_cut hi)
  norm_num [factor, power] at h
  exact h

end TDCSG.Walls.MaskPower
