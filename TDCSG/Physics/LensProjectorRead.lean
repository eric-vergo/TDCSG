/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LensProjectorAverage
public import TDCSG.Physics.LensProjectorGeometry

/-! # Two-site readings determine every integrable area density -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open TDCSG.Five TDCSG.Five.Label TDCSG.Walls.OrbitMeter
open TDCSG.Physics.DiffuseWindow

namespace TDCSG.Physics.LensProjector

variable {ι : Type} [Fintype ι] {r : ι → ℝ}

section Read

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Reading a density through the two original closed occupation masks. -/
def read (r : ι → ℝ) (f : ι → ℂ → F) (z w : ℂ) : F :=
  ∑ i, ∫ x, (value (r i) x z * value (r i) x w) • f i x

/-- The same reading as a sum of area averages about the physical midpoint. -/
theorem read_lens (hr : ∀ i, criticalRadius 5 < r i) (f : ι → ℂ → F) (y p : ℂ) :
    read r f (y - p) (y + p) = ∑ i, ∫ x in lens (r i) p, f i (y - x) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_sub_left_eq_self _ volume y,
    ← integral_indicator (compact_lens (r i) p).measurableSet]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_sub_right volume p).quasiMeasurePreserving.ae
    (closed_ae_strict (hr i)), (measurePreserving_add_right volume p).quasiMeasurePreserving.ae
    (closed_ae_strict (hr i))] with x hx hy
  change x - p ∈ closedSublevel (r i) ↔ x - p ∈ strictSublevelClosure (r i) at hx
  change x + p ∈ closedSublevel (r i) ↔ x + p ∈ strictSublevelClosure (r i) at hy
  rw [value, value, show y - p - (y - x) = x - p by ring,
    show y + p - (y - x) = x + p by ring]
  simp only [window, lens, indicator, mem_ofPred, hx, hy]
  split_ifs <;> simp_all

/-- The positivity test only needs an upper bound on the occupied radii.
All larger sectors can be empty even if they occur in the register. -/
theorem read_single (hd : Function.Injective r) (hr : ∀ i, criticalRadius 5 < r i)
    {f : ι → ℂ → F} {i : ι} (ht : ∀ j, r i < r j → f j =ᵐ[volume] 0)
    {p : ℂ} (hs : ∀ j, r j < r i → lens (r j) p = ∅) (y : ℂ) :
    read r f (y - p) (y + p) = ∫ x in lens (r i) p, f i (y - x) := by
  classical
  rw [read_lens hr, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ hne
  rcases lt_or_gt_of_ne (hd.ne hne) with h | h
  · rw [hs j h, setIntegral_empty]
  · exact integral_eq_zero_of_ae (ae_restrict_of_ae
      ((quasiMeasurePreserving_sub_left_of_right_invariant volume y).ae (ht j h)))

end Read

private theorem continuous_average {f : ℂ → ℝ} (hf : Integrable f volume)
    {A : Set ℂ} (hA : IsCompact A) : Continuous fun y ↦ ∫ x in A, f (y - x) := by
  let g := A.indicator (fun _ ↦ (1 : ℝ))
  have hg : Integrable g volume :=
    (integrable_indicator_iff hA.measurableSet).mpr (integrableOn_const hA.measure_lt_top.ne)
  have hc := SectorBound.continuous_conv hf hg (by
    intro x
    by_cases hx : x ∈ A <;> simp [g, hx])
  rw [conv_comm] at hc
  refine Continuous.congr hc ?_
  intro y
  rw [conv, convolution_mul, ← integral_indicator hA.measurableSet]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [g, hx]

/-- Signed detection at the top occupied sector. The displacement can be
fixed before learning which set of sites was erased. -/
theorem exists_positive_read (hd : Function.Injective r) (hr : ∀ i, criticalRadius 5 < r i)
    {f : ι → ℂ → ℝ} {i : ι} (hi : Integrable (f i) volume) (hp : ¬ f i ≤ᵐ[volume] 0)
    (ht : ∀ j, r i < r j → f j =ᵐ[volume] 0) (L : ℝ) :
    ∃ a : Label, weight a = 0 ∧ L < ‖internal a‖ ∧
      ∀ E : Set ℂ, ¬ RelativelyDense E → ∃ b : Label,
        sampleOutside E b ∧ sampleOutside E (b + a) ∧
        0 < read r f (2 * proj b) (2 * proj (b + a)) := by
  obtain ⟨δ, hδ, h⟩ := positive_average hi hp
  obtain ⟨a, ha, hL, hsub, hm, hs⟩ := exists_lens hr i hδ L
  have hk := compact_lens (r i) (proj a)
  obtain ⟨y, hy⟩ := h _ hk.measurableSet hsub hm
  let U := {z | 0 < ∫ x in lens (r i) (proj a), f i (z + proj a - x)}
  have ho : IsOpen U := isOpen_lt continuous_const
    ((continuous_average hi hk).comp (continuous_id.add continuous_const))
  refine ⟨a, ha, hL, fun E hE ↦ ?_⟩
  obtain ⟨b, hb, hba, hu⟩ := surviving_pair hE ha ho ⟨y - proj a, by simpa [U] using hy⟩
  refine ⟨b, hb, hba, ?_⟩
  have he := read_single hd hr ht hs (2 * proj b + proj a)
  rw [add_sub_cancel_right, show 2 * proj b + proj a + proj a = 2 * proj (b + a) by
    rw [map_add]; ring] at he
  exact he.symm ▸ hu

private theorem real_eq_zero (hd : Function.Injective r) (hr : ∀ i, criticalRadius 5 < r i)
    {E : Set ℂ} (hE : ¬ RelativelyDense E) {L : ℝ}
    {f : ι → ℂ → ℝ} (hf : ∀ i, Integrable (f i) volume)
    (hz : ∀ a b, sampleOutside E a → sampleOutside E b → L < dist (internal a) (internal b) →
      read r f (2 * proj a) (2 * proj b) = 0) : ∀ i, f i =ᵐ[volume] 0 := by
  classical
  by_contra! h
  let S := Finset.univ.filter fun i ↦ ¬ f i =ᵐ[volume] 0
  obtain ⟨k, hk⟩ := h
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image r ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  have ht (j : ι) (hj : r i < r j) : f j =ᵐ[volume] 0 :=
    by_contra fun hn ↦ hj.not_ge (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  have hn {g : ι → ℂ → ℝ} (hg : Integrable (g i) volume)
      (hgt : ∀ j, r i < r j → g j =ᵐ[volume] 0)
      (he : ∀ a b, sampleOutside E a → sampleOutside E b → L < dist (internal a) (internal b) →
        read r g (2 * proj a) (2 * proj b) = 0) : g i ≤ᵐ[volume] 0 := by
    by_contra hp
    obtain ⟨a, _, hL, ha⟩ := exists_positive_read hd hr hg hp hgt L
    obtain ⟨b, hb, hba, hu⟩ := ha E hE
    exact hu.ne (he _ _ hb hba (by rw [internal_add, dist_self_add_right]; exact hL)).symm
  have hneg : -f i ≤ᵐ[volume] 0 := hn (g := -f) (hf i).neg
    (fun j hj ↦ by simpa using (ht j hj).neg) fun a b ha hb hab ↦ by
      simpa [read, integral_neg, Finset.sum_neg_distrib] using congrArg Neg.neg (hz a b ha hb hab)
  apply (Finset.mem_filter.mp hi).2
  filter_upwards [hn (hf i) ht hz, hneg] with x hx hy
  exact le_antisymm hx (neg_nonpos.mp hy)

/-- All complex sector densities are determined up to area-null sets by
distant two-site samples, even after an erasure with arbitrarily large holes. -/
theorem eq_zero_of_read_zero (hd : Function.Injective r) (hr : ∀ i, criticalRadius 5 < r i)
    {E : Set ℂ} (hE : ¬ RelativelyDense E) {L : ℝ}
    {f : ι → ℂ → ℂ} (hf : ∀ i, Integrable (f i) volume)
    (hz : ∀ a b, sampleOutside E a → sampleOutside E b → L < dist (internal a) (internal b) →
      read r f (2 * proj a) (2 * proj b) = 0) : ∀ i, f i =ᵐ[volume] 0 := by
  intro i
  have h (u : ℂ →L[ℝ] ℝ) : (fun x ↦ u (f i x)) =ᵐ[volume] 0 := by
    refine real_eq_zero hd hr hE (L := L) (f := fun j x ↦ u (f j x))
      (fun j ↦ u.integrable_comp (hf j)) ?_ i
    intro a b ha hb hab
    let y := proj a + proj b
    let p := proj b - proj a
    have he := congrArg u (hz a b ha hb hab)
    rw [map_zero] at he
    rw [← he]
    rw [show 2 * proj a = y - p by dsimp [y, p]; ring,
      show 2 * proj b = y + p by dsimp [y, p]; ring, read_lens hr, read_lens hr, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      u.integral_comp_comm ((hf j).comp_sub_left y).integrableOn
  filter_upwards [h Complex.reCLM, h Complex.imCLM] with x hx hy
  exact Complex.ext hx hy

end TDCSG.Physics.LensProjector
