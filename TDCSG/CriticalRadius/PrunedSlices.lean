/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.MandatorySigns
import TDCSG.CriticalRadius.SliceWidthField

/-!
# Pruning boundary heights of a parallel slice walk

At a transcendental critical radius, every normalized support in the height class of a
parallel slice walk is the exact set of boundary heights of some injective switch ray.
A common inward deformation narrows all other slices while preserving an infinite component.
-/

public section

namespace TDCSG.CriticalRadius

open Complex Set
open scoped Real

/-- Lift an infinite interval component into the disk. Different labels can realize the
same physical state, so extract an injective ray again after projecting the walk. -/
private theorem IntervalSystem.exists_switch_ray_of_infinite_slice_component
    {ι κ : Type*} [Finite ι] [Finite κ] (G : IntervalSystem ι κ) {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) (p : ℂ) {V : ℂ} (hV : ‖V‖ = 1) (height : ι → ℝ)
    (center : ι → ℂ) (hle : ∀ i, height i ^ 2 ≤ r ^ 2)
    (hcent : ∀ i, center i ∈ CosetWalk.DiskCenter)
    (hbound : ∀ v, G.Active 0 v → |v.2| ≤ √(r ^ 2 - height v.1 ^ 2))
    (hswitch : ∀ e, ∃ k : ℕ, ∀ z : ℝ, exp (-(2 * π * I / n)) ^ k *
      (sliceGeometry V height (G.right (e, z)) - sliceGeometry V height (G.left (e, z))) =
        center (G.dst e) - center (G.src e))
    {u : ι × ℝ} (hu : (G.comp (G.edges 0) u).Infinite) :
    ∃ a c : ℕ → ℂ, IsSwitchRay n r p a c ∧ (range a).Infinite ∧
      ∀ i, ∃ v, G.Active 0 v ∧ (a i - p) / V = linePoint v.2 (height v.1) := by
  obtain ⟨f, -, hfinj, hf⟩ := SwitchWalk.exists_injective_walk (fun _ ↦ finite_neighbors) hu
  let b (i : ℕ) := sliceGeometry V height (f i) + p
  let d (i : ℕ) := center (f i).1
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hcoord (i : ℕ) : (b i - p) / V = linePoint (f i).2 (height (f i).1) := by
    rw [show b i = _ + p from rfl, add_sub_cancel_right, sliceGeometry, mul_div_cancel_left₀ _ hV₀]
  have hinf : (range b).Infinite := by
    intro hfin
    refine infinite_range_of_injective hfinj (((toFinite (univ : Set ι)).prod
      (hfin.image fun z ↦ ((z - p) / V).re)).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_univ _, b i, mem_range_self i, by simp only [hcoord, linePoint_re]⟩
  have hcenter (i : ℕ) : d i ∈ ({leftCenter, rightCenter} : Set ℂ) := hcent _
  have hactive (i : ℕ) : dist p (b i) ≤ r := by
    have h := sliceGeometry_dist_zero_le (w := f i) hV hr (hle _)
      (hbound _ (hf i).mem_of_edgesOn.1)
    rwa [show b i = _ + p from rfl, dist_add_self_right, ← dist_zero_left]
  have hstep (i : ℕ) : ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (b (i + 1) - b i) = d (i + 1) - d i := by
    obtain ⟨⟨e, z⟩, -, hedge⟩ := hf i
    obtain ⟨k, hk⟩ := hswitch e
    refine ⟨k, ?_⟩
    dsimp only [b, d]
    rw [add_sub_add_right_eq_sub]
    rcases hedge with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [← hl, ← hr]
      exact hk z
    · rw [← hl, ← hr, ← neg_sub, mul_neg, hk, neg_sub]
      rfl
  obtain ⟨a, c, hinj, hsub, hstep'⟩ :=
    exists_injective_switch_walk_in_range hn hinf hcenter hactive hstep
  have hmem (i : ℕ) : ∃ j, b j = a i ∧ d j = c i := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    exact ⟨j, congrArg Prod.fst hj, congrArg Prod.snd hj⟩
  have hc (i : ℕ) : c i ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    obtain ⟨j, -, hj⟩ := hmem i
    exact hj ▸ hcenter j
  refine ⟨a, c, ⟨hinj, hc, ?_, hstep'⟩, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj, -⟩ := hmem i
    exact hj ▸ hactive j
  · intro hfin
    refine infinite_range_of_injective hinj ((hfin.prod
      ((finite_singleton rightCenter).insert leftCenter)).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, hc i⟩
  · intro i
    obtain ⟨j, hj, -⟩ := hmem i
    exact ⟨f j, (hf j).mem_of_edgesOn.1, hj ▸ hcoord j⟩

/-- Any longitudinal bound on a boundary slice is at least its physical half-width. -/
private theorem halfWidth_le_of_mem_boundarySliceHeights {r y w : ℝ} {p V : ℂ} {a : ℕ → ℂ}
    (hr : 0 < r) (hV : ‖V‖ = 1) (hy : y ∈ boundarySliceHeights r p V a)
    (hw : ∀ i, ((a i - p) / V).im = y → |((a i - p) / V).re| ≤ w) :
    √(r ^ 2 - y ^ 2) ≤ w := by
  obtain ⟨j, hj⟩ := (boundarySliceHeights_subset_recurrentSliceHeights hy).exists
  have hw₀ : 0 ≤ w := (abs_nonneg _).trans (hw j hj)
  by_contra! h
  have hlt : √(w ^ 2 + y ^ 2) < r := by
    rw [Real.sqrt_lt' hr, ← lt_sub_iff_add_lt]
    exact (Real.lt_sqrt hw₀).mp h
  obtain ⟨i, hi, hdist⟩ := (hy _ (sub_pos.mpr hlt)).exists
  rw [sub_sub_cancel] at hdist
  have hx := (sq_le_sq₀ (abs_nonneg _) hw₀).mpr (hw i hi)
  rw [sq_abs] at hx
  have hsq := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hdist)).mp hdist
  apply hsq.not_ge
  rw [dist_comm, dist_eq_norm, ← div_one ‖a i - p‖, ← hV, ← norm_div, Complex.sq_norm,
    normSq_apply, ← pow_two, ← pow_two, hi]
  exact add_le_add_left hx _

/-- At a transcendental critical radius, a normalized support in the height class of a
parallel slice walk is realized exactly by the boundary heights of an injective switch ray
at the same phase, using only heights of the original walk. -/
theorem IsNormalizedWidthSupport.exists_pruned_switch_ray_of_parallel_slices
    {n : ℕ} (hn : n ≠ 0) {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) :
    ∃ a' c' : ℕ → ℂ, IsSwitchRay n (criticalRadius n) p a' c' ∧ (range a').Infinite ∧
      (range fun i ↦ ((a' i - p) / V).im) ⊆ (range fun i ↦ ((a i - p) / V).im) ∧
      boundarySliceHeights (criticalRadius n) p V a' = ↑S := by
  let r := criticalRadius n
  have hr : 0 < criticalRadius n :=
    lt_of_le_of_ne (dist_nonneg.trans (hactive j)) (fun h ↦ htr (h ▸ isAlgebraic_zero))
  let y (i : ℕ) := ((a i - p) / V).im
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
  have hclass (z : ℝ) (hz : z ∈ range y) : IsAlgebraic ℚ (z - Y) := by
    obtain ⟨i, rfl⟩ := hz
    simpa only [sub_add_sub_cancel] using
      (isAlgebraic_sub_slice_heights hn (p := p) hVa hcenter hstep i j).add hY
  have hlt (z : ℝ) (hz : z ∈ range y) : z ^ 2 < r ^ 2 := by
    obtain ⟨i, rfl⟩ := hz
    have hle : y i ^ 2 ≤ r ^ 2 := (le_add_of_nonneg_left (sq_nonneg _)).trans
      (sq_re_add_sq_im_div_le_of_dist_le hV (hactive i))
    refine hle.lt_of_ne fun he ↦ htr
      (isAlgebraic_criticalRadius_of_isAlgebraic_sq_sub_slice_height
        hn hV hinf hcenter hactive hstep hf i (y := y i) ?_ ?_)
    · rw [show ((a i - p) / V).im = y i from rfl, sub_self]
      exact isAlgebraic_zero
    · rw [he, show criticalRadius n = r from rfl, sub_self]
      exact isAlgebraic_zero
  -- Move precisely the unsupported widths inward.
  let v (z : ℝ) := if z ∈ S then (0 : ℝ) else -1
  obtain ⟨D, hD₀, hD⟩ := hs.exists_velocity (T := hf.toFinset) hr htr
    (fun z hz ↦ hclass z (hf.mem_toFinset.mp hz)) (fun z hz ↦ hlt z (hf.mem_toFinset.mp hz))
    v (fun z hz ↦ ite_eq_left hz)
  obtain ⟨ι, κ, hι, hκ, G, height, center, hheight, hle, hcent, hlo, hhi, halg, hswitch,
      u, hu, -⟩ := exists_slice_interval_system hn hV hinf hcenter hactive hstep hf
  have hmem (i : ι) : height i ∈ range y := by
    obtain ⟨k, hk⟩ := hheight i
    exact ⟨k, hk.symm⟩
  let b (z : ℝ) := √(r ^ 2 - z ^ 2)
  have hvel (i : ι) : D (b (height i)) = v (height i) :=
    hD _ (hf.mem_toFinset.mpr (hmem i))
  have hv (z : ℝ) : v z ≤ 0 := by
    unfold v
    split <;> simp
  have hin : G.WeakInward D := by
    refine ⟨hD₀, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hlo, map_neg]
      exact neg_nonneg.mpr ((hvel i).trans_le (hv _))
    · rw [hhi]
      exact (hvel i).trans_le (hv _)
  obtain ⟨t, ht, u', hu'⟩ :=
    G.exists_pos_infinite_component_of_weakInward hin (halg hVa) ⟨u, hu⟩
  have hbound (w : ι × ℝ) (hw : (G.deform D t).Active 0 w) :
      |w.2| ≤ b (height w.1) + t * v (height w.1) := by
    rw [← hvel]
    simp only [IntervalSystem.Active, IntervalSystem.deform, hlo, hhi, map_neg, mul_neg,
      ← neg_add, add_zero, sub_zero] at hw
    exact abs_le.mpr hw
  obtain ⟨a', c', hray, hinf', ha'⟩ :=
    (G.deform D t).exists_switch_ray_of_infinite_slice_component hn hr.le p hV height center
      hle hcent (fun w hw ↦ (hbound w hw).trans
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (hv _)))) hswitch hu'
  have hsub : (range fun i ↦ ((a' i - p) / V).im) ⊆ range y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨w, -, hw⟩ := ha' i
    simp only [hw, linePoint_im]
    exact hmem _
  refine ⟨a', c', hray, hinf', hsub, Subset.antisymm ?_ ?_⟩
  · intro z hz
    by_contra h
    have hlt' : b z + t * v z < b z := by
      rw [show v z = -1 from ite_eq_right h, mul_neg_one, ← sub_eq_add_neg]
      exact sub_lt_self _ ht
    apply hlt'.not_ge
    refine halfWidth_le_of_mem_boundarySliceHeights hr hV hz fun i hi ↦ ?_
    obtain ⟨w, hw, he⟩ := ha' i
    rw [he, linePoint_im] at hi
    rw [he, linePoint_re, ← hi]
    exact hbound w hw
  · exact fun z hz ↦ IsNormalizedWidthSupport.subset_boundarySliceHeights_of_parallel_slices
      hn hV hinf' hray.center hray.active hray.step (hf.subset hsub) hs htr 0
      (hclass _ (hsub (mem_range_self 0))) z hz

end TDCSG.CriticalRadius
