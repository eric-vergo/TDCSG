/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.PrunedSlices
public import TDCSG.CriticalRadius.RecurrentRay
import TDCSG.CriticalRadius.EndpointOffsets
import TDCSG.CriticalRadius.SplitDetours
import TDCSG.CriticalRadius.SplitTriangle
import TDCSG.CriticalRadius.WidthContacts

/-!
# Critical rays with minimal boundary

At a transcendental critical radius, among rays on finitely many parallel slices with a
given normalized boundary support, a ray minimizing the number of boundary accumulation
offsets has a strict split at every such offset. One can choose this ray to be recurrent.
-/

public section

namespace TDCSG.CriticalRadius

open Complex Filter Metric Set
open scoped Real Topology

/-- Boundary offsets in the closure of every tail of the ray. -/
@[expose] def rayBoundaryOffsets (r : ℝ) (p : ℂ) (a : ℕ → ℂ) : Set ℂ :=
  {z | ‖z‖ = r ∧ ∀ j : ℕ, z ∈ closure ((fun i ↦ p - a i) '' Ici j)}

/-- Every split contact is a boundary accumulation offset. -/
theorem raySplitContacts_subset_rayBoundaryOffsets {n : ℕ} {r : ℝ} {p : ℂ}
    {a c : ℕ → ℂ} : raySplitContacts n r p a c ⊆ rayBoundaryOffsets r p a := by
  rintro z ⟨hz, d, htail, -⟩
  refine ⟨hz, fun j ↦ ?_⟩
  have he := image_closure_subset_closure_image continuous_fst
    (mem_image_of_mem Prod.fst (htail j))
  simpa only [image_image, Function.comp_def] using he

/-- If all sufficiently late visits outside a smaller disk have their offsets in a set,
the closure of that set contains every boundary accumulation offset. -/
theorem rayBoundaryOffsets_subset_closure_of_eventually_near {r s : ℝ} {p : ℂ}
    {a : ℕ → ℂ} {U : Set ℂ} (hs : s < r)
    (hU : ∀ᶠ i in atTop, s < dist p (a i) → p - a i ∈ U) :
    rayBoundaryOffsets r p a ⊆ closure U := by
  rintro z ⟨hz, htail⟩
  obtain ⟨j, hj⟩ := eventually_atTop.mp hU
  have hopen : IsOpen {w : ℂ | s < ‖w‖} := isOpen_lt continuous_const continuous_norm
  refine closure_mono ?_ (hopen.closure_inter ⟨htail j, by simpa only [mem_ofPred_eq, hz] using hs⟩)
  rintro _ ⟨⟨i, hi, rfl⟩, hi'⟩
  exact hj i hi (by simpa only [mem_ofPred_eq, ← dist_eq_norm] using hi')

/-- On finitely many parallel slices, the height of a boundary offset is approached
arbitrarily close to the boundary at that exact height. -/
theorem mem_boundarySliceHeights_of_mem_rayBoundaryOffsets {r : ℝ} {p V z : ℂ}
    {a : ℕ → ℂ} (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (hz : z ∈ rayBoundaryOffsets r p a) : (-z / V).im ∈ boundarySliceHeights r p V a := by
  let height (w : ℂ) := (-w / V).im
  let T := (range fun i ↦ ((a i - p) / V).im) \ {height z}
  have hh : Continuous height := by fun_prop
  have hT : IsOpen (height ⁻¹' Tᶜ) := hf.sdiff.isClosed.isOpen_compl.preimage hh
  intro ε hε
  rw [frequently_atTop]
  intro j
  have hU : IsOpen {w : ℂ | r - ε < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hzU : z ∈ (height ⁻¹' Tᶜ) ∩ {w : ℂ | r - ε < ‖w‖} :=
    ⟨by simp [T], hz.1 ▸ sub_lt_self _ hε⟩
  obtain ⟨_, ⟨⟨i, hi, rfl⟩, hiT, hiU⟩⟩ :=
    closure_nonempty_iff.mp ⟨z, (hT.inter hU).closure_inter ⟨hz.2 j, hzU⟩⟩
  refine ⟨i, hi, ?_, by simpa only [mem_ofPred_eq, ← dist_eq_norm] using hiU⟩
  by_contra hne
  exact hiT ⟨by simp only [height, neg_sub, mem_range_self], by simpa [height, neg_sub] using hne⟩

/-- The boundary heights of a ray on finitely many parallel slices are exactly the
heights of its boundary accumulation offsets. -/
theorem boundarySliceHeights_eq_image_rayBoundaryOffsets {n : ℕ} {r : ℝ} {p V : ℂ}
    {a c : ℕ → ℂ} (h : IsSwitchRay n r p a c)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    boundarySliceHeights r p V a = (fun z : ℂ ↦ (-z / V).im) '' rayBoundaryOffsets r p a := by
  refine Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨z, d, hz⟩ := exists_boundarySliceContact_of_mem_boundarySliceHeights
      h.infinite_range_pulledBack h.center h.active h.step hy
    refine ⟨z, ⟨hz.norm, fun j ↦ ?_⟩, hz.height⟩
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_fst
      (mem_image_of_mem Prod.fst (hz.tail j)))
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi.1, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_boundarySliceHeights_of_mem_rayBoundaryOffsets hf hz

/-- On finitely many parallel slices there are finitely many boundary accumulation offsets. -/
theorem finite_rayBoundaryOffsets_of_parallel_slices {r : ℝ} {p V : ℂ} {a : ℕ → ℂ}
    (hV : ‖V‖ = 1) (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    (rayBoundaryOffsets r p a).Finite := by
  refine (hf.image2 (sliceEndpointOffset r V) (finite_univ (α := Bool))).subset ?_
  intro z hz
  let w := -z / V
  have hw : ‖w‖ = r := by rw [norm_div, norm_neg, hV, div_one, hz.1]
  have hsq : √(r ^ 2 - w.im ^ 2) = |w.re| := by
    rw [← hw, Complex.sq_norm, normSq_apply, ← pow_two, ← pow_two,
      add_sub_cancel_right, Real.sqrt_sq_eq_abs]
  obtain ⟨i, hi⟩ := (boundarySliceHeights_subset_recurrentSliceHeights
    (mem_boundarySliceHeights_of_mem_rayBoundaryOffsets hf hz)).exists
  refine ⟨w.im, ⟨i, hi⟩, decide (0 ≤ w.re), mem_univ _, ?_⟩
  have hcoord : (if decide (0 ≤ w.re) then √(r ^ 2 - w.im ^ 2)
      else -√(r ^ 2 - w.im ^ 2)) = w.re := by
    rw [hsq]
    rcases le_or_gt 0 w.re with h | h
    · simp [h, abs_of_nonneg h]
    · simp [h.not_ge, abs_of_neg h]
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  rw [sliceEndpointOffset, hcoord, show linePoint w.re w.im = w from re_add_im w,
    neg_mul, mul_div_cancel₀ _ hV₀, neg_neg]


/-- An injective switch ray eventually avoids every finite set of pulled-back centres. -/
private theorem IsSwitchRay.eventually_avoids_finite_centres {n : ℕ} {r : ℝ} {p : ℂ}
    {a c : ℕ → ℂ} (h : IsSwitchRay n r p a c) {T : Set ℂ} (hT : T.Finite) :
    ∀ᶠ i in atTop, a i ∉ T := by
  have hfin : (a ⁻¹' T).Finite :=
    ((hT.prod ((finite_singleton rightCenter).insert leftCenter)).preimage h.injective.injOn).subset
      fun i hi ↦ ⟨hi, h.center i⟩
  obtain ⟨j, hj⟩ := hfin.bddAbove
  exact (eventually_gt_atTop j).mono fun i hi hm ↦ hi.not_ge (hj hm)

/-- A detour of a ray on finitely many parallel slices has boundary accumulation offsets
among the split contacts of the original ray. -/
private theorem IsSwitchRay.exists_detour_with_boundary_subset_raySplitContacts
    {n : ℕ} (hn : n ≠ 0) {p V : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c) (hV : ‖V‖ = 1)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∃ b d : ℕ → ℂ, IsSwitchRay n (criticalRadius n) p b d ∧ b 0 ∈ range a ∧
      (range fun i ↦ ((b i - p) / V).im).Finite ∧
      rayBoundaryOffsets (criticalRadius n) p b ⊆ raySplitContacts n (criticalRadius n) p a c := by
  let B := rayBoundaryOffsets (criticalRadius n) p a
  let E := raySplitContacts n (criticalRadius n) p a c
  have hBE : (B \ E).Finite := (finite_rayBoundaryOffsets_of_parallel_slices hV hf).sdiff
  have hE : E.Finite := (finite_rayBoundaryOffsets_of_parallel_slices hV hf).subset
    raySplitContacts_subset_rayBoundaryOffsets
  obtain ⟨U, hU, hEU, hcl⟩ := normal_exists_closure_subset hE.isClosed hBE.isClosed.isOpen_compl
    (fun _ hz hm ↦ hm.2 hz)
  obtain ⟨s, hs, b, d, h', hzero, -, hf', hkeep⟩ :=
    h.exists_switch_ray_of_isOpen_superset_raySplitContacts hn hf htr hU hEU
  refine ⟨b, d, h', hzero, hf', fun z hz ↦ ?_⟩
  have hzB : z ∈ B := by
    refine ⟨hz.1, fun j ↦ ?_⟩
    refine rayBoundaryOffsets_subset_closure_of_eventually_near hs ?_ hz
    filter_upwards [h'.eventually_avoids_finite_centres ((finite_Iio j).image a)] with i hi hsi
    obtain ⟨⟨k, hk⟩, -⟩ := (hkeep i).resolve_left hsi.not_ge
    have hkj : j ≤ k := le_of_not_gt fun hjk ↦ hi ⟨k, hjk, hk⟩
    exact ⟨k, hkj, congrArg (p - ·) hk⟩
  have hzU : z ∈ closure U := rayBoundaryOffsets_subset_closure_of_eventually_near hs
    (Eventually.of_forall fun i hi ↦ ((hkeep i).resolve_left hi.not_ge).2) hz
  by_contra hzE
  exact hcl hzU ⟨hzB, hzE⟩

/-- A ray in the fixed height class whose boundary heights are the given support. -/
private structure SupportedBoundaryRay (n : ℕ) (p V : ℂ) (Y : ℝ) (S : Finset ℝ)
    (a c : ℕ → ℂ) : Prop where
  ray : IsSwitchRay n (criticalRadius n) p a c
  finite_heights : (range fun i ↦ ((a i - p) / V).im).Finite
  height_class : IsAlgebraic ℚ (((a 0 - p) / V).im - Y)
  boundary_heights : boundarySliceHeights (criticalRadius n) p V a = ↑S

private theorem SupportedBoundaryRay.height_class_all {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} {Y : ℝ} {S : Finset ℝ} {a c : ℕ → ℂ}
    (h : SupportedBoundaryRay n p V Y S a c) (hV : ‖V‖ = 1) (i : ℕ) :
    IsAlgebraic ℚ (((a i - p) / V).im - Y) := by
  have hVa := isAlgebraic_direction_of_parallel_slices
    hn hV h.ray.infinite_range_pulledBack h.ray.center h.ray.step h.finite_heights
  simpa only [sub_add_sub_cancel] using
    (isAlgebraic_sub_slice_heights hn (p := p) hVa h.ray.center h.ray.step i 0).add h.height_class

/-- A supported ray with the fewest boundary offsets has a split at every boundary offset. -/
private theorem SupportedBoundaryRay.boundary_eq_split_of_minimal {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} (hV : ‖V‖ = 1) {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ}
    (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) {a c : ℕ → ℂ}
    (h : SupportedBoundaryRay n p V Y S a c)
    (hmin : ∀ b d, SupportedBoundaryRay n p V Y S b d →
      (rayBoundaryOffsets (criticalRadius n) p a).ncard ≤
        (rayBoundaryOffsets (criticalRadius n) p b).ncard) :
    rayBoundaryOffsets (criticalRadius n) p a = raySplitContacts n (criticalRadius n) p a c := by
  obtain ⟨b, d, h', ⟨j, hj⟩, hf', hsub⟩ :=
    h.ray.exists_detour_with_boundary_subset_raySplitContacts hn hV h.finite_heights htr
  have hY' : IsAlgebraic ℚ (((b 0 - p) / V).im - Y) := hj ▸ h.height_class_all hn hV j
  have heq : boundarySliceHeights (criticalRadius n) p V b = ↑S := by
    refine Subset.antisymm ?_ (fun y hy ↦ hs.subset_boundarySliceHeights_of_parallel_slices
      hn hV h'.infinite_range_pulledBack h'.center h'.active h'.step hf' htr 0 hY' y hy)
    rw [← h.boundary_heights, boundarySliceHeights_eq_image_rayBoundaryOffsets h' hf',
      boundarySliceHeights_eq_image_rayBoundaryOffsets h.ray h.finite_heights]
    exact image_mono (hsub.trans raySplitContacts_subset_rayBoundaryOffsets)
  have hfin : (raySplitContacts n (criticalRadius n) p a c).Finite :=
    (finite_rayBoundaryOffsets_of_parallel_slices hV h.finite_heights).subset
      raySplitContacts_subset_rayBoundaryOffsets
  exact (eq_of_subset_of_ncard_le raySplitContacts_subset_rayBoundaryOffsets
    ((hmin b d ⟨h', hf', hY', heq⟩).trans (ncard_le_ncard hsub hfin))
    (finite_rayBoundaryOffsets_of_parallel_slices hV h.finite_heights)).symm

private theorem IsNormalizedWidthSupport.exists_minimal_supportedBoundaryRay
    {n : ℕ} (hn : n ≠ 0) {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) :
    ∃ a' c' : ℕ → ℂ, SupportedBoundaryRay n p V Y S a' c' ∧
      ∀ b d, SupportedBoundaryRay n p V Y S b d →
        (rayBoundaryOffsets (criticalRadius n) p a').ncard ≤
          (rayBoundaryOffsets (criticalRadius n) p b).ncard := by
  classical
  obtain ⟨b, d, h', -, hsub, hb⟩ := hs.exists_pruned_switch_ray_of_parallel_slices
    hn hV hinf hcenter hactive hstep hf htr j hY
  obtain ⟨i, hi⟩ := hsub (mem_range_self (f := fun i ↦ ((b i - p) / V).im) 0)
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
  have hY' : IsAlgebraic ℚ (((b 0 - p) / V).im - Y) := by
    rw [← hi]
    simpa only [sub_add_sub_cancel] using
      (isAlgebraic_sub_slice_heights hn (p := p) hVa hcenter hstep i j).add hY
  have hex : ∃ k, ∃ b d, SupportedBoundaryRay n p V Y S b d ∧
      (rayBoundaryOffsets (criticalRadius n) p b).ncard = k :=
    ⟨_, b, d, ⟨h', hf.subset hsub, hY', hb⟩, rfl⟩
  obtain ⟨b', d', hb', he⟩ := Nat.find_spec hex
  refine ⟨b', d', hb', fun e f hf' ↦ ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨e, f, hf', rfl⟩


/-- Boundary accumulation offsets of a ray limit also accumulate on the original ray. -/
theorem IsSwitchRayLimit.rayBoundaryOffsets_subset {r : ℝ} {p : ℂ}
    {a c b d : ℕ → ℂ} (hl : IsSwitchRayLimit a c b d) :
    rayBoundaryOffsets r p b ⊆ rayBoundaryOffsets r p a := by
  rintro z ⟨hz, htail⟩
  exact ⟨hz, fun j ↦ hl.offsets_subset p j (closure_mono (image_subset_range _ _) (htail 0))⟩

/-- A shift limit of a supported ray has the same boundary heights and height class. -/
private theorem SupportedBoundaryRay.of_limit {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} (hV : ‖V‖ = 1) {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ}
    (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) {a c b d : ℕ → ℂ}
    (h : SupportedBoundaryRay n p V Y S a c) (hl : IsSwitchRayLimit a c b d) :
    SupportedBoundaryRay n p V Y S b d := by
  have h' := hl.isSwitchRay hn h.ray
  have hsub := hl.heights_subset h.finite_heights
  have hf' := h.finite_heights.subset hsub
  obtain ⟨j, hj⟩ := hsub (mem_range_self (f := fun i ↦ ((b i - p) / V).im) 0)
  have hY' : IsAlgebraic ℚ (((b 0 - p) / V).im - Y) := hj ▸ h.height_class_all hn hV j
  refine ⟨h', hf', hY', Subset.antisymm ?_ (fun y hy ↦
    hs.subset_boundarySliceHeights_of_parallel_slices hn hV h'.infinite_range_pulledBack
      h'.center h'.active h'.step hf' htr 0 hY' y hy)⟩
  rw [← h.boundary_heights, boundarySliceHeights_eq_image_rayBoundaryOffsets h' hf',
    boundarySliceHeights_eq_image_rayBoundaryOffsets h.ray h.finite_heights]
  exact image_mono hl.rayBoundaryOffsets_subset

/-- At a transcendental critical radius, a normalized support is realized by a recurrent
ray in the same height class, phase and direction. Every boundary accumulation offset is a
split contact, and both sets of offsets are preserved by all limits of late shifts. -/
theorem IsNormalizedWidthSupport.exists_recurrent_split_boundary_ray_of_parallel_slices
    {n : ℕ} (hn : n ≠ 0) {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) :
    ∃ a' c' : ℕ → ℂ, IsSwitchRay n (criticalRadius n) p a' c' ∧
      (range fun i ↦ ((a' i - p) / V).im).Finite ∧
      IsAlgebraic ℚ (((a' 0 - p) / V).im - Y) ∧
      boundarySliceHeights (criticalRadius n) p V a' = ↑S ∧
      rayBoundaryOffsets (criticalRadius n) p a' = raySplitContacts n (criticalRadius n) p a' c' ∧
      IsRecurrentSwitchRay a' c' ∧
      ∀ {b d}, IsSwitchRayLimit a' c' b d →
        rayBoundaryOffsets (criticalRadius n) p b = rayBoundaryOffsets (criticalRadius n) p a' ∧
        raySplitContacts n (criticalRadius n) p b d =
          raySplitContacts n (criticalRadius n) p a' c' := by
  obtain ⟨e, f, he, hmin⟩ := hs.exists_minimal_supportedBoundaryRay
    hn hV hinf hcenter hactive hstep hf htr j hY
  obtain ⟨a', c', -, hl, hrec⟩ := he.ray.exists_recurrent hn
  have ha' := he.of_limit hn hV hs htr hl
  have heq := eq_of_subset_of_ncard_le hl.rayBoundaryOffsets_subset (hmin a' c' ha')
    (finite_rayBoundaryOffsets_of_parallel_slices hV he.finite_heights)
  have hmin' (b d : ℕ → ℂ) (hb : SupportedBoundaryRay n p V Y S b d) :
      (rayBoundaryOffsets (criticalRadius n) p a').ncard ≤
        (rayBoundaryOffsets (criticalRadius n) p b).ncard := by
    rw [heq]
    exact hmin b d hb
  have hsplit := ha'.boundary_eq_split_of_minimal hn hV hs htr hmin'
  refine ⟨a', c', ha'.ray, ha'.finite_heights, ha'.height_class, ha'.boundary_heights,
    hsplit, hrec, fun {b d} hb ↦ ?_⟩
  have hb' := ha'.of_limit hn hV hs htr hb
  have hbeq := eq_of_subset_of_ncard_le hb.rayBoundaryOffsets_subset (hmin' b d hb')
    (finite_rayBoundaryOffsets_of_parallel_slices hV ha'.finite_heights)
  have hmin'' (u v : ℕ → ℂ) (hu : SupportedBoundaryRay n p V Y S u v) :
      (rayBoundaryOffsets (criticalRadius n) p b).ncard ≤
        (rayBoundaryOffsets (criticalRadius n) p u).ncard := by
    rw [hbeq]
    exact hmin' u v hu
  exact ⟨hbeq, (hb'.boundary_eq_split_of_minimal hn hV hs htr hmin'').symm.trans
    (hbeq.trans hsplit)⟩

end TDCSG.CriticalRadius
