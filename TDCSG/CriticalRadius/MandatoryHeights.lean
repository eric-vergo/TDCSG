/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SliceRelation
import TDCSG.CriticalRadius.WidthIndependence

/-!
# Boundary heights shared by critical parallel slice walks

The positive width relation on a critical walk determines a finite set of heights
with positive rational weights. At a transcendental critical radius, every other
critical parallel slice walk in the same height class has these boundary heights
and the same normalized relation.
-/

public section

namespace TDCSG.CriticalRadius

open Complex IntermediateField Set
open scoped Real

/-- A finite support of strictly positive rational weights with algebraic weighted
width sum. Only the values of the weights on the given support are constrained. -/
structure IsNormalizedWidthSupport (R Y : ℝ) (S : Finset ℝ) (q : ℝ → ℚ) : Prop where
  height : ∀ z ∈ S, IsAlgebraic ℚ (z - Y)
  pos : ∀ z ∈ S, z ^ 2 < R ^ 2
  weight : ∀ z ∈ S, 0 < q z
  sum : ∑ z ∈ S, q z = 1
  alg : IsAlgebraic ℚ (∑ z ∈ S, (q z : ℝ) * √(R ^ 2 - z ^ 2))

namespace IsNormalizedWidthSupport

variable {R Y : ℝ} {S T : Finset ℝ} {q b : ℝ → ℚ}

/-- A normalized support contains at least one height. -/
theorem nonempty (hs : IsNormalizedWidthSupport R Y S q) : S.Nonempty := by
  by_contra h
  have hsum := hs.sum
  simp [Finset.not_nonempty_iff_eq_empty.mp h] at hsum

/-- The weighted width sum on a normalized support is strictly positive. -/
theorem sum_pos (hs : IsNormalizedWidthSupport R Y S q) :
    0 < ∑ z ∈ S, (q z : ℝ) * √(R ^ 2 - z ^ 2) :=
  Finset.sum_pos (fun z hz ↦ mul_pos (Rat.cast_pos.mpr (hs.weight z hz))
    (Real.sqrt_pos.mpr (sub_pos.mpr (hs.pos z hz)))) hs.nonempty

private theorem sum_extend {U : Finset ℝ} (hTU : T ⊆ U) (f g : ℝ → ℝ) :
    (∑ z : U, (if (z : ℝ) ∈ T then f z else 0) * g z) = ∑ z ∈ T, f z * g z := by
  rw [Finset.sum_coe_sort U (fun z ↦ (if z ∈ T then f z else 0) * g z)]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  have he : U.filter (· ∈ T) = T := by
    ext z
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h ↦ ⟨hTU h, h⟩⟩
  rw [he]

/-- Compare coefficients on different finite supports by extending both lists by
zero on their union. -/
theorem coeff_eq (hs : IsNormalizedWidthSupport R Y S q)
    (hR : 0 < R) (htr : ¬ IsAlgebraic ℚ R) {c : ℝ → ℝ}
    (ht : ∀ z ∈ T, IsAlgebraic ℚ (z - Y)) (hp : ∀ z ∈ T, z ^ 2 < R ^ 2)
    (hc : ∀ z ∈ T, IsAlgebraic ℚ (c z))
    (halg : IsAlgebraic ℚ (∑ z ∈ T, c z * √(R ^ 2 - z ^ 2))) {x : ℝ} (hx : x ∈ T) :
    c x = ((∑ z ∈ T, c z * √(R ^ 2 - z ^ 2)) / ∑ z ∈ S, (q z : ℝ) * √(R ^ 2 - z ^ 2)) *
      (if x ∈ S then (q x : ℝ) else 0) := by
  let U := S ∪ T
  let w (z : ℝ) := √(R ^ 2 - z ^ 2)
  let f (z : U) := if (z : ℝ) ∈ S then (q z : ℝ) else 0
  let g (z : U) := if (z : ℝ) ∈ T then c z else 0
  let a (z : U) := (z : ℝ) - Y
  have hi : Function.Injective a := fun _ _ he ↦ Subtype.ext (sub_left_inj.mp he)
  have ha (z : U) : IsAlgebraic ℚ (a z) :=
    (Finset.mem_union.mp z.property).elim (hs.height z) (ht z)
  have hz (z : U) : 0 < R ^ 2 - (z : ℝ) ^ 2 :=
    sub_pos.mpr ((Finset.mem_union.mp z.property).elim (hs.pos z) (hp z))
  have hsq (z : U) : w z ^ 2 + (Y + a z) ^ 2 = R ^ 2 := by
    simp only [w, a, add_sub_cancel, Real.sq_sqrt (hz z).le, sub_add_cancel]
  have hfa (z : U) : IsAlgebraic ℚ (f z) := by
    unfold f
    split
    · exact isAlgebraic_ratCast ℚ _
    · exact isAlgebraic_zero
  have hf (z : U) : 0 ≤ f z := by
    unfold f
    split
    · exact Rat.cast_nonneg.mpr (hs.weight z ‹_›).le
    · exact le_rfl
  have hga (z : U) : IsAlgebraic ℚ (g z) := by
    unfold g
    split
    · exact hc z ‹_›
    · exact isAlgebraic_zero
  have he : ∑ z : U, f z * w z = ∑ z ∈ S, (q z : ℝ) * w z :=
    sum_extend (Finset.subset_union_left (s₁ := S) (s₂ := T)) (fun z ↦ (q z : ℝ)) w
  have he' : ∑ z : U, g z * w z = ∑ z ∈ T, c z * w z :=
    sum_extend (Finset.subset_union_right (s₁ := S) (s₂ := T)) c w
  have heq := width_coeff_eq_mul (w := fun z : U ↦ w z) hR htr hi ha
    (fun z ↦ Real.sqrt_pos.mpr (hz z)) hsq hfa hf
    (he.symm ▸ hs.sum_pos) (he.symm ▸ hs.alg) hga (he'.symm ▸ halg)
    ⟨x, Finset.mem_union_right _ hx⟩
  rw [he, he'] at heq
  simpa only [f, g, ite_eq_left hx] using heq

/-- Every algebraic combination of widths in the same height class with algebraic
value vanishes off a normalized support at a transcendental radius. -/
theorem coeff_eq_zero_of_notMem (hs : IsNormalizedWidthSupport R Y S q)
    (hR : 0 < R) (htr : ¬ IsAlgebraic ℚ R) {c : ℝ → ℝ}
    (ht : ∀ z ∈ T, IsAlgebraic ℚ (z - Y)) (hp : ∀ z ∈ T, z ^ 2 < R ^ 2)
    (hc : ∀ z ∈ T, IsAlgebraic ℚ (c z))
    (halg : IsAlgebraic ℚ (∑ z ∈ T, c z * √(R ^ 2 - z ^ 2)))
    {x : ℝ} (hx : x ∈ T) (hxs : x ∉ S) : c x = 0 := by
  rw [coeff_eq hs hR htr ht hp hc halg hx, ite_eq_right hxs, mul_zero]

private theorem subset (hs : IsNormalizedWidthSupport R Y S q)
    (ht : IsNormalizedWidthSupport R Y T b) (hR : 0 < R) (htr : ¬ IsAlgebraic ℚ R) :
    T ⊆ S := by
  intro z hz
  by_contra h
  have he := coeff_eq_zero_of_notMem hs hR htr ht.height ht.pos
    (fun z _ ↦ isAlgebraic_ratCast ℚ (b z)) ht.alg hz h
  exact (Rat.cast_pos.mpr (ht.weight z hz) : 0 < (b z : ℝ)).ne' he

/-- At a transcendental radius the normalized support and its weights are unique
within a given height class. -/
theorem unique (hs : IsNormalizedWidthSupport R Y S q)
    (ht : IsNormalizedWidthSupport R Y T b) (hR : 0 < R) (htr : ¬ IsAlgebraic ℚ R) :
    S = T ∧ ∀ z ∈ S, q z = b z := by
  have he : S = T := Finset.Subset.antisymm (subset ht hs hR htr) (subset hs ht hR htr)
  subst T
  let t := (∑ z ∈ S, (b z : ℝ) * √(R ^ 2 - z ^ 2)) / ∑ z ∈ S, (q z : ℝ) * √(R ^ 2 - z ^ 2)
  have heq (z : ℝ) (hz : z ∈ S) : (b z : ℝ) = t * q z := by
    rw [coeff_eq hs hR htr ht.height ht.pos
      (fun z _ ↦ isAlgebraic_ratCast ℚ (b z)) ht.alg hz, ite_eq_left hz]
  have ht' := Finset.sum_congr rfl heq
  rw [← Finset.mul_sum, ← Rat.cast_sum, ← Rat.cast_sum, hs.sum, ht.sum,
    Rat.cast_one, mul_one] at ht'
  refine ⟨rfl, fun z hz ↦ ?_⟩
  have hz' := heq z hz
  rw [← ht', one_mul] at hz'
  exact_mod_cast hz'.symm

end IsNormalizedWidthSupport

variable {n : ℕ} (hn : n ≠ 0) {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ}
  (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
  (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
  (hstep : ∀ i, ∃ k : ℕ,
    exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
  (hf : (range fun i ↦ ((a i - p) / V).im).Finite)

include hn hV hinf hcenter hactive hstep hf

/-- A parallel slice walk of infinite range at the critical radius supplies a normalized
support from its boundary heights in the class of any one of its heights. -/
theorem exists_normalized_width_support_of_parallel_slices
    {Y : ℝ} (j : ℕ) (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) :
    ∃ (S : Finset ℝ) (q : ℝ → ℚ), IsNormalizedWidthSupport (criticalRadius n) Y S q ∧
      ∀ z ∈ S, z ∈ boundarySliceHeights (criticalRadius n) p V a := by
  obtain ⟨T, q, hT, hq, hsum, _, halg⟩ :=
    exists_pos_isAlgebraic_convex_boundary_slice_width_of_parallel_slices
      hn hV hinf hcenter hactive hstep hf
  let S := T.filter fun z ↦ 0 < q z
  have hs : S ⊆ T := Finset.filter_subset _ _
  have hz (z : ℝ) (ht : z ∈ T) (hs : z ∉ S) : q z = 0 :=
    le_antisymm (le_of_not_gt fun hp ↦ hs (Finset.mem_filter.mpr ⟨ht, hp⟩)) (hq z)
  have hb (z : ℝ) (h : z ∈ S) : z ∈ boundarySliceHeights (criticalRadius n) p V a :=
    (hT z (hs h)).1
  refine ⟨S, q, ⟨?_, fun z h ↦ (hT z (hs h)).2, fun _ h ↦ (Finset.mem_filter.mp h).2,
    (Finset.sum_subset hs hz).trans hsum, ?_⟩, hb⟩
  · intro z h
    obtain ⟨i, rfl⟩ := (boundarySliceHeights_subset_recurrentSliceHeights (hb z h)).exists
    have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
    simpa only [sub_add_sub_cancel] using
      (isAlgebraic_sub_slice_heights hn (p := p) hVa hcenter hstep i j).add hY
  · rw [Finset.sum_subset hs (fun z ht h ↦ by rw [hz z ht h, Rat.cast_zero, zero_mul])]
    exact halg

/-- Every critical parallel slice walk in a fixed height class approaches the boundary
arbitrarily late on each height of the normalized support for that class. -/
theorem IsNormalizedWidthSupport.subset_boundarySliceHeights_of_parallel_slices
    {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
    (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) :
    ∀ z ∈ S, z ∈ boundarySliceHeights (criticalRadius n) p V a := by
  obtain ⟨T, b, ht, hb⟩ := exists_normalized_width_support_of_parallel_slices
    hn hV hinf hcenter hactive hstep hf j hY
  have hR : 0 < criticalRadius n :=
    lt_of_le_of_ne (dist_nonneg.trans (hactive j)) (fun h ↦ htr (h ▸ isAlgebraic_zero))
  rw [(IsNormalizedWidthSupport.unique hs ht hR htr).1]
  exact hb

/-- At a transcendental critical radius one nonempty finite set of boundary heights
is shared by all infinite parallel slice walks with algebraically differing reference
heights. The phase and the line direction may vary. -/
theorem exists_mandatory_heights_of_parallel_slices
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ) :
    ∃ (S : Finset ℝ) (q : ℝ → ℚ), S.Nonempty ∧
      IsNormalizedWidthSupport (criticalRadius n) (((a j - p) / V).im) S q ∧
      (∀ z ∈ S, z ∈ boundarySliceHeights (criticalRadius n) p V a) ∧
      ∀ {p' V' : ℂ}, ‖V'‖ = 1 → ∀ {a' c' : ℕ → ℂ}, (range a').Infinite →
        (∀ i, c' i ∈ ({leftCenter, rightCenter} : Set ℂ)) →
        (∀ i, dist p' (a' i) ≤ criticalRadius n) →
        (∀ i, ∃ k : ℕ,
          exp (-(2 * π * I / n)) ^ k * (a' (i + 1) - a' i) = c' (i + 1) - c' i) →
        (range fun i ↦ ((a' i - p') / V').im).Finite →
        ∀ k, IsAlgebraic ℚ (((a' k - p') / V').im - ((a j - p) / V).im) →
          ∀ z ∈ S, z ∈ boundarySliceHeights (criticalRadius n) p' V' a' := by
  obtain ⟨S, q, hs, hb⟩ := exists_normalized_width_support_of_parallel_slices
    hn hV hinf hcenter hactive hstep hf j
    (show IsAlgebraic ℚ (((a j - p) / V).im - ((a j - p) / V).im) by
      rw [sub_self]
      exact isAlgebraic_zero)
  refine ⟨S, q, hs.nonempty, hs, hb, ?_⟩
  intro p' V' hV' a' c' hinf' hcenter' hactive' hstep' hf' k hk
  exact IsNormalizedWidthSupport.subset_boundarySliceHeights_of_parallel_slices
    hn hV' hinf' hcenter' hactive' hstep' hf' hs htr k hk

end TDCSG.CriticalRadius
