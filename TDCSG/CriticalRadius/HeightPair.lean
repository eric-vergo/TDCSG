/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.PairWidths
import TDCSG.CriticalRadius.SliceWidthField
import TDCSG.ForMathlib.PairRadicals
import TDCSG.ForMathlib.WidthValuation
import Mathlib.Tactic.LinearCombination

/-!
# The squared radius in the field of one height

On an infinite critical walk with finitely many parallel slices and transcendental
radius, the squared radius is rational in a visited height over the real algebraic
numbers exactly when two circle points in that height class have algebraic displacement.
One can take positive and negative boundary heights whose half-widths have algebraic sum.
-/

public section

namespace TDCSG.CriticalRadius

open Complex IntermediateField Set
open scoped Real

local notation "K" => (algebraicClosure ℚ ℝ)

private theorem exists_affine_halfWidth_of_pos_relation {r Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ}
    (hY : Transcendental K Y)
    (hdiff : ∀ z ∈ S, IsAlgebraic ℚ (z - Y)) (hlt : ∀ z ∈ S, z ^ 2 < r ^ 2)
    (hpos : 0 < ∑ z ∈ S, (q z : ℝ) * √(r ^ 2 - z ^ 2))
    (halg : IsAlgebraic ℚ (∑ z ∈ S, (q z : ℝ) * √(r ^ 2 - z ^ 2)))
    (y : ℝ) (hy : IsAlgebraic ℚ (y - Y)) (hylt : y ^ 2 < r ^ 2)
    (hm : √(r ^ 2 - y ^ 2) ∈ K⟮Y⟯) :
    ∃ d f : K, √(r ^ 2 - y ^ 2) = algebraMap K ℝ d * Y + algebraMap K ℝ f := by
  let a (i : S) : K := ⟨i - Y, mem_algebraicClosure_iff.mpr (hdiff i i.property)⟩
  let w (i : S) := √(r ^ 2 - (i : ℝ) ^ 2)
  let Q (i : S) : K := ⟨q i, mem_algebraicClosure_iff.mpr (isAlgebraic_ratCast ℚ (q i))⟩
  let C : K := ⟨_, mem_algebraicClosure_iff.mpr halg⟩
  let b : K := ⟨y - Y, mem_algebraicClosure_iff.mpr hy⟩
  have hw (i : S) : w i ^ 2 + (Y + algebraMap K ℝ (a i)) ^ 2 = r ^ 2 := by
    change √(r ^ 2 - (i : ℝ) ^ 2) ^ 2 + (Y + (i - Y)) ^ 2 = _
    rw [add_sub_cancel, Real.sq_sqrt (sub_nonneg.mpr (hlt i i.property).le), sub_add_cancel]
  have hsum : ∑ i : S, algebraMap K ℝ (Q i) * w i = algebraMap K ℝ C :=
    Finset.sum_coe_sort _ (fun i : ℝ ↦ (q i : ℝ) * √(r ^ 2 - i ^ 2))
  have hC : C ≠ 0 := fun h ↦ hpos.ne' (congrArg Subtype.val h)
  refine exists_affine_of_circle_relation (b := b) hY hw hsum hC ?_ hm
  change √(r ^ 2 - y ^ 2) ^ 2 + (Y + (y - Y)) ^ 2 = _
  rw [add_sub_cancel, Real.sq_sqrt (sub_nonneg.mpr hylt.le), sub_add_cancel]

open Polynomial in
private theorem isAlgebraic_sub_or_add_of_affine_widths {Y y z u v : ℝ}
    (hY : Transcendental K Y) (hy : IsAlgebraic ℚ (y - Y)) (hz : IsAlgebraic ℚ (z - Y))
    {d f g h : K} (hu : u = algebraMap K ℝ d * Y + algebraMap K ℝ f)
    (hv : v = algebraMap K ℝ g * Y + algebraMap K ℝ h)
    (hsq : u ^ 2 + y ^ 2 = v ^ 2 + z ^ 2) :
    IsAlgebraic ℚ (v - u) ∨ IsAlgebraic ℚ (u + v) := by
  let a : K := ⟨y - Y, mem_algebraicClosure_iff.mpr hy⟩
  let b : K := ⟨z - Y, mem_algebraicClosure_iff.mpr hz⟩
  -- Comparing the quadratic coefficients shows that the slopes agree up to sign.
  let P : K[X] := C (d ^ 2 - g ^ 2) * X ^ 2 + C (2 * (d * f - g * h + a - b)) * X +
    C (f ^ 2 - h ^ 2 + a ^ 2 - b ^ 2)
  have hP : aeval Y P = 0 := by
    rw [hu, hv] at hsq
    simp only [P, map_add, map_mul, map_pow, map_sub, map_ofNat, aeval_C, aeval_X]
    simp only [IntermediateField.algebraMap_apply, a, b] at hsq ⊢
    linear_combination hsq
  have hcoef := congrArg (fun p : K[X] ↦ p.coeff 2) (transcendental_iff.mp hY P hP)
  have he : d ^ 2 = g ^ 2 := by
    simp only [P, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hcoef
    simpa [sub_eq_zero] using hcoef
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · left
    rw [hu, hv, he, add_sub_add_left_eq_sub]
    exact mem_algebraicClosure_iff.mp (sub_mem h.property f.property)
  · right
    have heq : u + v = algebraMap K ℝ f + algebraMap K ℝ h := by
      rw [hu, hv, he, map_neg]
      ring
    rw [heq]
    exact mem_algebraicClosure_iff.mp (add_mem f.property h.property)

variable {n : ℕ} (hn : n ≠ 0)
  {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
  (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
  (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
  (hstep : ∀ i, ∃ k : ℕ,
    exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
  (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
  (hr : Transcendental ℚ (criticalRadius n)) (j : ℕ)

include hn hV hinf hcenter hactive hstep hf hr

private theorem exists_boundary_pair_of_sq_mem_adjoin_slice_height
    (hmem : criticalRadius n ^ 2 ∈ K⟮((a j - p) / V).im⟯) :
    ∃ y ∈ boundarySliceHeights (criticalRadius n) p V a,
    ∃ z ∈ boundarySliceHeights (criticalRadius n) p V a,
      0 < y ∧ z < 0 ∧ y ^ 2 < criticalRadius n ^ 2 ∧ z ^ 2 < criticalRadius n ^ 2 ∧
      IsAlgebraic ℚ (√(criticalRadius n ^ 2 - y ^ 2) + √(criticalRadius n ^ 2 - z ^ 2)) := by
  let r := criticalRadius n
  let Y := ((a j - p) / V).im
  have hY : Transcendental K Y :=
    (transcendental_of_isAlgebraic_sub_slice_height hn hV hinf hcenter hactive hstep hf j
      (y := Y) (by simp only [Y, sub_self]; exact isAlgebraic_zero)
      hr).algebraicClosure
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
  have hdiff (t : ℝ) (ht : t ∈ boundarySliceHeights r p V a) : IsAlgebraic ℚ (t - Y) := by
    obtain ⟨i, rfl⟩ := (boundarySliceHeights_subset_recurrentSliceHeights ht).exists
    exact isAlgebraic_sub_slice_heights hn hVa hcenter hstep i j
  let F := (K⟮Y⟯).restrictScalars ℚ
  have hF (x : ℝ) (hx : IsAlgebraic ℚ x) : x ∈ F :=
    (K⟮Y⟯).algebraMap_mem ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  have hsq (t : ℝ) (ht : t ∈ boundarySliceHeights r p V a) (_ : t ^ 2 < r ^ 2) :
      r ^ 2 - t ^ 2 ∈ F := by
    have htF : t ∈ F := by
      simpa only [sub_add_cancel] using F.add_mem (hF _ (hdiff t ht)) (mem_adjoin_simple_self K Y)
    exact F.sub_mem hmem (F.pow_mem htF 2)
  -- Take a positive and a negative boundary height with half-widths in K(Y).
  obtain ⟨y, hy, hylt, hym, hypos⟩ := exists_boundary_slice_width_mem_of_transcendental
    hn hV hinf hcenter hactive hstep hf F hF hsq hr one_ne_zero
  obtain ⟨z, hz, hzlt, hzm, hzneg⟩ := exists_boundary_slice_width_mem_of_transcendental
    hn hV hinf hcenter hactive hstep hf F hF hsq hr (neg_ne_zero.mpr one_ne_zero)
  rw [one_mul] at hypos
  rw [neg_one_mul, neg_pos] at hzneg
  refine ⟨y, hy, z, hz, hypos, hzneg, hylt, hzlt, ?_⟩
  obtain ⟨S, q, hS, _, _, hpos, halg⟩ :=
    exists_pos_isAlgebraic_convex_boundary_slice_width_of_parallel_slices
      hn hV hinf hcenter hactive hstep hf
  have haff := exists_affine_halfWidth_of_pos_relation hY
    (fun t ht ↦ hdiff t (hS t ht).1) (fun t ht ↦ (hS t ht).2) hpos halg
  obtain ⟨d, f, hu⟩ := haff y (hdiff y hy) hylt hym
  obtain ⟨g, h, hv⟩ := haff z (hdiff z hz) hzlt hzm
  have huy : √(r ^ 2 - y ^ 2) ^ 2 + y ^ 2 = r ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hylt.le), sub_add_cancel]
  have hvz : √(r ^ 2 - z ^ 2) ^ 2 + z ^ 2 = r ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hzlt.le), sub_add_cancel]
  refine (isAlgebraic_sub_or_add_of_affine_widths hY (hdiff y hy) (hdiff z hz)
    hu hv (huy.trans hvz.symm)).resolve_left fun hvu ↦ ?_
  -- An algebraic difference would give a pair in the same open half-plane.
  have hzy : IsAlgebraic ℚ (z - y) := by
    simpa only [sub_sub_sub_cancel_right] using (hdiff z hz).sub (hdiff y hy)
  obtain ⟨_, hneg, _⟩ := opposite_signs_of_boundary_pair_of_parallel_slices
    hn hV hinf hcenter hactive hstep hf hr j (hdiff y hy) hzy hvu huy hvz
      (fun h ↦ (hzneg.trans hypos).ne' (congrArg Prod.snd h))
  exact hneg.not_ge (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

omit hactive hr in
private theorem exists_displacement_of_boundary_pair
    {y z : ℝ} (hy : y ∈ boundarySliceHeights (criticalRadius n) p V a)
    (hz : z ∈ boundarySliceHeights (criticalRadius n) p V a)
    (hypos : 0 < y) (hzneg : z < 0)
    (hylt : y ^ 2 < criticalRadius n ^ 2) (hzlt : z ^ 2 < criticalRadius n ^ 2)
    (hsum : IsAlgebraic ℚ (√(criticalRadius n ^ 2 - y ^ 2) + √(criticalRadius n ^ 2 - z ^ 2))) :
    ∃ u y v z : ℝ, IsAlgebraic ℚ (y - ((a j - p) / V).im) ∧
      IsAlgebraic ℚ (z - y) ∧ IsAlgebraic ℚ (v - u) ∧
      u ^ 2 + y ^ 2 = criticalRadius n ^ 2 ∧ v ^ 2 + z ^ 2 = criticalRadius n ^ 2 ∧
      (u, y) ≠ (v, z) := by
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
  obtain ⟨i, hi⟩ := (boundarySliceHeights_subset_recurrentSliceHeights hy).exists
  obtain ⟨k, hk⟩ := (boundarySliceHeights_subset_recurrentSliceHeights hz).exists
  let w (x : ℝ) := √(criticalRadius n ^ 2 - x ^ 2)
  refine ⟨-w y, y, w z, z, ?_, ?_, ?_, ?_, ?_,
    fun h ↦ (hzneg.trans hypos).ne' (congrArg Prod.snd h)⟩
  · rw [← hi]
    exact isAlgebraic_sub_slice_heights hn hVa hcenter hstep i j
  · rw [← hk, ← hi]
    exact isAlgebraic_sub_slice_heights hn hVa hcenter hstep k i
  · rw [sub_neg_eq_add, add_comm]
    exact hsum
  · dsimp only [w]
    rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hylt.le), sub_add_cancel]
  · dsimp only [w]
    rw [Real.sq_sqrt (sub_nonneg.mpr hzlt.le), sub_add_cancel]

/-- The squared critical radius belongs to the field of a visited height over the
real algebraic numbers if and only if two distinct circle points in the corresponding
height class have algebraic displacement. -/
theorem sq_mem_adjoin_slice_height_iff_exists_algebraic_displacement :
    criticalRadius n ^ 2 ∈ K⟮((a j - p) / V).im⟯ ↔
      ∃ u y v z : ℝ, IsAlgebraic ℚ (y - ((a j - p) / V).im) ∧
      IsAlgebraic ℚ (z - y) ∧ IsAlgebraic ℚ (v - u) ∧
      u ^ 2 + y ^ 2 = criticalRadius n ^ 2 ∧ v ^ 2 + z ^ 2 = criticalRadius n ^ 2 ∧
      (u, y) ≠ (v, z) := by
  constructor
  · intro hmem
    obtain ⟨y, hy, z, hz, hypos, hzneg, hylt, hzlt, hsum⟩ :=
      exists_boundary_pair_of_sq_mem_adjoin_slice_height
        hn hV hinf hcenter hactive hstep hf hr j hmem
    exact exists_displacement_of_boundary_pair hn hV hinf hcenter hstep hf j hy hz
      hypos hzneg hylt hzlt hsum
  rintro ⟨u, y, v, z, hy, hzy, hvu, huy, hvz, hne⟩
  obtain ⟨hyz, huv, _⟩ := opposite_signs_of_boundary_pair_of_parallel_slices
    hn hV hinf hcenter hactive hstep hf hr j hy hzy hvu huy hvz hne
  have hytr := transcendental_of_isAlgebraic_sub_slice_height
    hn hV hinf hcenter hactive hstep hf j hy hr
  have hmem := (sq_mem_and_eq_or_eq_of_circle_pair K hytr.algebraicClosure
    (mem_algebraicClosure_iff.mpr hvu) (mem_algebraicClosure_iff.mpr hzy)
    (fun h ↦ huv.not_ge (h.symm ▸ mul_self_nonneg u))
    (fun h ↦ hyz.not_ge (h.symm ▸ mul_self_nonneg y)) huy hvz).1
  let Y := ((a j - p) / V).im
  have hle : K⟮y⟯ ≤ K⟮Y⟯ := by
    apply adjoin_simple_le_iff.mpr
    have hm : y - Y ∈ K⟮Y⟯ := (K⟮Y⟯).algebraMap_mem ⟨_, mem_algebraicClosure_iff.mpr hy⟩
    simpa only [sub_add_cancel] using add_mem hm (mem_adjoin_simple_self K Y)
  exact hle hmem

/-- Field membership is witnessed by actual boundary heights of opposite signs
with positive half-widths whose sum is algebraic. -/
theorem sq_mem_adjoin_slice_height_iff_exists_boundary_pair :
    criticalRadius n ^ 2 ∈ K⟮((a j - p) / V).im⟯ ↔
      ∃ y ∈ boundarySliceHeights (criticalRadius n) p V a,
      ∃ z ∈ boundarySliceHeights (criticalRadius n) p V a,
      0 < y ∧ z < 0 ∧ y ^ 2 < criticalRadius n ^ 2 ∧ z ^ 2 < criticalRadius n ^ 2 ∧
      IsAlgebraic ℚ (√(criticalRadius n ^ 2 - y ^ 2) + √(criticalRadius n ^ 2 - z ^ 2)) := by
  refine ⟨exists_boundary_pair_of_sq_mem_adjoin_slice_height
    hn hV hinf hcenter hactive hstep hf hr j, ?_⟩
  rintro ⟨y, hy, z, hz, hypos, hzneg, hylt, hzlt, hsum⟩
  exact (sq_mem_adjoin_slice_height_iff_exists_algebraic_displacement
    hn hV hinf hcenter hactive hstep hf hr j).mpr
    (exists_displacement_of_boundary_pair hn hV hinf hcenter hstep hf j hy hz
      hypos hzneg hylt hzlt hsum)

end TDCSG.CriticalRadius
