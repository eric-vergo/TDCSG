/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.WidthContacts
import TDCSG.CriticalRadius.SliceWidthField
import TDCSG.ForMathlib.PairRadicals

/-!
# Opposite signs for pairs of boundary points

Assume the critical radius is transcendental and an infinite critical switch walk
visits only finitely many parallel slices. Consider two distinct points on the circle
with algebraic coordinate differences and heights differing algebraically from one
visited height. Both heights occur as limiting boundary contacts. The points lie in
opposite open quadrants, so their squared distance exceeds twice the squared radius.
-/

public section

namespace TDCSG.CriticalRadius

open Complex IntermediateField Set
open scoped Real

local notation "K" => (algebraicClosure ℚ ℝ)

private theorem eq_of_sq_eq_of_isAlgebraic_sub {x y : ℝ} (hx : Transcendental ℚ x)
    (h : IsAlgebraic ℚ (y - x)) (hsq : y ^ 2 = x ^ 2) : y = x := by
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right fun he ↦ hx ?_
  have heq : x = -(y - x) / 2 := by rw [he]; ring
  rw [heq]
  exact mem_algebraicClosure_iff.mp ((K).div_mem
    (neg_mem (mem_algebraicClosure_iff.mpr h)) (ofNat_mem K 2))

private theorem isAlgebraic_of_weighted_differences {S : Finset ℝ} {q : ℝ → ℚ} {w : ℝ → ℝ}
    {x : ℝ} (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i ∈ S, q i = 1)
    (halg : IsAlgebraic ℚ (∑ i ∈ S, (q i : ℝ) * w i))
    (hdiff : ∀ i ∈ S, 0 < q i → IsAlgebraic ℚ (w i - x)) : IsAlgebraic ℚ x := by
  have hm : ∑ i ∈ S, (q i : ℝ) * (w i - x) ∈ K := by
    refine (K).sum_mem fun i hi ↦ ?_
    rcases (hq i).eq_or_lt with he | h
    · rw [← he, Rat.cast_zero, zero_mul]
      exact (K).zero_mem
    · exact mem_algebraicClosure_iff.mpr ((isAlgebraic_ratCast ℚ (q i)).mul (hdiff i hi h))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Rat.cast_sum, hsum,
    Rat.cast_one, one_mul] at hm
  simpa only [sub_sub_cancel] using halg.sub (mem_algebraicClosure_iff.mp hm)

variable {n : ℕ} (hn : n ≠ 0)
  {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
  (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
  (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
  (hstep : ∀ i, ∃ k : ℕ,
    exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
  (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
  (hr : Transcendental ℚ (criticalRadius n)) (j : ℕ) {u y v z : ℝ}
  (hy : IsAlgebraic ℚ (y - ((a j - p) / V).im)) (hzy : IsAlgebraic ℚ (z - y))

include hn hV hinf hcenter hactive hstep hf hr hy hzy

/-- On an infinite critical walk with finitely many parallel slices and transcendental
radius, two distinct points on the boundary with algebraic displacement and heights
differing algebraically from a visited height force physical orbit contacts at both heights.
The points lie in opposite open quadrants. -/
theorem sliceWidthContacts_of_boundary_pair_of_parallel_slices
    (hvu : IsAlgebraic ℚ (v - u))
    (huy : u ^ 2 + y ^ 2 = criticalRadius n ^ 2) (hvz : v ^ 2 + z ^ 2 = criticalRadius n ^ 2)
    (hne : (u, y) ≠ (v, z)) :
    y ∈ boundarySliceHeights (criticalRadius n) p V a ∧
    z ∈ boundarySliceHeights (criticalRadius n) p V a ∧
    (∃ b d, IsSliceWidthContact n (criticalRadius n) p V a c y b d) ∧
    (∃ b d, IsSliceWidthContact n (criticalRadius n) p V a c z b d) ∧
    y * z < 0 ∧ u * v < 0 ∧ 2 * criticalRadius n ^ 2 < (v - u) ^ 2 + (z - y) ^ 2 := by
  have hTy := transcendental_of_isAlgebraic_sub_slice_height
    hn hV hinf hcenter hactive hstep hf j hy hr
  have hTu : Transcendental ℚ u := by
    intro hu
    refine hr (isAlgebraic_criticalRadius_of_isAlgebraic_sq_sub_slice_height
      hn hV hinf hcenter hactive hstep hf j hy ?_)
    rw [← huy, add_sub_cancel_right]
    exact hu.pow 2
  have hvu₀ : v ≠ u := by
    intro he
    rw [he] at hvz
    have hz := eq_of_sq_eq_of_isAlgebraic_sub hTy hzy (add_left_cancel (hvz.trans huy.symm))
    exact hne (Prod.ext he.symm hz.symm)
  have hzy₀ : z ≠ y := by
    intro he
    rw [he] at hvz
    exact hvu₀ (eq_of_sq_eq_of_isAlgebraic_sub hTu hvu (add_right_cancel (hvz.trans huy.symm)))
  let r := criticalRadius n
  let F := sliceWidthField r y
  obtain ⟨hF, hrF, hyF⟩ := sliceWidthField_le_iff.mp (le_refl F)
  obtain ⟨hrK, hpair⟩ := sq_mem_and_eq_or_eq_of_circle_pair K hTy.algebraicClosure
    (mem_algebraicClosure_iff.mpr hvu) (mem_algebraicClosure_iff.mpr hzy) hvu₀ hzy₀ huy hvz
  have hle : F ≤ (K⟮y⟯).restrictScalars ℚ :=
    sliceWidthField_le_iff.mpr ⟨fun _ h ↦
      (K⟮y⟯).algebraMap_mem ⟨_, mem_algebraicClosure_iff.mpr h⟩, hrK, mem_adjoin_simple_self K y⟩
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
  have hdiff (t : ℝ) (ht : t ∈ boundarySliceHeights r p V a) : IsAlgebraic ℚ (t - y) := by
    obtain ⟨i, rfl⟩ := (boundarySliceHeights_subset_recurrentSliceHeights ht).exists
    simpa only [sub_sub_sub_cancel_right] using
      (isAlgebraic_sub_slice_heights hn (p := p) hVa hcenter hstep i j).sub hy
  have hsq (t : ℝ) (ht : t ∈ boundarySliceHeights r p V a) (_ : t ^ 2 < r ^ 2) :
      r ^ 2 - t ^ 2 ∈ F := by
    have htF : t ∈ F := by
      simpa only [sub_add_cancel] using F.add_mem (hF _ (hdiff t ht)) hyF
    exact F.sub_mem hrF (F.pow_mem htF 2)
  let w (t : ℝ) := √(r ^ 2 - t ^ 2)
  have htwo (t : ℝ) (ht : t ∈ boundarySliceHeights r p V a) (ht' : t ^ 2 < r ^ 2)
      (hw : w t ∈ F) : t = y ∨ t = z := by
    refine hpair (mem_algebraicClosure_iff.mpr (hdiff t ht)) (hle hw) ?_
    dsimp only [w]
    rw [Real.sq_sqrt (sub_nonneg.mpr ht'.le), sub_add_cancel]
  -- Contacts on both sides of the origin must use the two distinct candidate heights.
  have hcontact (σ : ℝ) (hσ : σ ≠ 0) :
      ∃ t, (t = y ∨ t = z) ∧ 0 < σ * t ∧ t ∈ boundarySliceHeights r p V a ∧
        ∃ b d, IsSliceWidthContact n r p V a c t b d := by
    obtain ⟨t, ht, hlt, hw, hsign⟩ := exists_boundary_slice_width_mem_of_transcendental
      hn hV hinf hcenter hactive hstep hf F hF hsq hr hσ
    refine ⟨t, htwo t ht hlt hw, hsign, ht,
      exists_sliceWidthContact_of_halfWidth_mem hn hV hinf hcenter hactive hstep hf ht j ?_⟩
    rwa [← sliceWidthField_eq_of_isAlgebraic_sub r hy]
  obtain ⟨t, ht, hneg, htz⟩ := hcontact (-y) (neg_ne_zero.mpr hTy.ne_zero)
  rw [neg_mul, neg_pos] at hneg
  have he : t = z := ht.resolve_left fun h ↦ hneg.not_ge (h.symm ▸ mul_self_nonneg y)
  subst t
  obtain ⟨s, hs, hpos, hsy⟩ := hcontact y hTy.ne_zero
  have he : s = y := hs.resolve_right fun h ↦ hneg.not_ge (h ▸ hpos.le)
  subst s
  -- If the horizontal signs agree, all positively weighted widths differ from |u|
  -- by algebraic numbers. The normalized relation then makes |u| algebraic.
  have huv : u * v < 0 := by
    by_contra! h
    have hd : IsAlgebraic ℚ (|v| - |u|) := by
      rcases mul_nonneg_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rwa [abs_of_nonneg hu, abs_of_nonneg hv]
      · rw [abs_of_nonpos hu, abs_of_nonpos hv, neg_sub_neg, ← neg_sub]
        exact hvu.neg
    obtain ⟨S, q, hS, hq, hsum, _, halg⟩ :=
      exists_pos_isAlgebraic_convex_boundary_slice_width_of_parallel_slices
        hn hV hinf hcenter hactive hstep hf
    have hmem := halfWidth_mem_sliceWidthField_of_pos_weight (x := y)
      (fun t ht ↦ hdiff t (hS t ht).1) (fun t _ ↦ hq t) halg
    have hu : IsAlgebraic ℚ |u| := by
      refine isAlgebraic_of_weighted_differences (w := w) hq hsum halg fun t ht hq' ↦ ?_
      dsimp only [w, r]
      rcases htwo t (hS t ht).1 (hS t ht).2 (hmem t ht hq') with he | he
      · rw [he, ← huy, add_sub_cancel_right, Real.sqrt_sq_eq_abs, sub_self]
        exact isAlgebraic_zero
      · rw [he, ← hvz, add_sub_cancel_right, Real.sqrt_sq_eq_abs]
        exact hd
    exact hTu (.of_pow (n := 2) (by decide) (by simpa only [sq_abs] using hu.pow 2))
  exact ⟨hsy.1, htz.1, hsy.2, htz.2, hneg, huv, by nlinarith only [huy, hvz, hneg, huv]⟩

/-- A pair as above must have opposite signs in both coordinates and chord length
strictly greater than the side of an inscribed square. -/
theorem opposite_signs_of_boundary_pair_of_parallel_slices
    (hvu : IsAlgebraic ℚ (v - u))
    (huy : u ^ 2 + y ^ 2 = criticalRadius n ^ 2) (hvz : v ^ 2 + z ^ 2 = criticalRadius n ^ 2)
    (hne : (u, y) ≠ (v, z)) :
    y * z < 0 ∧ u * v < 0 ∧ 2 * criticalRadius n ^ 2 < (v - u) ^ 2 + (z - y) ^ 2 := by
  obtain ⟨_, _, _, _, h⟩ := sliceWidthContacts_of_boundary_pair_of_parallel_slices
    hn hV hinf hcenter hactive hstep hf hr j hy hzy hvu huy hvz hne
  exact h

/-- An algebraic squared chord length suffices in place of an algebraic difference
of longitudinal coordinates. -/
theorem opposite_signs_of_algebraic_chord_of_parallel_slices
    (hd : IsAlgebraic ℚ ((v - u) ^ 2 + (z - y) ^ 2))
    (huy : u ^ 2 + y ^ 2 = criticalRadius n ^ 2) (hvz : v ^ 2 + z ^ 2 = criticalRadius n ^ 2)
    (hne : (u, y) ≠ (v, z)) :
    y * z < 0 ∧ u * v < 0 ∧ 2 * criticalRadius n ^ 2 < (v - u) ^ 2 + (z - y) ^ 2 := by
  have hvu : IsAlgebraic ℚ (v - u) :=
    .of_pow (n := 2) (by decide) (by simpa only [add_sub_cancel_right] using hd.sub (hzy.pow 2))
  exact opposite_signs_of_boundary_pair_of_parallel_slices
    hn hV hinf hcenter hactive hstep hf hr j hy hzy hvu huy hvz hne

end TDCSG.CriticalRadius
