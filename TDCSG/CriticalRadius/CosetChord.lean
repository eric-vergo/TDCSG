/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetThreshold
public import TDCSG.CriticalRadius.OrbitSphere
public import TDCSG.CriticalRadius.SliceChord
import TDCSG.CriticalRadius.CosetWalk
import TDCSG.CriticalRadius.LineDichotomy
import TDCSG.CriticalRadius.LineField

/-!
# Cyclotomic squares and algebraic chords from bounded coset walks

At the critical radius, an attained bounded coset certificate yields either three
cyclotomic contacts or a walk on finitely many lines.
-/

public section

open Complex Metric Set
open scoped ComplexConjugate Real

namespace TDCSG.CriticalRadius

/-- An attained bounded coset certificate forces the squared critical radius into the
cyclotomic field or yields an algebraic chord at the critical radius. -/
theorem sq_mem_cyclotomicField_or_hasAlgebraicChord_of_mem_boundedCosetRadii {n : ℕ}
    (hn : n ≠ 0) (hb : criticalRadius n ∈ boundedCosetRadii n) :
    (criticalRadius n : ℂ) ^ 2 ∈ cyclotomicField n ∨ HasAlgebraicChord n (criticalRadius n) := by
  classical
  obtain ⟨M, hpref⟩ := hb
  obtain ⟨p, a, c, l, H, h, b, hproper, hinf, hc, hactive, hstep, hcover⟩ :=
    exists_infinite_switch_walk_of_bounded_coset_prefixes hn hpref
  let A := Finset.univ.image b
  have hcoset (i : ℕ) : ∃ q ∈ A, ∃ z : H, a i = q + (z : ℂ) :=
    ⟨b (l i), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      ⟨a i - b (l i), hcover i⟩, (add_sub_cancel _ _).symm⟩
  by_cases hdense : Dense (H : Set ℂ)
  · left
    obtain ⟨q, b, d, hb, hd, hb₀, hd₀, hbd, hq, hqb, hqd⟩ :=
      exists_three_contacts_criticalRadius_of_coset_walk hn A H h hdense hproper hinf hcoset
        hc hactive hstep
    let K := cyclotomicField n
    have hconj : ∀ ⦃z : ℂ⦄, z ∈ K → conj z ∈ K := fun _ hz ↦ conj_mem_cyclotomicField hz
    have hdouble {z : ℂ} (hz : z ∈ Algebra.adjoin ℤ ({Letter.factor n .a} : Set ℂ)) :
        2 * z ∈ K := mem_cyclotomicField_of_mem_twiceRotationRing ⟨z, hz, rfl⟩
    have hqK : q ∈ K := center_mem_of_three_points hconj K.zero_mem (hdouble hb) (hdouble hd)
      (mul_ne_zero (by norm_num) hb₀).symm (mul_ne_zero (by norm_num) hd₀).symm
      (fun he ↦ hbd (mul_left_cancel₀ (by norm_num) he))
      (mem_sphere.mpr (by simpa only [dist_eq_norm, zero_sub, norm_neg] using hq))
      (mem_sphere.mpr (by rwa [dist_comm, dist_eq_norm]))
      (mem_sphere.mpr (by rwa [dist_comm, dist_eq_norm]))
    simpa only [dist_eq_norm, sub_zero, hq] using ofReal_dist_sq_mem hconj hqK K.zero_mem
  · right
    have hbounded : Bornology.IsBounded (range a) := isBounded_closedBall.subset (by
      rintro _ ⟨i, rfl⟩
      exact mem_closedBall.mpr ((dist_comm _ _).trans_le (hactive i)))
    obtain ⟨w, B, J, -, hw, -, -, -, hJ, hB, -, -⟩ :=
      exists_line_cosets_of_not_dense h hproper hdense hinf hbounded
        (D := ⊤) (subset_univ _) A (by rintro _ ⟨i, rfl⟩; exact hcoset i)
    have hline : CoveredByLines (range a) := by
      refine ⟨B.image (fun q ↦ (q, w)), fun x hx ↦ ?_⟩
      obtain ⟨q, hq, z, rfl⟩ := hB x hx
      refine ⟨(q, w), Finset.mem_image_of_mem _ hq, ((z : ℂ) / w).re, ?_⟩
      have hz : (((z : ℂ) / w).re : ℂ) = (z : ℂ) / w := by
        simpa only [hJ z, ofReal_zero, zero_mul, add_zero] using re_add_im ((z : ℂ) / w)
      rw [hz, div_mul_cancel₀ _ hw]
    obtain ⟨V, a', c', hV, hValg, hinf', hc', hactive', hstep', hf, -⟩ :=
      exists_parallel_slice_walk_of_finite_line_cover hn hinf hc hactive hstep hline
    apply HasAlgebraicSliceWalk.hasAlgebraicChord
    refine ⟨p, V, a', c', hV, hValg, hinf', hc', hactive', hstep', hf, fun i ↦ ?_⟩
    exact (isAlgebraic_criticalRadius_iff_isAlgebraic_slice_height
      hn hV hinf' hc' hactive' hstep' hf i).mp
      (isAlgebraic_criticalRadius_of_mem_boundedCosetRadii ⟨M, hpref⟩)

end TDCSG.CriticalRadius
