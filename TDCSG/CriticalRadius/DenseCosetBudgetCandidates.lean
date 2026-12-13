/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetBudgetCandidates
import TDCSG.CriticalRadius.DenseHeight
import TDCSG.CriticalRadius.SmallShifts

/-!
# Finite candidates for dense coset covers

If a dense subgroup has a proper integer height, a subgroup of it that covers a bounded
infinite set by finitely many translates is dense. Thus the finite candidate construction
preserves density when it replaces a covering subgroup by a smaller one.
-/

@[expose] public section

open Complex Metric Set

namespace TDCSG.CriticalRadius

private theorem exists_infinite_bounded_intersection_of_coset_cover
    {H J : AddSubgroup ℂ} (hJ : J ≤ H) {S : Set ℂ} (hinf : S.Infinite)
    (hbounded : Bornology.IsBounded S) (B : Finset ℂ)
    (hcover : ∀ x ∈ S, ∃ b ∈ B, ∃ z : J, x = b + (z : ℂ)) :
    ∃ R : ℝ, {z : H | (z : ℂ) ∈ J ∧ ‖(z : ℂ)‖ ≤ R}.Infinite := by
  obtain ⟨R, hR⟩ := (hbounded.union B.finite_toSet.isBounded).subset_closedBall (0 : ℂ)
  refine ⟨R + R, fun hfin ↦ hinf ?_⟩
  refine (B.finite_toSet.image2 (fun b (z : H) ↦ b + (z : ℂ)) hfin).subset ?_
  intro x hx
  obtain ⟨b, hb, z, hz⟩ := hcover x hx
  have hxn : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hR (Or.inl hx))
  have hbn : ‖b‖ ≤ R := mem_closedBall_zero_iff.1 (hR (Or.inr hb))
  have hzn : ‖(z : ℂ)‖ ≤ R + R := by
    rw [show (z : ℂ) = x - b by rw [hz, add_sub_cancel_left]]
    exact (norm_sub_le _ _).trans (add_le_add hxn hbn)
  exact ⟨b, hb, ⟨z, hJ z.2⟩, ⟨z.2, hzn⟩, hz.symm⟩

/-- A subgroup of a dense subgroup with a proper integer height is dense if finitely many
of its cosets cover a bounded infinite set. -/
theorem dense_of_infinite_bounded_coset_cover_of_le {H J : AddSubgroup ℂ} (hJ : J ≤ H)
    (hdense : Dense (H : Set ℂ)) (h : H →+ ℤ)
    (hproper : ∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {S : Set ℂ} (hinf : S.Infinite) (hbounded : Bornology.IsBounded S) (A : Finset ℂ)
    (hcover : ∀ x ∈ S, ∃ b ∈ A, ∃ z : J, x = b + (z : ℂ)) : Dense (J : Set ℂ) := by
  by_contra hnd
  let j := AddSubgroup.inclusion hJ
  let k := h.comp j
  have hk (L : ℤ) (R : ℝ) : {z : J | |k z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite :=
    (hproper L R).preimage (f := j) fun x _ y _ heq ↦
      Subtype.ext (congrArg (fun z : H ↦ (z : ℂ)) heq)
  obtain ⟨w, B, K, _, hw, _, _, _, hK, hline, hB, _, _⟩ :=
    exists_line_cosets_of_not_dense_subset k hk hnd hinf hbounded
      (D := ⊤) (fun _ _ ↦ AddSubgroup.mem_top _) A hcover
  obtain ⟨R, hR⟩ := exists_infinite_bounded_intersection_of_coset_cover (hK.trans hJ)
    hinf hbounded B hB
  obtain ⟨_, x, y, _, hx, hy, _, _, _, _, hxy⟩ :=
    exists_height_ne_zero_and_noncollinear_ker_of_infinite hdense hproper hR
  have hcoord (z : ℂ) (hz : z ∈ K) : z = ((z / w).re : ℂ) * w := by
    calc
      z = (z / w) * w := (div_mul_cancel₀ _ hw).symm
      _ = ((z / w).re : ℂ) * w := by
        congr 1
        exact Complex.ext (ofReal_re _).symm (by simpa using hline ⟨z, hz⟩)
  apply hxy
  rw [show (x : ℂ) = _ from hcoord x hx, show (y : ℂ) = _ from hcoord y hy,
    mul_div_mul_right _ _ hw, ← ofReal_div, ofReal_im]

/-- Requiring a dense covering subgroup still leaves only the explicit finite candidate pools
for the representatives and generators. -/
theorem mem_cosetBudgetRadii_iff_dense_candidate_cover {n M : ℕ} (hn : n ≠ 0) {r : ℝ} :
    r ∈ cosetBudgetRadii n M (fun H ↦ Dense (H : Set ℂ)) ↔
      ∃ B ∈ (switchWordSums n M).powerset, ∃ D ∈ (cosetBudgetGenerators n M).powerset,
        ∃ h : AddSubgroup.closure (D : Set ℂ) →+ ℤ,
          B.card ≤ M ∧ Dense (AddSubgroup.closure (D : Set ℂ) : Set ℂ) ∧
          (∀ (L : ℤ) (R : ℝ), {z | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
          r ∈ cosetWalkRadii n B (AddSubgroup.closure (D : Set ℂ)) := by
  constructor
  · rintro ⟨A, H, h, hA, hdense, hproper, hr⟩
    obtain ⟨B, hB, D, hD, hcard, hJ, hwalk⟩ := exists_cosetBudget_candidate_cover hn hA hr
    let j := AddSubgroup.inclusion hJ
    refine ⟨B, Finset.mem_powerset.2 hB, D, Finset.mem_powerset.2 hD, h.comp j, hcard,
      ?_, fun L R ↦ ?_, hwalk⟩
    · obtain ⟨p, a, _, hinf, hcover, _, hactive, _⟩ := hwalk
      refine dense_of_infinite_bounded_coset_cover_of_le hJ hdense h hproper hinf ?_ B ?_
      · refine (isBounded_closedBall (x := p) (r := r)).subset ?_
        rintro _ ⟨i, rfl⟩
        exact mem_closedBall.2 ((dist_comm _ _).trans_le (hactive i))
      · rintro _ ⟨i, rfl⟩
        exact hcover i
    · exact (hproper L R).preimage (f := j) fun x _ y _ hxy ↦
        Subtype.ext (congrArg (fun z : H ↦ (z : ℂ)) hxy)
  · rintro ⟨B, _, D, _, h, hB, hPJ, hproper, hr⟩
    exact ⟨B, AddSubgroup.closure (D : Set ℂ), h, hB, hPJ, hproper, hr⟩

end TDCSG.CriticalRadius
