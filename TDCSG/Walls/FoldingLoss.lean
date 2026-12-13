/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Folding
public import TDCSG.Walls.PenrosePeriods

/-!
# Finite side information never suffices for exact recovery

Even restricted to the doubled middle-level vertices, every choice of
charts takes only finitely many values. The source is unbounded.
-/

@[expose] public section

open Metric Set
open scoped Pointwise

namespace TDCSG.Five.Label

private theorem finite_displacements (k : ℕ) (R : ℝ) :
    ((penroseSide k - penroseSide k) ∩ closedBall 0 R).Finite := by
  obtain ⟨δ, hδ, hs⟩ := (penroseSide_delone_meyer k).2.2
  obtain ⟨t, -, ht, hc⟩ := (isCompact_closedBall (0 : ℂ) R).finite_cover_balls
    (half_pos hδ)
  let U (x : ℂ) := (penroseSide k - penroseSide k) ∩ ball x (δ / 2)
  have hu (x : ℂ) : (U x).Subsingleton := by
    rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩
    by_contra hne
    have hh := hs p hp q hq hne
    rw [← dist_eq_norm] at hh
    linarith [dist_triangle p x q, mem_ball.mp hp', mem_ball.mp hq', dist_comm x q]
  refine (ht.biUnion (fun x _ ↦ (hu x).finite)).subset ?_
  rintro p ⟨hp, hp'⟩
  obtain ⟨x, hx, h⟩ := mem_iUnion₂.mp (hc hp')
  exact mem_iUnion₂.mpr ⟨x, hx, hp, h⟩

private theorem infinite_centres (k : ℕ) :
    ((fun p : ℂ ↦ 2 * p) '' deepVertices (penroseSide k)).Infinite := by
  intro hf
  obtain ⟨R, hR, hb⟩ := hf.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  let x := ((R + 3 : ℝ) : ℂ)
  obtain ⟨p, hp, hh⟩ := deep_cover k x
  have hp' := hb (mem_image_of_mem (fun p : ℂ ↦ 2 * p) hp)
  rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_two] at hp'
  have hx : ‖x‖ = R + 3 := by
    rw [show x = ((R + 3 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg]
    positivity
  linarith [norm_sub_norm_le x p]

/-- Folded values on all doubled deep vertices form a finite set for any selector. -/
theorem finite_foldChart_centres {k : ℕ} {r : ℝ}
    (a : ℂ → Label) (ha : ∀ x, FoldValid k r (a x) x) :
    ((fun x ↦ foldChart (a x) x) ''
      ((fun p : ℂ ↦ 2 * p) '' deepVertices (penroseSide k))).Finite := by
  have hw : ({2, 3} : Set ℤ).Finite := by simp
  refine (((finite_displacements k (r / 2)).prod hw).image
    (fun c ↦ 2 * c.1 + (2 * (c.2 : ℂ) - 5))).subset ?_
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  obtain ⟨hd, hm, hr⟩ := ha (2 * p)
  rw [← mul_sub, norm_mul, Complex.norm_two] at hr
  refine ⟨(p - proj (a (2 * p)), weight (a (2 * p))),
    ⟨⟨Set.sub_mem_sub hp.1 hm, ?_⟩, hd⟩, ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    linarith
  · simp only [foldChart, mul_sub]

/-- No rule for tie-breaking and no finite side register can prevent an infinite
collision. This requires no regularity or measurability of either rule. -/
theorem foldChart_infinite_fiber {ι : Type*} [Finite ι] {k : ℕ} {r : ℝ}
    (a : ℂ → Label) (ha : ∀ x, FoldValid k r (a x) x) (tag : ℂ → ι) :
    ∃ y : ℂ, ∃ i : ι, {x : ℂ | foldChart (a x) x = y ∧ tag x = i}.Infinite := by
  by_contra! h
  apply infinite_centres k
  have ht := (finite_foldChart_centres a ha).prod (Set.finite_univ (α := ι))
  refine (ht.biUnion (fun t _ ↦ h t.1 t.2)).subset ?_
  intro x hx
  exact mem_iUnion₂.mpr ⟨(foldChart (a x) x, tag x),
    ⟨mem_image_of_mem _ hx, mem_univ _⟩, rfl, rfl⟩

/-- A countable register suffices, without any restriction on the chart choice. -/
theorem foldChart_addressed_injective (a : ℂ → Label) :
    Function.Injective (fun x ↦ (foldChart (a x) x, a x)) := by
  intro x y h
  simpa using congrArg (fun p : ℂ × Label ↦ unfoldChart p.2 p.1) h

theorem countable_fold_addresses : Countable Label := by infer_instance

end TDCSG.Five.Label

end
