/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.LocalEscape
public import TDCSG.ForMathlib.LabelDisplacements
import TDCSG.CriticalRadius.LineWalk
import TDCSG.CriticalRadius.SmallGenerators

/-!
# Critical switch walks with few labelled transitions

A finite labelling of an infinite-range critical walk forces algebraicity if there is at
most one more transition than visited label. Two extra transitions suffice unless the
walk lies on finitely many parallel lines. Taking labels to be blocks gives the same
criteria for word complexity, even when counting only blocks that recur infinitely often.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- At a transcendental critical radius there is a uniform window length for each finite
alphabet. In every such window of every injective ray, each labelling gives at least two
more distinct transitions than visited labels. The labels are indexed within the window. -/
theorem exists_window_many_label_transitions {n : ℕ} (hn : n ≠ 0)
    (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (ι : Type*) [Finite ι] :
    ∃ m : ℕ, ∀ {p : ℂ} {a c : ℕ → ℂ}, IsSwitchRay n (criticalRadius n) p a c →
      ∀ (j : ℕ) (l : ℕ → ι), (l '' Iic m).ncard + 2 ≤
        (labelTransition (fun i ↦ a (j + i)) l '' Iio m).ncard := by
  obtain ⟨m, hm⟩ := exists_window_escaping_family_cosets hn htr ι
  refine ⟨m, ?_⟩
  intro p a c h j l
  obtain ⟨b, D, hf, hcard, hcover⟩ := exists_label_generators (fun i ↦ a (j + i)) l
    (IsLowerSet.Iic m) ((finite_Iio m).image _)
  change D.ncard + (l '' Iic m).ncard ≤
    (labelTransition (fun i ↦ a (j + i)) l '' Iio m).ncard + 1 at hcard
  by_contra! hs
  obtain ⟨H, f, hp, hD⟩ := exists_proper_height_of_ncard_le_two hf (by omega)
  obtain ⟨i, hi, hmiss⟩ := hm h j (fun _ ↦ H) b (fun _ ↦ f) (fun _ ↦ hp)
  exact hmiss (l i) (hcover H hD i hi)

private theorem finite_range_of_finite_tail {α : Type*} {u : ℕ → α} {N : ℕ}
    (h : (range fun i ↦ u (N + i)).Finite) : (range u).Finite := by
  refine (((finite_Iio N).image u).union h).subset ?_
  rintro _ ⟨i, rfl⟩
  rcases lt_or_ge i N with hi | hi
  · exact .inl ⟨i, hi, rfl⟩
  · exact .inr ⟨i - N, congrArg u (Nat.add_sub_of_le hi)⟩

section Walk

variable {n : ℕ} (hn : n ≠ 0) {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
  (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
  (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
  (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
  {ι : Type*}

include hn hinf hcenter hactive hstep

/-- With at most two more transitions than labels, transcendence requires equality and
puts all centres carrying the same label on a common line parallel to a fixed direction. -/
theorem isAlgebraic_criticalRadius_or_parallel_slices_of_sparse_labels {l : ℕ → ι}
    (hl : (range l).Finite)
    (hcount : (range (labelTransition a l)).ncard ≤ (range l).ncard + 2) :
    IsAlgebraic ℚ (criticalRadius n) ∨
      (range (labelTransition a l)).ncard = (range l).ncard + 2 ∧
        ∃ V : ℂ, ‖V‖ = 1 ∧ (range fun i ↦ ((a i - p) / V).im).Finite ∧
          ∀ i j, l i = l j → ((a i - p) / V).im = ((a j - p) / V).im := by
  by_cases halg : IsAlgebraic ℚ (criticalRadius n)
  · exact .inl halg
  have hE := finite_range_labelTransition hl (finite_range_switch_displacement hn hcenter hstep)
  obtain ⟨b, D, hf, hcard, hcover⟩ :=
    exists_label_generators a l isLowerSet_univ (hE.subset (image_subset_range _ _))
  simp only [mem_univ, ofPred_true, image_univ] at hcard
  have hno : ¬ ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧ D ⊆ H := by
    rintro ⟨H, h, hp, hD⟩
    apply halg
    refine isAlgebraic_criticalRadius_of_finite_coset_cover hn (hl.image b).toFinset H h hp
      hinf (fun i ↦ ?_) hcenter hactive hstep
    exact ⟨b (l i), (hl.image b).mem_toFinset.2 ⟨_, mem_range_self i, rfl⟩,
      ⟨_, hcover H hD i (mem_univ i)⟩, (add_sub_cancel _ _).symm⟩
  have hlarge : 2 < D.ncard :=
    lt_of_not_ge fun h ↦ hno (exists_proper_height_of_ncard_le_two hf h)
  obtain ⟨V, hV, hline⟩ :=
    (exists_proper_height_or_line_of_ncard_le_three hf (by omega)).resolve_left hno
  let g : ℂ →+ ℝ := { toFun := fun z ↦ (z / V).im
                      map_zero' := by simp
                      map_add' := by intro x y; rw [add_div, add_im] }
  let y (s : ι) := ((b s - p) / V).im
  have he (i : ℕ) : ((a i - p) / V).im = y (l i) := by
    have hm : ((a i - b (l i)) / V).im = 0 := hcover g.ker hline i (mem_univ i)
    rw [show a i - p = a i - b (l i) + (b (l i) - p) by abel, add_div, add_im, hm, zero_add]
  refine .inr ⟨by omega, V, hV, (hl.image y).subset ?_, fun i j h ↦ by rw [he, he, h]⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨_, mem_range_self i, (he i).symm⟩

/-- A critical walk with at most one more transition than label forces algebraicity. -/
theorem isAlgebraic_criticalRadius_of_sparse_labels {l : ℕ → ι} (hl : (range l).Finite)
    (hcount : (range (labelTransition a l)).ncard ≤ (range l).ncard + 1) :
    IsAlgebraic ℚ (criticalRadius n) := by
  apply (isAlgebraic_criticalRadius_or_parallel_slices_of_sparse_labels
    hn hinf hcenter hactive hstep hl (by omega)).resolve_right
  rintro ⟨he, _⟩
  omega

/-- For a word determining the displacements, an increase of at most one in the number
of blocks between two consecutive lengths forces algebraicity. -/
theorem isAlgebraic_criticalRadius_of_sparse_word_blocks {u : ℕ → ι} (δ : ι → ℂ)
    (hu : (range u).Finite) (hδ : ∀ i, δ (u i) = a (i + 1) - a i) {k : ℕ}
    (hcount : (range (wordBlock u (k + 1))).ncard ≤ (range (wordBlock u k)).ncard + 1) :
    IsAlgebraic ℚ (criticalRadius n) := by
  exact isAlgebraic_criticalRadius_of_sparse_labels hn hinf hcenter hactive hstep
    (finite_range_wordBlock hu k)
    ((ncard_range_labelTransition_wordBlock_le δ hu hδ k).trans hcount)

/-- The consecutive block criterion applied to the displacement word itself. -/
theorem isAlgebraic_criticalRadius_of_sparse_displacement_blocks {k : ℕ}
    (hcount : (range (wordBlock (fun i ↦ a (i + 1) - a i) (k + 1))).ncard ≤
      (range (wordBlock (fun i ↦ a (i + 1) - a i) k)).ncard + 1) :
    IsAlgebraic ℚ (criticalRadius n) := by
  exact isAlgebraic_criticalRadius_of_sparse_word_blocks hn hinf hcenter hactive hstep id
    (finite_range_switch_displacement hn hcenter hstep) (fun _ ↦ rfl) hcount

/-- Counting only blocks that occur infinitely often, growth by at most two forces
algebraicity or a cover of the whole walk by finitely many parallel lines. -/
theorem isAlgebraic_criticalRadius_or_parallel_slices_of_sparse_recurrent_blocks
    {u : ℕ → ι} (δ : ι → ℂ) (hu : (range u).Finite) (hδ : ∀ i, δ (u i) = a (i + 1) - a i)
    {k : ℕ} (hcount : (recurrentBlocks u (k + 1)).ncard ≤ (recurrentBlocks u k).ncard + 2) :
    IsAlgebraic ℚ (criticalRadius n) ∨
      (recurrentBlocks u (k + 1)).ncard = (recurrentBlocks u k).ncard + 2 ∧
        ∃ V : ℂ, ‖V‖ = 1 ∧ (range fun i ↦ ((a i - p) / V).im).Finite := by
  obtain ⟨M, hM⟩ := exists_tail_range_wordBlock_eq_recurrentBlocks hu k
  obtain ⟨L, hL⟩ := exists_tail_range_wordBlock_eq_recurrentBlocks hu (k + 1)
  let N := max M L
  let v (i : ℕ) := u (N + i)
  let b (i : ℕ) := a (N + i)
  let d (i : ℕ) := c (N + i)
  have hv : (range v).Finite := hu.subset (range_comp_subset_range (N + ·) u)
  have hb : (range b).Infinite := fun h ↦ hinf (finite_range_of_finite_tail (N := N) h)
  have hδ' (i : ℕ) : δ (v i) = b (i + 1) - b i := hδ (N + i)
  have hle := ncard_range_labelTransition_wordBlock_le δ hv hδ' k
  rw [← hM N (le_max_left _ _), ← hL N (le_max_right _ _)] at hcount ⊢
  rcases isAlgebraic_criticalRadius_or_parallel_slices_of_sparse_labels
      hn (a := b) (c := d) hb (fun i ↦ hcenter (N + i)) (fun i ↦ hactive (N + i))
      (fun i ↦ hstep (N + i)) (finite_range_wordBlock hv k) (hle.trans hcount) with
    halg | ⟨he, V, hV, hfin, _⟩
  · exact .inl halg
  exact .inr ⟨le_antisymm hcount (he ▸ hle), V, hV, finite_range_of_finite_tail (N := N) hfin⟩

/-- Growth by at most one in the recurrent block count forces algebraicity. -/
theorem isAlgebraic_criticalRadius_of_sparse_recurrent_blocks {u : ℕ → ι} (δ : ι → ℂ)
    (hu : (range u).Finite) (hδ : ∀ i, δ (u i) = a (i + 1) - a i)
    {k : ℕ} (hcount : (recurrentBlocks u (k + 1)).ncard ≤ (recurrentBlocks u k).ncard + 1) :
    IsAlgebraic ℚ (criticalRadius n) := by
  apply (isAlgebraic_criticalRadius_or_parallel_slices_of_sparse_recurrent_blocks
    hn hinf hcenter hactive hstep δ hu hδ (k := k) (by omega)).resolve_right
  rintro ⟨he, _⟩
  omega

end Walk

end TDCSG.CriticalRadius

end
