/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.PlanarRank

/-!
# Uniform escape from varying cosets

A compact set with empty interior and a finite step set determine a
uniform size bound for walks in a fixed number of cosets. Neither the
representatives nor the dense group with proper height have to be fixed.
-/

@[expose] public section

open Set

namespace TDCSG.CriticalRadius.PlanarRank

variable {ι : Type*} [Finite ι] {K D : Set ℂ}

private def realizable (T : Set (ℂ × ι × ι)) : Prop :=
  ∃ (H : AddSubgroup ℂ) (h : H →+ ℤ) (b : ι → ℂ), Dense (H : Set ℂ) ∧ ProperHeight h ∧
    ∀ t ∈ T, t.1 + b t.2.1 - b t.2.2 ∈ H

private theorem bound_table (hc : IsCompact K) (hi : interior K = ∅)
    {T : Set (ℂ × ι × ι)} (hf : T.Finite) (ht : realizable T) :
    ∃ B : ℕ, ∀ (x : ℕ → ℂ) (s : ℕ → ι), range x ⊆ K →
      (∀ i, (x (i + 1) - x i, s i, s (i + 1)) ∈ T) →
      (range x).Finite ∧ (range x).ncard ≤ B := by
  obtain ⟨H, h, b, hd, hp, ht'⟩ := ht
  let e (i : ι) := Homeomorph.subRight (b i)
  let Z := sections (fun _ ↦ K) e
  have hz : IsCompact Z := compact_sections fun _ ↦ hc
  have hz' : interior Z = ∅ := empty_sections (fun _ ↦ hc) (fun _ ↦ hi)
  let f (t : ℂ × ι × ι) := t.1 + b t.2.1 - b t.2.2
  have hs : f '' T ⊆ H := image_subset_iff.mpr fun t h ↦ ht' t h
  obtain ⟨B, hb⟩ := uniform_of_height hz hz' hd hp (hf.image f) hs
  refine ⟨B * (range b).ncard, fun x s hx he ↦ ?_⟩
  let y (i : ℕ) := x i - b (s i)
  have hy : range y ⊆ Z := by
    rintro _ ⟨i, rfl⟩
    exact mem_iUnion.mpr ⟨s i, mem_image_of_mem _ (hx (mem_range_self i))⟩
  obtain ⟨hyf, hyb⟩ := hb y hy fun i ↦
    ⟨_, he i, by simp only [f, y]; abel⟩
  let g (z : ℂ × ℂ) := z.1 + z.2
  have hsub : range x ⊆ g '' (range y ×ˢ range b) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨(y i, b (s i)), ⟨mem_range_self i, mem_range_self _⟩, sub_add_cancel ..⟩
  have hp' := hyf.prod (finite_range b)
  refine ⟨(hp'.image g).subset hsub,
    ((ncard_le_ncard hsub (hp'.image g)).trans (ncard_image_le hp')).trans ?_⟩
  rw [ncard_prod]
  exact Nat.mul_le_mul_right _ hyb

/-- The bound depends only on the compact set, allowed steps and number of
labels. Pad a finite walk by zero steps to apply the result to finite paths. -/
theorem uniform_cosets (ι : Type*) [Finite ι] (hc : IsCompact K)
    (hi : interior K = ∅) (hf : D.Finite) :
    ∃ B : ℕ, ∀ (x : ℕ → ℂ) (s : ℕ → ι), range x ⊆ K → (∀ i, x (i + 1) - x i ∈ D) →
      ∀ {H : AddSubgroup ℂ} {h : H →+ ℤ}, Dense (H : Set ℂ) → ProperHeight h →
      ∀ b : ι → ℂ, (∀ i, x i - b (s i) ∈ H) →
      (range x).Finite ∧ (range x).ncard ≤ B := by
  let U := D ×ˢ (univ : Set (ι × ι))
  let S := {T ∈ 𝒫 U | realizable T}
  have hu : U.Finite := hf.prod finite_univ
  let : Finite S := hu.powerset.sep _
  choose B hb using fun T : S ↦ bound_table hc hi (hu.subset T.2.1) T.2.2
  obtain ⟨A, ha⟩ := (finite_range B).bddAbove
  refine ⟨A, fun x s hx he H h hd hp b hm ↦ ?_⟩
  let T := range fun i ↦ (x (i + 1) - x i, s i, s (i + 1))
  have ht : T ∈ S := by
    refine ⟨mem_powerset (range_subset_iff.mpr fun i ↦ ⟨he i, mem_univ _⟩),
      H, h, b, hd, hp, ?_⟩
    rintro _ ⟨i, rfl⟩
    convert H.sub_mem (hm (i + 1)) (hm i) using 1
    dsimp only
    abel
  obtain ⟨hxf, hxb⟩ := hb ⟨T, ht⟩ x s hx fun i ↦ mem_range_self i
  exact ⟨hxf, hxb.trans (ha (mem_range_self _))⟩

end TDCSG.CriticalRadius.PlanarRank

end
