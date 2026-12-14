/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.StripMarker

/-!
# Crossing components and excursions

Both markers have one crossing component per label. Mapping these components
into the comparison slab gives two functions. A full supply of distinct common
images forces both functions to be injective. Connectivity after edge deletion
then gives partial bijections. We transfer a finite component back to the
original graph by splitting paths at visits to marked vertices.
-/

@[expose] public section

open Relation Set Function

namespace TDCSG.CriticalRadius.StripMarker

variable {α β V : Type*} {link : ℤ → α → α → Prop}

private theorem saturated [Finite α] (f : α → β) (t : α ↪ β) (ht : range t ⊆ range f) :
    Injective f ∧ range f ⊆ range t := by
  have aux (a : α) : ∃ x, f x = t a := ht (mem_range_self a)
  choose p hp using aux
  have hi : Injective (f ∘ p) := by
    rw [show f ∘ p = ⇑t from funext hp]
    exact t.injective
  have hs := Finite.surjective_of_injective hi.of_comp
  refine ⟨hi.of_comp_right hs, ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, rfl⟩ := hs a
  exact ⟨b, (hp b).symm⟩

/-- If there are at least as many distinct larger crossing components as labels,
the two marker maps are injective and connectivity pairs every left label with
a unique right label. -/
theorem comparison [Finite α] (f g : α → β) (t : α ↪ β)
    (ht : range t ⊆ range f ∩ range g) :
    Injective f ∧ Injective g ∧ ∀ a, ∃ b, f a = g b := by
  obtain ⟨hf, hf'⟩ := saturated f t (ht.trans inter_subset_left)
  have hg := ht.trans inter_subset_right
  refine ⟨hf, (saturated g t hg).1, fun a ↦ ?_⟩
  obtain ⟨b, hb⟩ := hg (hf' (mem_range_self a))
  exact ⟨b, hb.symm⟩

/-- Any links that persist in the comparison slabs form partial bijections. -/
theorem chain_of_comparison [Finite α] (f g : ℤ → α → β) (t : ℤ → α ↪ β)
    (ht : ∀ i, range (t i) ⊆ range (f i) ∩ range (g i))
    (hs : ∀ i a b, link i a b → f i a = g i b) : Chain link := by
  have h (i : ℤ) := comparison (f i) (g i) (t i) (ht i)
  exact ⟨fun {i _ _ _} h₁ h₂ ↦ (h i).2.1 ((hs i _ _ h₁).symm.trans (hs i _ _ h₂)),
    fun {i _ _ _} h₁ h₂ ↦ (h i).1 ((hs i _ _ h₁).trans (hs i _ _ h₂).symm)⟩

/-- Reachability from a marked component through unmarked vertices. -/
inductive Excursion (E : V → V → Prop) (tag : V → Option (ℤ × α)) (x : ℤ × α) : V → Prop
  | start {v : V} (hv : tag v = some x) : Excursion E tag x v
  | step {v w : V} (p : Excursion E tag x v) (e : E v w) (hw : tag w = none) :
      Excursion E tag x w

/-- Split a path when it first returns to a marked vertex. Finite excursions
and a finite component of labels suffice for finiteness in the original graph. -/
theorem finite_lift {E : V → V → Prop} {tag : V → Option (ℤ × α)}
    (he : ∀ x, {v | Excursion E tag x v}.Finite)
    (hs : ∀ x y v w, Excursion E tag x v → E v w → tag w = some y →
      x = y ∨ Step link x y ∨ Step link y x)
    {x : ℤ × α} (hf : (component link x).Finite) {v : V} (hv : tag v = some x) :
    {w | ReflTransGen E v w}.Finite := by
  refine (hf.biUnion fun y _ ↦ he y).subset ?_
  intro w hw
  apply mem_iUnion₂.mpr
  change ∃ y, ∃ _ : y ∈ component link x, Excursion E tag y w
  change ReflTransGen E v w at hw
  induction hw with
  | refl => exact ⟨x, ReflTransGen.refl, .start hv⟩
  | @tail u z _ e ih =>
    obtain ⟨y, hy, p⟩ := ih
    cases hz : tag z with
    | none => exact ⟨y, hy, p.step e hz⟩
    | some b =>
      refine ⟨b, ?_, .start hz⟩
      rcases hs y b u z p e hz with rfl | h
      · exact hy
      · exact ReflTransGen.tail hy h

/-- Infinitely many deficient links give a marked vertex whose component in the
original graph is finite. Use symmetric adjacency for undirected components. -/
theorem Chain.finite_lift_of_infinite_defects [Finite α] (h : Chain link)
    {E : V → V → Prop} {tag : V → Option (ℤ × α)} (hv : ∀ x, ∃ v, tag v = some x)
    (he : ∀ x, {v | Excursion E tag x v}.Finite)
    (hs : ∀ x y v w, Excursion E tag x v → E v w → tag w = some y →
      x = y ∨ Step link x y ∨ Step link y x)
    (hd : {i | ∃ a, Terminal link (i, a)}.Infinite) :
    ∃ v, (∃ x, tag v = some x ∧ Terminal link x) ∧ {w | ReflTransGen E v w}.Finite := by
  obtain ⟨x, ht, hf⟩ := h.finite_of_infinite_defects hd
  obtain ⟨v, hv⟩ := hv x
  exact ⟨v, ⟨x, hv, ht⟩, finite_lift he hs hf hv⟩

end TDCSG.CriticalRadius.StripMarker

end
