/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Relation

/-!
# Partial bijections between consecutive markers

Index the crossing components of each marker by the same finite type. Two labels
at consecutive markers are linked if their components connect in the intervening
slab. If links are partial bijections, more missing outgoing edges than labels
force a finite connected component, regardless of the distances between defects.
-/

@[expose] public section

open Relation Set

namespace TDCSG.CriticalRadius.StripMarker

variable {α : Type*} {link : ℤ → α → α → Prop}

/-- A sequence of partial bijections of the labels. -/
structure Chain (link : ℤ → α → α → Prop) : Prop where
  next : ∀ {i a b c}, link i a b → link i a c → b = c
  prev : ∀ {i a b c}, link i a c → link i b c → a = b

/-- One step towards increasing marker indices. -/
def Step (link : ℤ → α → α → Prop) (x y : ℤ × α) : Prop :=
  y.1 = x.1 + 1 ∧ link x.1 x.2 y.2

/-- The connected component with paths allowed to move in either direction. -/
def component (link : ℤ → α → α → Prop) (x : ℤ × α) : Set (ℤ × α) :=
  {y | ReflTransGen (fun v w ↦ Step link v w ∨ Step link w v) x y}

/-- A label without a successor on the right. -/
def Terminal (link : ℤ → α → α → Prop) (x : ℤ × α) : Prop :=
  ∀ b, ¬link x.1 x.2 b

variable {x y z : ℤ × α}

private theorem Chain.right_unique (h : Chain link) (ha : Step link x y) (hb : Step link x z) :
    y = z :=
  Prod.ext (ha.1.trans hb.1.symm) (h.next ha.2 hb.2)

/-- Every path from a terminal label can be traversed backwards by increasing steps. -/
theorem Chain.to_terminal (h : Chain link) (hx : Terminal link x) (hy : y ∈ component link x) :
    ReflTransGen (Step link) y x := by
  change ReflTransGen _ _ _ at hy
  induction hy with
  | refl => exact .refl
  | @tail v w _ e ih =>
    rcases e with e | e
    · rcases ih.cases_head with rfl | ⟨u, eu, hu⟩
      · exact (hx _ e.2).elim
      · rwa [h.right_unique e eu]
    · exact ih.head e

private theorem Chain.terminal_unique (h : Chain link) (hy : Terminal link y)
    (hz : Terminal link z) (hxy : ReflTransGen (Step link) x y)
    (hxz : ReflTransGen (Step link) x z) : y = z := by
  induction hxy using ReflTransGen.head_induction_on with
  | refl =>
    rcases hxz.cases_head with h | ⟨u, e, -⟩
    · exact h
    · exact (hy _ e.2).elim
  | head e _ ih =>
    rcases hxz.cases_head with rfl | ⟨u, eu, hu⟩
    · exact (hz _ e.2).elim
    · apply ih
      rwa [h.right_unique e eu]

private theorem height_le (h : ReflTransGen (Step link) x y) : x.1 ≤ y.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => rw [e.1]; omega

private theorem cross {i : ℤ} (h : ReflTransGen (Step link) x y) (hlo : x.1 ≤ i)
    (hhi : i ≤ y.1) : ∃ a, ReflTransGen (Step link) (i, a) y := by
  induction h with
  | refl =>
    obtain rfl := hlo.antisymm hhi
    exact ⟨_, .refl⟩
  | @tail v w _ e ih =>
    by_cases hv : i ≤ v.1
    · obtain ⟨a, ha⟩ := ih hv
      exact ⟨a, ha.tail e⟩
    · have he := e.1
      have : i = w.1 := by omega
      subst i
      exact ⟨_, .refl⟩

private theorem Chain.cross_of_infinite [Finite α] (h : Chain link) (hx : Terminal link x)
    (hi : (component link x).Infinite) {i : ℤ} (hle : i ≤ x.1) :
    ∃ a, ReflTransGen (Step link) (i, a) x := by
  by_contra hn
  apply hi
  refine ((finite_Icc i x.1).biUnion fun j _ ↦
    (finite_univ (α := α)).image (Prod.mk j)).subset ?_
  intro y hy
  have hp := h.to_terminal hx hy
  have hlo : i ≤ y.1 := le_of_not_gt fun ht ↦ hn (cross hp ht.le hle)
  exact mem_iUnion₂.mpr ⟨y.1, ⟨hlo, height_le hp⟩, y.2, mem_univ _, rfl⟩

/-- More missing outgoing edges than labels force a finite component. Even several
missing edges at one marker count separately. -/
theorem Chain.finite_component [Fintype α] (h : Chain link) (s : Finset (ℤ × α))
    (ht : ∀ x ∈ s, Terminal link x) (hc : Fintype.card α < s.card) :
    ∃ x ∈ s, (component link x).Finite := by
  by_contra! hi
  obtain ⟨i, hi'⟩ := ((s.finite_toSet).image Prod.fst).bddBelow
  have aux (x : s) := h.cross_of_infinite (ht _ x.prop) (hi _ x.prop)
    (hi' (mem_image_of_mem Prod.fst x.prop))
  choose a ha using aux
  obtain ⟨x, y, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by rwa [Fintype.card_coe])
  exact hn (Subtype.ext (h.terminal_unique (ht _ x.prop) (ht _ y.prop) (ha x)
    (by rw [he]; exact ha y)))

/-- No recurrence or spacing hypothesis on the deficient links is needed. -/
theorem Chain.finite_of_infinite_defects [Finite α] (h : Chain link)
    (hd : {i | ∃ a, Terminal link (i, a)}.Infinite) :
    ∃ x, Terminal link x ∧ (component link x).Finite := by
  let := Fintype.ofFinite α
  have hi : {x | Terminal link x}.Infinite := by
    apply Infinite.of_image Prod.fst
    refine hd.mono ?_
    rintro i ⟨a, ha⟩
    exact ⟨(i, a), ha, rfl⟩
  obtain ⟨s, hs, hc⟩ := hi.exists_subset_card_eq (Fintype.card α + 1)
  obtain ⟨x, hx, hf⟩ := h.finite_component s (fun _ h ↦ hs h) (by omega)
  exact ⟨x, hs hx, hf⟩

/-- If every label has a successor, every component is infinite. -/
theorem infinite_of_full (h : ∀ i a, ∃ b, link i a b) (x : ℤ × α) :
    (component link x).Infinite := by
  intro hf
  obtain ⟨i, hi⟩ := (hf.image Prod.fst).bddAbove
  have aux (n : ℕ) : ∃ y ∈ component link x, y.1 = x.1 + n := by
    induction n with
    | zero => exact ⟨x, ReflTransGen.refl, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, he⟩ := ih
      obtain ⟨b, hb⟩ := h y.1 y.2
      exact ⟨(y.1 + 1, b), ReflTransGen.tail hy (.inl ⟨rfl, hb⟩), by simp [he, add_assoc]⟩
  obtain ⟨y, hy, he⟩ := aux ((i - x.1).toNat + 1)
  have : y.1 ≤ i := hi (mem_image_of_mem Prod.fst hy)
  omega

end TDCSG.CriticalRadius.StripMarker

end
