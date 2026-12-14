/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Tetrahedron
import Mathlib.Tactic.FinCases

/-!
# Integral lifting on three partitions

Restrict the monochromatic components of each graph to the support of a
mod-three relation. Every block has at least two elements. At support
size at most five, changing a single coefficient suffices to lift.
-/

@[expose] public section

namespace TDCSG.Physics.HexagonTensor

open Finset

variable {V : Type*} [DecidableEq V] {s : Finset V} {p : Fin 3 → Finset (Finset V)}
  {z : V → ℤ}

/-- The three partitions induced on the nonzero coefficients of a relation.
The labels of the three partitions can be chosen independently. -/
structure Relation (s : Finset V) (p : Fin 3 → Finset (Finset V)) (z : V → ℤ) : Prop where
  cover (i : Fin 3) : (p i).biUnion id = s
  disjoint (i : Fin 3) : (p i : Set (Finset V)).PairwiseDisjoint id
  nonempty (i : Fin 3) (a : Finset V) : a ∈ p i → a.Nonempty
  sign (v : V) : v ∈ s → z v = 1 ∨ z v = -1
  vanishes (i : Fin 3) (a : Finset V) : a ∈ p i → 3 ∣ ∑ v ∈ a, z v

/-- Integral coefficients agreeing modulo three and summing to zero on every block. -/
def Lifts (s : Finset V) (p : Fin 3 → Finset (Finset V)) (z : V → ℤ) : Prop :=
  ∃ y : V → ℤ, (∀ v ∈ s, 3 ∣ y v - z v) ∧ ∀ i, ∀ a ∈ p i, ∑ v ∈ a, y v = 0

namespace Relation

variable (R : Relation s p z)
include R

private theorem subset {i : Fin 3} {a : Finset V} (ha : a ∈ p i) : a ⊆ s :=
  biUnion_subset.mp (R.cover i).le a ha

private theorem total (i : Fin 3) : ∑ v ∈ s, z v = ∑ a ∈ p i, ∑ v ∈ a, z v := by
  rw [← R.cover i, sum_biUnion (R.disjoint i)]
  rfl

private theorem bounds {a : Finset V} (ha : a ⊆ s) :
    -(a.card : ℤ) ≤ ∑ v ∈ a, z v ∧ ∑ v ∈ a, z v ≤ (a.card : ℤ) := by
  have hl : ∑ _ ∈ a, (-1 : ℤ) ≤ ∑ v ∈ a, z v :=
    sum_le_sum fun v hv ↦ by rcases R.sign v (ha hv) with h | h <;> omega
  have hu : ∑ v ∈ a, z v ≤ ∑ _ ∈ a, (1 : ℤ) :=
    sum_le_sum fun v hv ↦ by rcases R.sign v (ha hv) with h | h <;> omega
  simpa using And.intro hl hu

private theorem block_size {i : Fin 3} {a : Finset V} (ha : a ∈ p i) : 2 ≤ a.card := by
  have hp := card_pos.mpr (R.nonempty i a ha)
  by_contra! ht
  obtain ⟨v, rfl⟩ := card_eq_one.mp (by omega : a.card = 1)
  have h := R.vanishes i _ ha
  rw [sum_singleton] at h
  rcases R.sign v (R.subset ha (mem_singleton_self v)) with h' | h' <;> omega

private theorem imbalance {i : Fin 3} {a : Finset V} (ha : a ∈ p i)
    (hne : ∑ v ∈ a, z v ≠ 0) : 3 ≤ a.card := by
  have := R.bounds (R.subset ha)
  have := R.vanishes i _ ha
  omega

private theorem crowded (i : Fin 3) : 2 * (p i).card ≤ s.card := by
  have h := sum_le_sum (s := p i) fun a ha ↦ R.block_size ha
  rw [← R.cover i, card_biUnion (R.disjoint i), mul_comm]
  simpa using h

private theorem crowded_strict {i : Fin 3} {a : Finset V} (ha : a ∈ p i)
    (hne : ∑ v ∈ a, z v ≠ 0) : 2 * (p i).card < s.card := by
  have h := sum_le_sum (s := (p i).erase a) fun b hb ↦ R.block_size (mem_erase.mp hb).2
  have hc : ((p i).erase a).card * 2 ≤ ∑ b ∈ (p i).erase a, b.card := by simpa using h
  have he := sum_erase_add (p i) Finset.card ha
  have hi := R.imbalance ha hne
  rw [card_erase_of_mem ha] at hc
  rw [← R.cover i, card_biUnion (R.disjoint i)]
  simp only [id_eq]
  omega

private theorem unique_sum (hs : s.card ≤ 5) {i : Fin 3} {a : Finset V} (ha : a ∈ p i)
    (hne : ∑ v ∈ a, z v ≠ 0) : ∑ v ∈ a, z v = ∑ v ∈ s, z v := by
  have hc := R.imbalance ha hne
  have he := card_sdiff_add_card_eq_card (R.subset ha)
  have hu := R.bounds (sdiff_subset (s := s) (t := a))
  have ht := sum_sdiff (f := z) (R.subset ha)
  have ha' := R.vanishes i a ha
  have hd : 3 ∣ ∑ v ∈ s, z v := by
    rw [R.total 0]
    exact dvd_sum (R.vanishes 0)
  omega

private theorem sign_count (d : ℤ) (hd : d = 1 ∨ d = -1) {a : Finset V} (ha : a ⊆ s) :
    2 * ((a.filter fun v ↦ z v = d).card : ℤ) = a.card + d * ∑ v ∈ a, z v := by
  have h : (∑ _ ∈ a, (1 : ℤ)) = a.card := by simp
  rw [← sum_boole, ← h, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  rcases R.sign v (ha hv) with h | h <;> rcases hd with rfl | rfl <;> simp [h]

private theorem common (hs : s.card ≤ 5) (hne : ∑ v ∈ s, z v ≠ 0) :
    ∃ x ∈ s, ∀ i, ∀ a ∈ p i, x ∈ a → ∑ v ∈ a, z v ≠ 0 := by
  have hd : 3 ∣ ∑ v ∈ s, z v := by
    rw [R.total 0]
    exact dvd_sum (R.vanishes 0)
  obtain ⟨d, hd', hpos⟩ : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ 3 ≤ d * ∑ v ∈ s, z v := by
    by_cases h : 0 < ∑ v ∈ s, z v
    · exact ⟨1, .inl rfl, by omega⟩
    · exact ⟨-1, .inr rfl, by omega⟩
  have hbig (i : Fin 3) : ∃ a ∈ p i, ∑ v ∈ a, z v ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero ((R.total i).symm.trans_ne hne)
  choose b hb hn using hbig
  let good := s.filter fun v ↦ z v = d
  let bad := fun i ↦ good \ b i
  have hi (i : Fin 3) : (bad i).card + 3 ≤ good.card := by
    have hm := R.sign_count d hd' (R.subset (hb i))
    rw [R.unique_sum hs (hb i) (hn i)] at hm
    have := R.imbalance (hb i) (hn i)
    have ht : (b i).filter (fun v ↦ z v = d) ⊆ good := filter_subset_filter _ (R.subset (hb i))
    have hu : bad i ⊆ good \ (b i).filter (fun v ↦ z v = d) :=
      sdiff_subset_sdiff (Subset.refl _) (filter_subset _ _)
    have := card_le_card hu
    have := card_sdiff_add_card_eq_card ht
    omega
  have he : (univ.biUnion bad).card < good.card := by
    apply lt_of_le_of_lt card_biUnion_le
    rw [Fin.sum_univ_three]
    have hp : good.card ≤ 4 := by
      have ht := R.sign_count d hd' (Subset.refl s)
      change 2 * (good.card : ℤ) = _ at ht
      have := R.bounds (Subset.refl s)
      rcases hd' with h | h <;> rw [h] at ht <;> omega
    have := hi 0
    have := hi 1
    have := hi 2
    omega
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card he
  refine ⟨x, (mem_filter.mp hx).1, fun i a ha hxa ↦ ?_⟩
  have hxb : x ∈ b i := by
    by_contra h
    exact hx' (mem_biUnion.mpr ⟨i, mem_univ _, mem_sdiff.mpr ⟨hx,h⟩⟩)
  have he : a = b i := by
    by_contra h
    exact disjoint_left.mp (R.disjoint i ha (hb i) h) hxa hxb
  exact he.symm ▸ hn i

/-- Up to five nonzero coefficients, lift simultaneously for all three colours. -/
theorem lift_small (hs : s.card ≤ 5) : Lifts s p z := by
  by_cases hz : ∑ v ∈ s, z v = 0
  · refine ⟨z, by simp, fun i a ha ↦ ?_⟩
    by_contra h
    exact h ((R.unique_sum hs ha h).trans hz)
  obtain ⟨x, hxs, hx⟩ := R.common hs hz
  refine ⟨fun v ↦ z v - if v = x then ∑ w ∈ s, z w else 0, ?_, ?_⟩
  · intro v _
    have hd : 3 ∣ ∑ v ∈ s, z v := by
      rw [R.total 0]
      exact dvd_sum (R.vanishes 0)
    dsimp only
    split <;> omega
  · intro i a ha
    rw [sum_sub_distrib, sum_ite_eq']
    split
    · exact sub_eq_zero.mpr (R.unique_sum hs ha (hx i a ha ‹_›))
    · rename_i h
      obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp ((R.cover i).symm ▸ hxs)
      have hne : a ≠ b := fun he ↦ h (he.symm ▸ hxb)
      have hd : a ⊆ s \ b := by
        intro y hy
        exact mem_sdiff.mpr ⟨R.subset ha hy, disjoint_left.mp (R.disjoint i ha hb hne) hy⟩
      have := card_le_card hd
      have := card_sdiff_add_card_eq_card (R.subset hb)
      have := R.imbalance hb (hx i b hb hxb)
      rw [sub_zero]
      by_contra h'
      have := R.imbalance ha h'
      omega

/-- The forest budget charges `b - 1` edges per block of size `b`.
The trivalent budget charges `2b - 3`, since the support points must be leaves.
Either bound suffices for an integral lift. -/
theorem lift (budget : 3 * s.card ≤ 9 + ∑ i, (p i).card ∨
    6 * s.card ≤ 11 + 3 * ∑ i, (p i).card) : Lifts s p z := by
  by_cases hs : s.card ≤ 5
  · exact R.lift_small hs
  refine ⟨z, by simp, fun i a ha ↦ ?_⟩
  by_contra h
  have hstrict : 2 * (∑ i, (p i).card) < 3 * s.card := by
    have he : (∑ j ∈ (univ : Finset (Fin 3)).erase i, 2 * (p j).card) ≤ 2 * s.card := by
      have := sum_le_sum (s := (univ : Finset (Fin 3)).erase i) fun j _ ↦ R.crowded j
      simpa [card_erase_of_mem] using this
    rw [mul_sum, ← sum_erase_add _ _ (mem_univ i)]
    have := R.crowded_strict ha h
    omega
  omega

end Relation

private def hexagon : Fin 3 → Finset (Finset (Fin 6))
  | 0 => {{0,1}, {2,3}, {4,5}}
  | 1 => {{1,2}, {3,4}, {5,0}}
  | 2 => {{0,2,4}, {1,3,5}}

private def alternating (v : Fin 6) : ℤ := if v.val % 2 = 0 then 1 else -1

/-- The very same three partitions obstruct lifting at forest cost ten
and at degree-three cost twelve. -/
theorem sharp :
    ∃ (p : Fin 3 → Finset (Finset (Fin 6))) (z : Fin 6 → ℤ),
      Relation univ p z ∧ 3 * 6 = 10 + ∑ i, (p i).card ∧
        6 * 6 = 12 + 3 * ∑ i, (p i).card ∧ ¬Lifts univ p z := by
  refine ⟨hexagon, alternating, ?_, by decide, by decide, ?_⟩
  · constructor
    · decide
    · intro i
      fin_cases i <;> simp [hexagon, Set.PairwiseDisjoint, Set.Pairwise, disjoint_left]
    · decide
    · decide
    · decide
  · rintro ⟨y, h, hy⟩
    have h₀ := hy 0
    have h₁ := hy 1
    have h₂ := hy 2 {0,2,4} (by decide)
    have h₃ := h 0 (mem_univ _)
    simp [hexagon, alternating] at h₀ h₁ h₂ h₃
    omega

end TDCSG.Physics.HexagonTensor
