/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarExceptionalOrbitContacts
public import TDCSG.Walls.OrbitRow

/-!
# Finitely many exceptional fivefold orbits at a fixed radius

Each exceptional chart has a finite positive pattern with a unique physical
placement. A finite list of these patterns detects every exceptional chart.
A single occurrence identifies the entire chart and its physical orbit.
-/

@[expose] public section

open Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label TDCSG.Walls.OrbitRow

namespace TDCSG.Walls.StarModel

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5
local notation "O" => orbit 5 5

variable {r s : ℝ} {x y u v : ℂ} {i j : Fin 5} {A : Set Label}

/-- All internal translates of a chart. -/
def translates (S : Set ℂ) : Set (Set ℂ) :=
  range fun u : ℂ ↦ (fun z ↦ z + u) '' S

theorem translates_shift (S : Set ℂ) (u : ℂ) :
    translates ((fun z ↦ z + u) '' S) = translates S := by
  ext A
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨u + v, by simp only [image_image, add_assoc]⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v - u, by simp only [image_image, add_assoc, add_sub_cancel]⟩

/-- The translation classes of nonrepetitive charts, over all eligible seeds. -/
def exceptionalClasses (r : ℝ) : Set (Set (Set ℂ)) :=
  {C | ∃ x, T x ≤ r ∧ ∃ i, ¬ IsRepetitive (sample x i r) ∧ C = translates (sample x i r)}

/-- The physical orbits with at least one nonrepetitive chart. -/
def exceptionalOrbits (r : ℝ) : Set (Set ℂ) :=
  {S | ∃ x, T x ≤ r ∧ S = O r r x ∧ ∃ i, ¬ IsRepetitive (sample x i r)}

theorem exceptionalClasses_subset (hr : R < r) (hs : ConjugateRadius r s) :
    exceptionalClasses r ⊆
      (fun z ↦ translates (row r (-(z - 1)))) '' contactOffsets r s ∪
      (fun z ↦ translates (row r (-(z + 1)))) '' contactOffsets r s := by
  rintro _ ⟨x, hx, i, hi, rfl⟩
  obtain ⟨A, hf, -, hw, hm, hp⟩ := minimum_of_not_repetitive hr hx hi
  obtain ⟨z, hz, b, hb, he⟩ :=
    minimizing_offset (p := dir i * (x + 1) - 1) hr hs hf hw hm hp
  rw [sample_recenter hr hx i hb, translates_shift, endpoint]
  rcases he with he | he
  · exact Or.inl ⟨z, hz, by rw [he]⟩
  · exact Or.inr ⟨z, hz, by rw [he]⟩

/-- At every fixed radius above the first, only finitely many translation
classes of exceptional charts occur. -/
theorem finite_exceptionalClasses (hr : R < r) : (exceptionalClasses r).Finite := by
  by_cases h : Exceptional r
  · obtain ⟨s, hs⟩ := h.exists_conjugateRadius
    have hf := finite_contactOffsets r s
    exact ((hf.image _).union (hf.image _)).subset (exceptionalClasses_subset hr hs)
  · apply finite_empty.subset
    rintro _ ⟨x, hx, i, hi, -⟩
    exact (h ⟨hr, x, hx, i, hi⟩).elim

private theorem class_representative (r : ℝ) :
    ∀ C ∈ exceptionalClasses r, ∃ (x : ℂ) (i : Fin 5), T x ≤ r ∧
      ¬ IsRepetitive (sample x i r) ∧ C = translates (sample x i r) := by
  rintro C ⟨x, hx, i, hi, he⟩
  exact ⟨x, i, hx, hi, he⟩

private theorem mem_translates (S : Set ℂ) : S ∈ translates S :=
  ⟨0, by simp⟩

/-- There are finitely many entire physical orbits with any exceptional
chart, although a single such orbit already supplies infinitely many seeds. -/
theorem finite_exceptionalOrbits (hr : R < r) : (exceptionalOrbits r).Finite := by
  choose! y j hy _ he using class_representative r
  apply ((finite_exceptionalClasses hr).image (fun C ↦ O r r (y C))).subset
  rintro _ ⟨x, hx, rfl, i, hi⟩
  let C := translates (sample x i r)
  have hc : C ∈ exceptionalClasses r := ⟨x, hx, i, hi, rfl⟩
  have hm : sample x i r ∈ C := mem_translates _
  rw [he C hc] at hm
  obtain ⟨u, hu⟩ := hm
  refine ⟨C, hc, ?_⟩
  exact ((orbit_eq_iff hr hr (hy C hc) hx (not_relativelyDense_of_bounded
    Bornology.isBounded_empty) (j C)).mpr ⟨i, u, by simpa using hu⟩).2

/-- A nonempty finite set of occupied labels which fits at exactly one
physical base and first fits at the specified radius. -/
structure OrbitMarker (r : ℝ) (A : Set Label) : Prop where
  finite : A.Finite
  nonempty : A.Nonempty
  weight_zero : ∀ a ∈ A, weight a = 0
  minimum : IsLeast (placementRadii A) r
  unique : ∃! p : ℂ, ∀ a ∈ A, T (p + 2 * proj a) ≤ r

/-- Eliminate every other minimizing base by adding one strictly occupied
site which is strictly absent at that base. -/
theorem exists_orbitMarker (hr : R < r) (hx : T x ≤ r)
    (h : ¬ IsRepetitive (sample x i r)) :
    ∃ A, OrbitMarker r A ∧ 0 ∈ labelOccurrences A (sample x i r) := by
  obtain ⟨A, hf, hn, hw, hm, hp⟩ := minimum_of_not_repetitive hr hx h
  let p := dir i * (x + 1) - 1
  let B := {q : ℂ | ∀ a ∈ A, T (q + 2 * proj a) ≤ r} \ {p}
  have hb : B.Finite := (finite_minimizers hr hf hm).sdiff
  have separate : ∀ q ∈ B, ∃ a : Label, weight a = 0 ∧
      T (p + 2 * proj a) < r ∧ r < T (q + 2 * proj a) := by
    intro q hq
    have he : (r, -p) ≠ (r, -q) := fun e ↦ hq.2 (neg_inj.mp (Prod.mk.inj e).2).symm
    obtain ⟨_, -, hd⟩ := relativelyDense_strict hr le_rfl he
    obtain ⟨_, ⟨a, ha, -, h₁, h₂⟩, -⟩ := hd 0
    exact ⟨a, ha, by simpa only [sub_neg_eq_add, add_comm p] using h₁,
      by simpa only [sub_neg_eq_add, add_comm q] using h₂⟩
  choose! a ha h₁ h₂ using separate
  let D := A ∪ a '' B
  have hD : ∀ b ∈ D, weight b = 0 := by
    rintro b (h | ⟨q, hq, rfl⟩)
    · exact hw _ h
    · exact ha q hq
  have hfit : ∀ b ∈ D, T (p + 2 * proj b) ≤ r := by
    rintro b (h | ⟨q, hq, rfl⟩)
    · exact hp _ h
    · exact (h₁ q hq).le
  refine ⟨D, ⟨hf.union (hb.image _), hn.mono subset_union_left, hD, ⟨⟨p, hfit⟩, ?_⟩,
    ⟨p, hfit, ?_⟩⟩, ?_⟩
  · rintro s ⟨q, hq⟩
    exact hm.2 ⟨q, fun b h ↦ hq b (Or.inl h)⟩
  · intro q hq
    by_contra hne
    have hB : q ∈ B := ⟨fun b h ↦ hq b (Or.inl h), hne⟩
    exact (h₂ q hB).not_ge (hq _ (Or.inr (mem_image_of_mem a hB)))
  · intro b h
    rw [add_zero, internal_mem_sample_iff hr hx i (hD b h)]
    exact hfit b h

private theorem OrbitMarker.place (h : OrbitMarker r A) (hr : R < r) (hx : T x ≤ r)
    (hu : u ∈ labelOccurrences A (sample x i r)) :
    ∃ b : Label, weight b = 0 ∧ internal b = u ∧
      ∀ a ∈ A, T (endpoint x i b + 2 * proj a) ≤ r := by
  obtain ⟨a, ha⟩ := h.nonempty
  obtain ⟨c, hc, he, -⟩ := hu a ha
  have hb : weight (c - a) = 0 := by rw [map_sub, hc, h.weight_zero a ha, sub_zero]
  have hi : internal (c - a) = u := by rw [internal_sub, ← he, add_sub_cancel_left]
  refine ⟨_, hb, hi, fun d hd ↦ ?_⟩
  rw [← endpoint_add, ← internal_mem_sample_iff hr hx i
    (by rw [map_add, hb, h.weight_zero d hd, add_zero]), internal_add, hi, add_comm]
  exact hu d hd

/-- The relative position of two copies of one marker aligns both full
charts. Even their underlying physical orbits agree. -/
theorem OrbitMarker.decode (h : OrbitMarker r A) (hr : R < r) (hx : T x ≤ r) (hy : T y ≤ r)
    (hu : u ∈ labelOccurrences A (sample x i r)) (hv : v ∈ labelOccurrences A (sample y j r)) :
    (fun z ↦ z + (v - u)) '' sample x i r = sample y j r ∧ O r r x = O r r y := by
  obtain ⟨a, ha, rfl, hp⟩ := h.place hr hx hu
  obtain ⟨b, hb, rfl, hq⟩ := h.place hr hy hv
  have he : (fun z ↦ z + (internal b - internal a)) '' sample x i r = sample y j r := by
    rw [sample_recenter hr hx i ha, sample_recenter hr hy j hb, h.unique.unique hp hq]
    simp only [image_image, add_assoc, add_sub_cancel]
  exact ⟨he, ((orbit_eq_iff hr hr hx hy (not_relativelyDense_of_bounded
    Bornology.isBounded_empty) i).mpr ⟨j, _, by rw [he]⟩).2⟩

theorem OrbitMarker.occurrences_subsingleton (h : OrbitMarker r A) (hr : R < r)
    (hx : T x ≤ r) (i : Fin 5) : (labelOccurrences A (sample x i r)).Subsingleton := by
  intro u hu v hv
  obtain ⟨a, ha, rfl, hp⟩ := h.place hr hx hu
  obtain ⟨b, hb, rfl, hq⟩ := h.place hr hx hv
  have he := h.unique.unique hp hq
  rw [endpoint, endpoint, add_right_inj, mul_right_inj' (by norm_num : (2 : ℂ) ≠ 0)] at he
  rw [eq_of_weight_proj (ha.trans hb.symm) he]

/-- A finite dictionary of positive patterns detects failure in every
eligible chart at the same radius. Every hit decodes by `OrbitMarker.decode`. -/
theorem exists_orbitMarker_menu (hr : R < r) :
    ∃ M : Set (Set Label), M.Finite ∧ (∀ A ∈ M, OrbitMarker r A) ∧
      ∀ x, T x ≤ r → ∀ i, ¬ IsRepetitive (sample x i r) ↔
        ∃ A ∈ M, (labelOccurrences A (sample x i r)).Nonempty := by
  choose! y j hy hj he using class_representative r
  choose! D hD h₀ using fun C hc ↦ exists_orbitMarker hr (hy C hc) (hj C hc)
  refine ⟨D '' exceptionalClasses r, (finite_exceptionalClasses hr).image _, ?_, ?_⟩
  · rintro _ ⟨C, hc, rfl⟩
    exact hD C hc
  intro x hx i
  constructor
  · intro hi
    let C := translates (sample x i r)
    have hc : C ∈ exceptionalClasses r := ⟨x, hx, i, hi, rfl⟩
    have hm : sample x i r ∈ C := mem_translates _
    rw [he C hc] at hm
    obtain ⟨u, hu⟩ := hm
    refine ⟨D C, mem_image_of_mem _ hc, u, fun a ha ↦ ?_⟩
    rw [← hu]
    exact mem_image_of_mem _ (show internal a ∈ sample (y C) (j C) r from
      by simpa using h₀ C hc a ha)
  · rintro ⟨_, ⟨C, hc, rfl⟩, ho⟩
    exact not_repetitive_of_finite_labelOccurrences (hD C hc).finite ho
      ((hD C hc).occurrences_subsingleton hr hx i).finite

/-- One bound per radius on the number of occupied sites needed for a
unique occurrence in a failed chart. The pattern may use any occupied sites. -/
theorem bounded_unique_pattern (hr : R < r) :
    ∃ N : ℕ, ∀ x, T x ≤ r → ∀ i, ¬ IsRepetitive (sample x i r) →
      ∃ P ⊆ sample x i r, P.Finite ∧ P.Nonempty ∧ P.ncard ≤ N ∧
        ∀ t : ℂ, (∀ z ∈ P, z + t ∈ sample x i r) → t = 0 := by
  obtain ⟨M, hf, hM, test⟩ := exists_orbitMarker_menu hr
  obtain ⟨N, hN⟩ := (hf.image Set.ncard).bddAbove
  refine ⟨N, fun x hx i hi ↦ ?_⟩
  obtain ⟨A, ha, u, hu⟩ := (test x hx i).mp hi
  have h := hM A ha
  let f := fun a ↦ internal a + u
  refine ⟨f '' A, image_subset_iff.mpr hu, h.finite.image _, h.nonempty.image _,
    (ncard_image_le h.finite).trans (hN (mem_image_of_mem _ ha)), fun t ht ↦ ?_⟩
  have ho : u + t ∈ labelOccurrences A (sample x i r) := by
    intro a ha
    rw [← add_assoc]
    exact ht _ (mem_image_of_mem f ha)
  exact add_eq_left.mp (h.occurrences_subsingleton hr hx i ho hu)

end TDCSG.Walls.StarModel
