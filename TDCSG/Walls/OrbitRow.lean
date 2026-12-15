/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.OrbitRowMenu

/-!
# Recovering an orbit from a translated internal chart

A shared site aligns the two internal modules. One-sided mismatches then
recover the radius and physical orbit even with arbitrarily large holes
in the erasure set. Conversely, moving the seed within an orbit changes
the charts by a common cyclic reindexing and individual translations.
-/

public section

open Set
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel

namespace TDCSG.Walls.OrbitRow

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5
local notation "O" => orbit 5 5

variable {r s : ℝ} {x y u v : ℂ} {a b : Label} {i j : Fin 5} {E : Set ℂ}

theorem sample_eq_row (hr : R < r) (hx : T x ≤ r) (i : Fin 5) :
    sample x i r = row r (-endpoint x i 0) := by
  have h (a : Label) : 2 * proj a - -endpoint x i 0 = endpoint x i a := by
    rw [sub_neg_eq_add, add_comm, ← endpoint_add, zero_add]
  ext z
  constructor
  · rintro ⟨a, ha, rfl, hm⟩
    rw [internal_mem_row_iff ha, h]
    exact (endpoint_mem_orbit_iff hr hx i ha).mp hm
  · rintro ⟨a, ha, rfl, hm⟩
    rw [h] at hm
    exact (internal_mem_sample_iff hr hx i ha).mpr hm

/-- A translation by a module element changes only the physical offset. -/
theorem translate_row (r : ℝ) (x : ℂ) (hb : weight b = 0) :
    (fun z ↦ z + internal b) '' row r x = row r (x + 2 * proj b) := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, ha, rfl, hm⟩, rfl⟩
    refine ⟨a + b, by rw [map_add, ha, hb, zero_add], (internal_add ..).symm, ?_⟩
    rwa [map_add, mul_add, add_sub_add_right_eq_sub]
  · rintro ⟨a, ha, rfl, hm⟩
    refine ⟨internal (a - b), ⟨a - b, by rw [map_sub, ha, hb, sub_zero], rfl, ?_⟩,
      by simp only [internal_sub, sub_add_cancel]⟩
    rwa [map_sub, mul_sub, sub_right_comm, sub_sub]

/-- Every physical offset occurs in a translated chart with a strict seed. -/
theorem exists_sample (hr : R < r) (x : ℂ) :
    ∃ b : Label, weight b = 0 ∧ T (2 * proj b - x) < r ∧
      row r x = (fun z ↦ z + internal b) '' sample (2 * proj b - x) 0 r := by
  have ho : IsOpen {z | T (z - x) < r} :=
    isOpen_lt (continuous_threshold.comp (continuous_id.sub continuous_const)) continuous_const
  have h₀ : T 0 ≤ R := zero_mem_closedSublevel le_rfl
  obtain ⟨_, -, hd⟩ := relativelyDense_internal ho ⟨x, by simpa using h₀.trans_lt hr⟩
  obtain ⟨_, ⟨b, hb, -, ht⟩, -⟩ := hd 0
  change T (2 * proj b - x) < r at ht
  refine ⟨b, hb, ht, ?_⟩
  rw [sample_eq_row hr ht.le, translate_row _ _ hb]
  simp

/-- Recenter on any label, whether or not it is occupied. -/
theorem sample_recenter (hr : R < r) (hx : T x ≤ r) (i : Fin 5) (ha : weight a = 0) :
    sample x i r = (fun z ↦ z + internal a) '' row r (-endpoint x i a) := by
  rw [sample_eq_row hr hx, translate_row _ _ ha]
  congr 1
  simp [endpoint]

/-- Moving to a seed in the same orbit reindexes the five charts cyclically.
The accompanying translations can differ between charts. -/
theorem samples_of_mem_orbit (hr : R < r) (hx : T x ≤ r) (hm : y ∈ O r r x) :
    ∃ j : Fin 5, ∀ i : Fin 5, ∃ b : Label, weight b = 0 ∧
      (fun z ↦ z + internal b) '' sample y i r = sample x (i + j) r := by
  obtain ⟨hy, j, a, ha, rfl⟩ := (mem_orbit_iff hr hx y).mp hm
  refine ⟨j, fun i ↦ ?_⟩
  let b : Label := fun k ↦ a (k + -i)
  have hb : weight b = 0 := (weight_shift a (-i)).trans ha
  have hc : (starRingEnd ℂ) (dir (-i)) = dir i := by simpa using dir_mul_conj_dir (-i) 0
  have hp : proj b = proj a * dir i := by rw [← hc, proj_mul_conj_dir]
  have he : endpoint (endpoint x j a) i 0 = endpoint x (i + j) b := by
    rw [endpoint_zero, endpoint, endpoint, dir_add, hp]
    ring
  refine ⟨b, hb, ?_⟩
  rw [sample_eq_row hr hy, he]
  exact (sample_recenter hr hx (i + j) hb).symm

private theorem relativelyDense_translate (hd : RelativelyDense E) (u : ℂ) :
    RelativelyDense ((fun z ↦ z + u) '' E) := by
  obtain ⟨B, hB, h⟩ := hd
  refine ⟨B, hB, fun z ↦ ?_⟩
  obtain ⟨w, hw, hdist⟩ := h (z - u)
  exact ⟨w + u, ⟨w, hw, rfl⟩, by rwa [add_comm, ← sub_sub]⟩

/-- Unless both translated charts, their radii and their physical orbits
agree, sites occupied only on the larger-radius side have bounded gaps. -/
theorem eq_or_relativelyDense_sdiff (hs : R < s) (hsr : s ≤ r) (hx : T x ≤ r)
    (hy : T y ≤ s) (i j : Fin 5) (u v : ℂ) :
    ((fun z ↦ z + u) '' sample x i r = (fun z ↦ z + v) '' sample y j s ∧
      r = s ∧ O r r x = O s s y) ∨
    RelativelyDense ((fun z ↦ z + u) '' sample x i r \ (fun z ↦ z + v) '' sample y j s) := by
  have hr := hs.trans_le hsr
  by_cases h : Disjoint ((fun z ↦ z + u) '' sample x i r) ((fun z ↦ z + v) '' sample y j s)
  · exact Or.inr ((relativelyDense_translate (relativelyDense_sample hr hx i) u).mono
      fun _ hz ↦ ⟨hz, disjoint_left.mp h hz⟩)
  obtain ⟨_, ⟨_, ⟨a, ha, rfl, hm⟩, rfl⟩, _, ⟨b, hb, rfl, hn⟩, he⟩ := not_disjoint_iff.mp h
  change internal b + v = internal a + u at he
  rw [sample_recenter hr hx i ha, sample_recenter hs hy j hb, image_image, image_image]
  simp only [add_assoc, he]
  by_cases hp : (r, -endpoint x i a) = (s, -endpoint y j b)
  · obtain ⟨rfl, heq⟩ := Prod.mk.inj hp
    rw [neg_inj] at heq
    rw [heq] at hm ⊢
    exact Or.inl ⟨rfl, rfl, (orbit_eq_of_mem hm).symm.trans (orbit_eq_of_mem hn)⟩
  · right
    rw [← image_sdiff (fun _ _ h ↦ add_right_cancel h)]
    exact relativelyDense_translate (relativelyDense_sdiff hs hsr hp) _

/-- Full equality outside any set with arbitrarily large holes determines
the entire translated chart, radius and physical orbit. -/
theorem recover (hr : R < r) (hs : R < s) (hx : T x ≤ r) (hy : T y ≤ s)
    (hE : ¬ RelativelyDense E)
    (he : (fun z ↦ z + u) '' sample x i r \ E = (fun z ↦ z + v) '' sample y j s \ E) :
    (fun z ↦ z + u) '' sample x i r = (fun z ↦ z + v) '' sample y j s ∧
      r = s ∧ O r r x = O s s y := by
  have h {A B : Set ℂ} (h : A \ E = B \ E) : ¬ RelativelyDense (A \ B) := by
    intro hd
    apply hE
    apply hd.mono
    rintro z ⟨hz, hb⟩
    by_contra hn
    exact hb ((Set.ext_iff.mp h z).mp ⟨hz, hn⟩).1
  rcases le_total s r with hsr | hrs
  · exact (eq_or_relativelyDense_sdiff hs hsr hx hy i j u v).resolve_right (h he)
  · obtain ⟨h₁, h₂, h₃⟩ := (eq_or_relativelyDense_sdiff hr hrs hy hx j i v u).resolve_right
      (h he.symm)
    exact ⟨h₁.symm, h₂.symm, h₃.symm⟩

/-- For an unknown chart index, agreement after an internal translation
outside the same erasure is equivalent to equal radii and physical orbits. -/
theorem orbit_eq_iff (hr : R < r) (hs : R < s) (hx : T x ≤ r) (hy : T y ≤ s)
    (hE : ¬ RelativelyDense E) (i : Fin 5) :
    r = s ∧ O r r x = O s s y ↔
      ∃ (j : Fin 5) (u : ℂ), (fun z ↦ z + u) '' sample x i r \ E = sample y j s \ E := by
  constructor
  · rintro ⟨rfl, he⟩
    have hm : x ∈ O r r y := he ▸ mem_orbit_self ..
    obtain ⟨k, hk⟩ := samples_of_mem_orbit hr hy hm
    obtain ⟨b, -, hb⟩ := hk i
    exact ⟨i + k, internal b, by rw [hb]⟩
  · rintro ⟨j, u, h⟩
    exact (recover (i := i) (j := j) (u := u) (v := 0) hr hs hx hy hE (by simpa using h)).2

end TDCSG.Walls.OrbitRow
