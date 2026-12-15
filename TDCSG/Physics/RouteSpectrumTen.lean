/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RouteSpectrumFamilies
public import TDCSG.Physics.RouteSpectrumMasks

/-! # A sharp ten-route minimum for the square and hexagon -/

@[expose] public section

namespace TDCSG.Physics.RouteSpectrum.Hinge

open SpinMask HingeSpin LiftSpan

private def supports : Word → List (Site → ZMod 2)
  | [] => []
  | (b, _) :: w => (fun i ↦ if active b (run w i) then 1 else 0) :: supports w

private theorem columns_eq (w : Word) :
    columns 4 6 (3 / 2) register.site w = supports w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    obtain ⟨b, k⟩ := c
    rw [columns, supports, ih]
    congr 1
    funext i
    simp only [column, register, eval_position, mem_iff]

private def spare (j : Fin 10) : Finset Site := Finset.univ.filter (fun i ↦ inside j i = true)

private theorem color (j : Fin 10) (c : Site → ZMod 2)
    (hc : Compatible (columns 4 6 (3 / 2) register.site (route j)) c) :
    (∀ i ∉ spare j, c i = c 0) ∧ ∑ i ∈ spare j, (c i - c 0) = 0 := by
  have ht : (supports (route j)).all (fun x ↦ (∑ i, x i * c i) == 0) := by
    simpa [Compatible, columns_eq] using hc
  clear hc
  revert j c ht
  decide +kernel

/-- Full-turn edits give precisely the even masks constant on the unused triple. -/
theorem route_iff (j : Fin 10) (S : Finset Site) :
    (∃ u, Edited 4 6 u (route j) ∧ register.relativeSign u (route 0) S) ↔
      Even S.card ∧ tied j S := by
  constructor
  · rintro ⟨u, hu, hs⟩
    have hp := (relative_masks register (route 0) S).mp ⟨u, hs⟩
    refine ⟨(hp.resolve_left (by decide)).resolve_left (by decide),
      tied_of_rightOnly j ?_ ?_ hu hs⟩
    · exact (by decide +kernel : ∀ j i, inside j i → rightOnly (route j) i) j
    exact (by decide +kernel : ∀ j, total (route j) % 6 = 0) j
  rintro ⟨he, ht⟩
  have hr (u : Word) : register.relativeSign u (route 0) S ↔
      register.relativeSign u (route j) S := by
    rw [Register.relativeSign, Register.relativeSign, route_eq j]
  simp only [hr, coloring_iff]
  intro c hc
  obtain ⟨hout, hz⟩ := color j c hc
  have hsum : ∑ i ∈ S, (c i - c 0) = 0 := by
    by_cases h : ∃ i ∈ S, i ∈ spare j
    · obtain ⟨i, hi, hi'⟩ := h
      have hsub : spare j ⊆ S := by
        intro k hk
        exact (ht i k (Finset.mem_filter.mp hi').2 (Finset.mem_filter.mp hk).2).mp hi
      rw [← Finset.sum_subset hsub (fun k _ hk ↦ sub_eq_zero.mpr (hout k hk)), hz]
    push Not at h
    exact Finset.sum_eq_zero fun i hi ↦ sub_eq_zero.mpr (hout i (h i hi))
  have hcard : (S.card : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp he)
  simpa [Finset.sum_sub_distrib, nsmul_eq_mul, hcard] using hsum

/-- Changing the two selected spins forces the complementary triple to be unused. -/
def witness (j : Fin 10) : Finset Site := {(pair j).1, (pair j).2}

theorem exclusive (j k : Fin 10) : Even (witness j).card ∧ (tied k (witness j) ↔ j = k) := by
  simp only [Nat.even_iff]
  revert j k
  decide +kernel

/-- The majority among five hexagon signs contains a triple. -/
theorem covers : Covers register (route 0) route Finset.univ := by
  intro S hs
  have hS := (hs.resolve_left (by decide)).resolve_left (by decide)
  obtain ⟨j, hj⟩ := (by decide +kernel : ∀ S : Finset Site, ∃ j, tied j S) S
  exact ⟨j, Finset.mem_univ _, (route_iff _ _).mpr ⟨hS, hj⟩⟩

/-- All 256 possible lifts have block minimum eleven. -/
theorem optimal (S : Finset Site) :
    (∃ w, run w = target ∧ w.length = 11 ∧ register.relativeSign w (route 0) S) ↔
      Even S.card := by
  constructor
  · rintro ⟨w, -, -, hw⟩
    have h := (relative_masks register (route 0) S).mp ⟨w, hw⟩
    exact (h.resolve_left (by decide)).resolve_left (by decide)
  intro hS
  obtain ⟨j, -, u, hu, hs⟩ := covers S (.inr (.inr hS))
  exact ⟨u, (run_edit hu).trans (run_route j), hu.length, hs⟩

/-- The lower bound ranges over all shortest signed words, including words outside
the ten displayed families. -/
theorem ten : Minimum register (route 0) 11 10 := by
  have target_of {w : Word} (h : ∀ i, (eval 4 6 (3 / 2) w).1 (register.site i) =
      (eval 4 6 (3 / 2) (route 0)).1 (register.site i)) : run w = target := by
    funext i
    apply site_injective
    simpa only [register, eval_position, run_route] using h i
  refine ⟨fun _ h ↦ eleven (target_of h), ⟨route, fun j ↦ ⟨?_, rfl⟩, covers⟩, ?_⟩
  · intro i
    simp only [register, eval_position, run_route]
  rintro n ⟨r, hr, hc⟩
  choose t ht using fun i ↦ tied_of_shortest (target_of (hr i).1) (hr i).2
  have hs : Function.Surjective t := by
    intro j
    obtain ⟨i, -, u, hu, hS⟩ := hc (witness j) (.inr (.inr (exclusive j j).1))
    exact ⟨i, ((exclusive j (t i)).2.mp (ht i u _ hu hS)).symm⟩
  simpa using Fintype.card_le_of_surjective t hs

end TDCSG.Physics.RouteSpectrum.Hinge
end
