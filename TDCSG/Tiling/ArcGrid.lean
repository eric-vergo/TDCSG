/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.ArcGridOrder
public import TDCSG.Tiling.ArcGridSpan

/-! # Recognition of maximal sensor tables at a reduced rational slope -/

@[expose] public section

open TDCSG.Five TDCSG.Supercritical TDCSG.Walls.SwitchTable
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis
open TDCSG.Tiling.ArcTest

namespace TDCSG.Tiling.ArcGrid

variable {m p q : ℕ} {T : Fin (2 * m) → Word m} {v : Word m} {r : ℝ} {E : Set ℂ}

private theorem masked_walk {e : Fin m × Bool ≃ Fin (2 * m)} {b : Word m}
    (ht : ∀ i, T i = walk e b i.val) (i : Fin (2 * m)) :
    masked T v i = walk e (fun j ↦ v j ^^ b j) i.val := by
  funext j
  simp only [masked, ht, walk, Bool.xor_assoc]

private theorem ordered_of_walk (hpq : p < q) (hc : p.Coprime q)
    (h : AtMass (masked T v) p q)
    (hw : ∃ (e : Fin m × Bool ≃ Fin (2 * m)) (b : Word m), ∀ i, T i = walk e b i.val) :
    Ordered (masked T v) ((p : ℝ) / q) := by
  obtain ⟨e, b, ht⟩ := hw
  obtain ⟨tap, x, -, hx, hs, hr⟩ := h.witnesses hpq hc e _ (masked_walk ht)
  exact ⟨tap, x, hx, hs, hr⟩

variable (hm : 0 < m) (hp : 0 < p) (hpq : p < q) (hc : p.Coprime q)
  (hi : Function.Injective T)
include hm hp hpq hc hi

omit hc in
private theorem mass_of_reads {tap : Fin m → ℕ} (h : ReadsAt (masked T v) ((p : ℝ) / q) tap) :
    AtMass (masked T v) p q :=
  ((readsAt_iff_gridReads hpq).mp h).atMass hm hp hpq (masked_injective hi v)

/-- For increasing phases, the given row order must be a directed switch order. -/
theorem ordered_iff : Ordered (masked T v) ((p : ℝ) / q) ↔
    AtMass (masked T v) p q ∧ ∃ e, Directed T e := by
  constructor
  · intro h
    obtain ⟨_, hs⟩ := h.reads
    obtain ⟨tap, x, hx, hr, hread⟩ := h
    obtain ⟨e, he, -⟩ := phase_order hx.monotone (fun i ↦ ⟨(hr i).1.le, (hr i).2⟩) hread hi
    exact ⟨mass_of_reads hm hp hpq hi hs, e, he⟩
  · rintro ⟨h, e, he⟩
    exact ordered_of_walk hpq hc h ⟨e, _, he.eq_walk hm⟩

/-- Independent phases allow any permutation of the rows with a directed switch order. -/
theorem unordered_iff : (∃ tap, ReadsAt (masked T v) ((p : ℝ) / q) tap) ↔
    AtMass (masked T v) p q ∧ ∃ σ : Equiv.Perm (Fin (2 * m)), ∃ e, Directed (T ∘ σ) e := by
  constructor
  · rintro ⟨tap, h⟩
    obtain ⟨σ, e, he, -⟩ := sorted_order h hi
    exact ⟨mass_of_reads hm hp hpq hi h, σ, e, he⟩
  · rintro ⟨h, σ, e, he⟩
    obtain ⟨tap, hread⟩ := ((ordered_iff hm hp hpq hc (hi.comp σ.injective)).mpr
      ⟨h.perm σ, e, he⟩).reads
    refine ⟨tap, fun i ↦ ?_⟩
    obtain ⟨k, rfl⟩ := σ.surjective i
    exact hread k

/-- The fixed physical order can be used for increasing phases precisely when
the rational masses are feasible and the table is installable in that order. -/
theorem ordered_installed_iff (hr : necklaceRadius 5 ≤ r) (hE : ¬ RelativelyDense E) :
    Ordered (masked T v) ((p : ℝ) / q) ↔
      AtMass (masked T v) p q ∧ ∃ u b, Installed r E u b T := by
  constructor
  · intro h
    obtain ⟨_, hs⟩ := h.reads
    exact ⟨mass_of_reads hm hp hpq hi hs, installed_of_ordered hr hm hE hi h⟩
  · rintro ⟨h, hi'⟩
    exact ordered_of_walk hpq hc h ((installed_iff hr hm hE hi).mp hi')

/-- If the table is already installed, the mass equations are the only
remaining condition for the prescribed slope and mechanical mask. -/
theorem sensor_iff (hr : necklaceRadius 5 ≤ r) (h : ∃ u b, Installed r E u b T) :
    (∃ tap, ReadsAt (masked T v) ((p : ℝ) / q) tap) ↔ AtMass (masked T v) p q := by
  constructor
  · rintro ⟨_, hread⟩
    exact mass_of_reads hm hp hpq hi hread
  · intro hw
    obtain ⟨u, b, hu⟩ := h
    have hu' : Installed r ∅ u b T := ⟨fun _ ↦ Set.notMem_empty _, hu.2⟩
    have h₀ : ¬ RelativelyDense (∅ : Set ℂ) := by simp [RelativelyDense]
    exact ((ordered_installed_iff hm hp hpq hc hi hr h₀).mpr ⟨hw, u, b, hu'⟩).reads

/-- An affine menu has the same mass criterion with arbitrary phase order. -/
theorem menu_iff (seed : ℂ) (hs : seed ∈ closedUnion (necklaceRadius 5)) :
    (∃ tap, ReadsAt (masked T v) ((p : ℝ) / q) tap) ↔
      AtMass (masked T v) p q ∧
      ∃ z : Fin m × Site → ℂ, (∀ s, z s ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧
        StableTable z T := by
  have hr : necklaceRadius 5 ≤ necklaceRadius 5 := le_rfl
  have hE : ¬ RelativelyDense (∅ : Set ℂ) := by simp [RelativelyDense]
  rw [← installed_perm_iff hr hm hE hi seed hs]
  constructor
  · rintro ⟨tap, h⟩
    obtain ⟨σ, e, he, -⟩ := sorted_order h hi
    exact ⟨mass_of_reads hm hp hpq hi h, σ,
      (installed_iff hr hm hE (hi.comp σ.injective)).mpr ⟨e, _, he.eq_walk hm⟩⟩
  · rintro ⟨h, σ, hinstall⟩
    obtain ⟨tap, hread⟩ := ((ordered_installed_iff hm hp hpq hc (hi.comp σ.injective) hr hE).mpr
      ⟨h.perm σ, hinstall⟩).reads
    refine ⟨tap, fun i ↦ ?_⟩
    obtain ⟨k, rfl⟩ := σ.surjective i
    exact hread k

end TDCSG.Tiling.ArcGrid
