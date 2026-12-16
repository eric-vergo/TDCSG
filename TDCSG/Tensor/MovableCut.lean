/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.MovableCutRetrace
public import TDCSG.Tensor.MovableCutBound

/-! # Exact width and first radius for movable fivefold switch menus -/

@[expose] public noncomputable section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

variable {m : ℕ} {r : ℝ} {z : Fin m × Site → ℂ} {T : Fin (2 * m) → Word m}

theorem MovableTable.perm (h : MovableTable z T) (σ : Equiv.Perm (Fin (2 * m))) :
    MovableTable z (T ∘ σ) := by
  obtain ⟨U, hU, hz, hmenu, hcut⟩ := h
  refine ⟨U, hU, hz, fun y hy ↦ ⟨(hmenu _ hy).1, fun v ↦ ?_⟩, fun i ↦ hcut (σ i)⟩
  rw [(hmenu _ hy).2]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩⟩

namespace FiniteSwitch

/-- The placement is fixed before the grouping into labelled copies. -/
def movablePlate (h : m ≤ 16) (x : Fin (2 * m) × Bool) : ℂ :=
  (linkSite (x.1.castLE (by omega), x.2)).embed

/-- Every prescribed walk, including walks with repetitions, on one bank of sites. -/
theorem movable_menu (hm : 0 < m) (h : m ≤ 16) (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    (∀ x, (movablePlate h ∘ linkLabel e v) x ∈ orbit 5 5 radius radius 0) ∧
      MovableTable (movablePlate h ∘ linkLabel e v) (fun i ↦ walk e v i.val) :=
  ⟨fun _ ↦ linkSite_mem _, (sweep.take (by omega : 2 * m ≤ 32)).movable hm e v⟩

/-- Sharp threshold at zero for each individual walk of width three through sixteen. -/
theorem movable_menu_iff (hm : 3 ≤ m) (h : m ≤ 16)
    (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) :
    (∃ z, (∀ x, z x ∈ orbit 5 5 r r 0) ∧ MovableTable z (fun i ↦ walk e v i.val)) ↔
      radius ≤ r := by
  constructor
  · rintro ⟨_, hz, ht⟩
    exact necessary hm ht.at_center.1 hz
  · intro hr
    obtain ⟨hz, ht⟩ := movable_menu (by omega) h e v
    exact ⟨_, fun x ↦ orbit_mono 5 5 hr hr 0 (hz x), ht⟩

/-- Site supply, affine geometry and the walk condition are jointly sharp
for any table with pairwise distinct rows. -/
theorem movable_distinct_iff (hm : 0 < m) (hi : Function.Injective T) :
    (∃ z, (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧ MovableTable z T) ↔
      m ≤ 16 ∧ ∃ (σ : Equiv.Perm (Fin (2 * m))) (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m),
        ∀ i, T (σ i) = walk e v i.val := by
  constructor
  · rintro ⟨z, hz, ht⟩
    have hr (i) : Realizable z (T i) := (ht.at_center.2 _).mpr ⟨i, rfl⟩
    exact ⟨movable_bound hm ht.at_center.1 hz hi hr, exists_walk_perm hm hi hr⟩
  · rintro ⟨h, σ, e, v, he⟩
    obtain ⟨hz, ht⟩ := movable_menu hm h e v
    rw [← show T ∘ σ = fun i ↦ walk e v i.val from funext he] at ht
    exact ⟨_, hz, by simpa [Function.comp_def] using ht.perm σ.symm⟩

/-- Movable strict lines support every walk exactly through sixteen copies. -/
theorem movable_all_walks_iff (hm : 0 < m) :
    (∀ (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m),
      ∃ z, (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧
        MovableTable z (fun i ↦ walk e v i.val)) ↔ m ≤ 16 := by
  constructor
  · intro h
    obtain ⟨z, hz, ht⟩ := h (twice m) (fun _ ↦ false)
    simp only [twice_walk] at ht
    exact ((movable_distinct_iff hm (Tiling.PatternSynthesis.row_injective m)).mp ⟨z, hz, ht⟩).1
  · intro h e v
    exact ⟨_, movable_menu hm h e v⟩

/-- With a choice of traversal, every positive width allowed by the site count works. -/
theorem movable_some_walk_iff (hm : 0 < m) :
    (∃ (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m) (z : Fin m × Site → ℂ),
      (∀ x, z x ∈ orbit 5 5 radius radius 0) ∧
        MovableTable z (fun i ↦ walk e v i.val)) ↔ m ≤ 17 := by
  constructor
  · rintro ⟨_, _, z, hz, ht⟩
    exact sites_at_iff.mp ⟨z, ht.at_center.1, hz⟩
  · intro h
    by_cases h' : m ≤ 16
    · exact ⟨twice m, fun _ ↦ false, _, movable_menu hm h' _ _⟩
    have he : m = 17 := by omega
    subst m
    exact ⟨Retrace.order, fun _ ↦ false, _, Retrace.seventeen _⟩

end FiniteSwitch
end TDCSG.Tensor.CrossingPower.CutSynthesis
