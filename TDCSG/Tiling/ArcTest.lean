/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.ArcTestOrder

/-! # Mechanical recognition for maximal sensor and cut tables -/

@[expose] public section

open TDCSG.Five TDCSG.Supercritical TDCSG.Walls.SwitchTable
open TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis

namespace TDCSG.Tiling.ArcTest

variable {m : ℕ} {T : Fin (2 * m) → Word m} {r a : ℝ} {E : Set ℂ} {v : Word m}

theorem Ordered.reads (h : Ordered T a) : ∃ tap, ReadsAt T a tap := by
  obtain ⟨tap, x, -, -, hx⟩ := h
  exact ⟨tap, fun i ↦ ⟨x i, hx i⟩⟩

theorem Balanced.perm (h : Balanced T) (σ : Equiv.Perm (Fin (2 * m))) :
    Balanced (T ∘ σ) := by
  obtain ⟨b, w, hw, hs, hb⟩ := h
  exact ⟨b, w ∘ σ, fun i ↦ hw _, (Equiv.sum_comp σ w).trans hs,
    fun j ↦ (Equiv.sum_comp σ (fun i ↦ if T i j then w i else 0)).trans (hb j)⟩

private theorem masked_walk (e : Fin m × Bool ≃ Fin (2 * m)) (b v : Word m)
    (ht : ∀ i, T i = walk e b i.val) (i : Fin (2 * m)) :
    masked T v i = walk e (fun j ↦ v j ^^ b j) i.val := by
  funext j
  simp only [masked, ht, walk, Bool.xor_assoc]

variable (hr : necklaceRadius 5 ≤ r) (hm : 0 < m) (hE : ¬ RelativelyDense E)
  (hi : Function.Injective T)
include hr hm hE hi

theorem installed_of_ordered (h : Ordered (masked T v) a) : ∃ u b, Installed r E u b T := by
  obtain ⟨tap, x, hx, hs, ht⟩ := h
  obtain ⟨e, he, -⟩ := phase_order hx.monotone (fun i ↦ ⟨(hs i).1.le, (hs i).2⟩) ht hi
  exact (installed_iff hr hm hE hi).mpr ⟨e, _, he.eq_walk hm⟩

/-- With an irrational slope prescribed inside the unit interval, the target
mean is the slope itself. The physical installation mask is independent. -/
theorem irrational_iff (v : Word m) (ha : Irrational a) (ha' : a ∈ Set.Ioo 0 1) :
    Ordered (masked T v) a ↔ AtMean (masked T v) a ∧ ∃ u b, Installed r E u b T := by
  constructor
  · intro h
    obtain ⟨_, ht⟩ := h.reads
    exact ⟨ht.atMean hm (masked_injective hi v) ⟨ha'.1.le, ha'.2.le⟩,
      installed_of_ordered hr hm hE hi h⟩
  · rintro ⟨⟨w, hw, hs, hb⟩, h⟩
    obtain ⟨e, b, ht⟩ := (installed_iff hr hm hE hi).mp h
    have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨k, -, hk⟩ := Finset.univ.exists_min_image w Finset.univ_nonempty
    exact (ordered_near hm e _ (masked_walk e b v ht) (hw k)
      (fun i ↦ hk i (Finset.mem_univ _)) hs hb ha (by rw [sub_self, abs_zero]; linarith [hw k])).2

/-- In the specified row order, two conditions are sharp. The switches must
be installable in this order and the masked rows must balance. -/
theorem ordered_iff (v : Word m) :
    (∃ a : ℝ, Irrational a ∧ a ∈ Set.Ioo 0 1 ∧ Ordered (masked T v) a) ↔
      Balanced (masked T v) ∧ ∃ u b, Installed r E u b T := by
  constructor
  · rintro ⟨a, ha, ha', h⟩
    obtain ⟨hb, hi'⟩ := (irrational_iff hr hm hE hi v ha ha').mp h
    exact ⟨⟨a, hb⟩, hi'⟩
  · rintro ⟨hb, h⟩
    obtain ⟨e, b, ht⟩ := (installed_iff hr hm hE hi).mp h
    exact hb.ordered hm e _ (masked_walk e b v ht)

/-- Independent phases can always be put in any available sensor order by
changing the slope and taps. The mechanical mask stays the same. -/
theorem unordered_iff (v : Word m) :
    (∃ a tap, ReadsAt (masked T v) a tap) ↔ Balanced (masked T v) ∧
      ∃ σ : Equiv.Perm (Fin (2 * m)), ∃ u b, Installed r E u b (T ∘ σ) := by
  constructor
  · rintro ⟨a, tap, h⟩
    obtain ⟨σ, e, he, -⟩ := sorted_order h hi
    exact ⟨h.balanced hm (masked_injective hi v), σ,
      (installed_iff hr hm hE (hi.comp σ.injective)).mpr ⟨e, _, he.eq_walk hm⟩⟩
  · rintro ⟨hb, σ, h⟩
    obtain ⟨a, -, -, ht⟩ := (ordered_iff hr hm hE (hi.comp σ.injective) v).mpr ⟨hb.perm σ, h⟩
    obtain ⟨tap, hp⟩ := ht.reads
    refine ⟨a, tap, fun i ↦ ?_⟩
    obtain ⟨k, rfl⟩ := σ.surjective i
    exact hp k

omit hE in
/-- For an installed maximal table the mask and strict linear feasibility
test alone decide whether independent mechanical phases suffice. -/
theorem sensor_iff (h : ∃ u b, Installed r E u b T) :
    (∃ v a tap, ReadsAt (masked T v) a tap) ↔ ∃ v, Balanced (masked T v) := by
  apply exists_congr
  intro v
  constructor
  · rintro ⟨a, tap, ht⟩
    exact ht.balanced hm (masked_injective hi v)
  · intro hb
    obtain ⟨u, b, hu⟩ := h
    have hu' : Installed r ∅ u b T := ⟨fun _ ↦ Set.notMem_empty _, hu.2⟩
    have h₀ : ¬ RelativelyDense ∅ := by simp [RelativelyDense]
    exact (unordered_iff hr hm h₀ hi v).mpr ⟨hb, Equiv.refl _, u, b, hu'⟩

omit hr hE in
/-- The unordered test can equally be stated with the exact stable cut menu. -/
theorem menu_iff (v : Word m) (seed : ℂ) (hs : seed ∈ closedUnion (necklaceRadius 5)) :
    (∃ a tap, ReadsAt (masked T v) a tap) ↔ Balanced (masked T v) ∧
      ∃ z : Fin m × Site → ℂ, (∀ p, z p ∈ orbit 5 5 (necklaceRadius 5) (necklaceRadius 5) seed) ∧
        StableTable z T := by
  have hr : necklaceRadius 5 ≤ necklaceRadius 5 := le_rfl
  have hE : ¬ RelativelyDense ∅ := by simp [RelativelyDense]
  rw [unordered_iff hr hm hE hi v, installed_perm_iff hr hm hE hi seed hs]

end TDCSG.Tiling.ArcTest
