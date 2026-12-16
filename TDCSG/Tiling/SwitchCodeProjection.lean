/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SwitchCodeBasic

/-! # Deleting columns from a directed switch table -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

open TDCSG.Tensor.CrossingPower.CutSynthesis

variable {n : ℕ}

/-- Preserve the order of all switches of the retained columns. -/
private theorem subschedule (e : Fin m × Bool ≃ Fin (2 * m)) (f : Fin n ↪ Fin m) :
    ∃ (d : Fin n × Bool ≃ Fin (2 * n)) (g : Fin (2 * n) ↪o Fin (2 * m)),
      ∀ j b, g (d (j, b)) = e (f j, b) := by
  let p := fun a : Fin n × Bool ↦ e (f a.1, a.2)
  have hp : Function.Injective p := by
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    have h := e.injective he
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (Prod.mk.inj h).2
  let s := Finset.univ.image p
  have hc : s.card = 2 * n := by
    simp [s, Finset.card_image_of_injective _ hp, Nat.mul_comm]
  let g := s.orderEmbOfFin hc
  have he (a) : ∃ i, g i = p a := by
    change p a ∈ Set.range g
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  choose d hd using he
  have hb : Function.Bijective d := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun a b hab ↦ hp (by rw [← hd, ← hd, hab]), by simp [Nat.mul_comm]⟩
  exact ⟨Equiv.ofBijective d hb, g, fun j b ↦ hd (j, b)⟩

private theorem cut_position (g : Fin (2 * n) ↪o Fin (2 * m)) (x : Fin (2 * m)) :
    (∃ y, ∀ z, g z < x ↔ z < y) ∨ ∀ z, g z < x := by
  let s := Finset.univ.filter (fun i ↦ x ≤ g i)
  by_cases hs : s.Nonempty
  · left
    refine ⟨s.min' hs, fun z ↦ ?_⟩
    have hm := (Finset.mem_filter.mp (s.min'_mem hs)).2
    constructor
    · exact fun hz ↦ g.lt_iff_lt.mp (hz.trans_le hm)
    · intro hz
      by_contra! h
      exact (s.min'_le z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).not_gt hz
  · right
    intro z
    exact lt_of_not_ge fun h ↦ hs ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

/-- Restrict the alphabet to any nonempty list of distinct bits. The
resulting walk contains every projected row, including rows read during a
run of discarded switches. -/
theorem project (h : Directed T e) (f : Fin n ↪ Fin m) (hn : 0 < n) :
    ∃ (U : Fin (2 * n) → Word n) (d : Fin n × Bool ≃ Fin (2 * n)),
      Directed U d ∧ ∀ x, ∃ y, U y = T x ∘ f := by
  have hm : 0 < m := Nat.zero_lt_of_lt (f ⟨0, hn⟩).isLt
  obtain ⟨d, g, hg⟩ := subschedule e f
  let v := T ⟨0, by omega⟩ ∘ f
  let U := fun i : Fin (2 * n) ↦ walk d v i.val
  have row (i : Fin (2 * n)) (j : Fin n) : U i j = T (g i) (f j) := by
    rw [h.eq_walk hm]
    simp only [U, walk, v, Function.comp_apply, ← Fin.lt_def, ← hg, g.lt_iff_lt]
  refine ⟨U, d, ?_, ?_⟩
  · intro i j b
    have hb (a) : U (d (j, a)) j = a := by rw [row, hg, before h]
    have he : U i j ≠ U (next i) j ↔ ∃ a, d (j, a) = i := walk_change_iff d v i j
    rw [he]
    constructor
    · rintro rfl
      exact ⟨hb b, b, rfl⟩
    · rintro ⟨hb', a, rfl⟩
      rw [hb] at hb'
      rw [hb']
  · intro x
    rcases cut_position g x with ⟨y, hy⟩ | ht
    · refine ⟨y, ?_⟩
      funext j
      rw [h.eq_walk hm x]
      simp only [U, walk, v, Function.comp_apply, ← Fin.lt_def, ← hg, hy]
    · refine ⟨⟨0, by omega⟩, ?_⟩
      funext j
      rw [h.eq_walk hm x]
      simp [U, walk, v, ← hg, ht]

end TDCSG.Tiling.SwitchCode
