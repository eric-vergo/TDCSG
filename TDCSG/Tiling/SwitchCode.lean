/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SwitchCodeAffine
public import TDCSG.Tiling.SwitchCodeRays

/-! # A sharp dimension bound for induced switch walks -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

namespace Ray

/-- A switch with two occupied neighbors forces the amplitude before it to
lie on the same line as the amplitude after the opposite switch. -/
theorem turn_mem (h : Directed T e) (hl : ∀ t, Local T t) (hs : Supported T V)
    (hd : ∀ t, Detects V {t}) (hk : 3 ≤ k)
    (r : Ray T V) {x : Fin (2 * m)} (hx : x ∈ fiber r) (hn : amp T V (next x) ≠ 0) :
    turn e x ∈ fiber r := by
  obtain ⟨⟨t, b⟩, rfl⟩ := e.surjective x
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  change amp T V (next (e (t, b))) j ≠ 0 at hj
  rw [turn_apply]
  let z := -conj (amp T V (e (t, !b)) j) / conj (amp T V (next (e (t, b))) j)
  have he : z • amp T V (next (e (t, !b))) = amp T V (e (t, b)) := by
    funext i
    have hcancel := (hl t).cancel h hs hk (hd t) (!b) j i
    rw [Bool.not_not] at hcancel
    unfold z
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff (by simp [hj])]
    linear_combination -hcancel
  obtain ⟨ho, hr⟩ := (mem r _).mp hx
  rw [← he] at ho hr
  rw [mem]
  have hz : z ≠ 0 := by intro hzero; simp [hzero] at ho
  rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hz)] at hr
  exact ⟨fun hzero ↦ ho (by rw [hzero, smul_zero]), hr⟩

open scoped Classical in
/-- One unit per row and a second unit if the next row is empty. -/
def cost (r : Ray T V) : ℕ :=
  (fiber r).card + ((fiber r).filter fun x ↦ amp T V (next x) = 0).card

theorem total_cost : ∑ r : Ray T V, cost r ≤ 2 * m := by
  classical
  let a := fun x ↦ if amp T V x ≠ 0 then 1 else (0 : ℕ)
  let f := fun x ↦ 1 + if amp T V (next x) = 0 then 1 else (0 : ℕ)
  have he (r : Ray T V) : cost r = ∑ x ∈ fiber r, f x := by
    simp only [cost, f, Finset.card_filter, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one]
  have hb (x) : (if amp T V x ≠ 0 then f x else 0) + a (next x) ≤ 1 + a x := by
    unfold f a
    split_ifs <;> first | decide | contradiction
  have ht := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ hb x
  let hp := Equiv.ofBijective next
    ⟨next_injective (m := m), Finite.surjective_of_injective next_injective⟩
  have hn : ∑ x, a (next x) = ∑ x, a x := Equiv.sum_comp hp a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at ht
  simp_rw [he]
  rw [sum_fibers, live, Finset.sum_filter]
  exact Nat.le_of_add_le_add_right ht

/-- No nonempty part of a line is invariant under turns. In particular, a
line always has a row followed by an unoccupied position. -/
theorem cost_lower (h : Directed T e) (hi : Function.Injective T)
    (hl : ∀ t, Local T t) (hs : Supported T V) (ha : Active V) (hc : IsCode V)
    (hd : ∀ t, Detects V {t}) (hk : 3 ≤ k) (r : Ray T V) :
    (fiber r).card + 1 ≤ cost r := by
  classical
  suffices 0 < ((fiber r).filter fun x ↦ amp T V (next x) = 0).card by unfold cost; omega
  apply Finset.card_pos.mpr
  by_contra hem
  apply nonscalar r (Finset.Subset.refl _) (nonempty r) (by omega)
  apply closed_scalar h hs hi ha hc hd _ (nonempty r)
  exact fun x hx ↦ turn_mem h hl hs hd hk r hx fun hz ↦ hem ⟨x, Finset.mem_filter.mpr ⟨hx, hz⟩⟩

theorem constant_of_cost_lt (h : Directed T e) (hi : Function.Injective T)
    (hl : ∀ t, Local T t) (hs : Supported T V) (ha : Active V) (hc : IsCode V)
    (hd : ∀ t, Detects V {t}) (hk : 3 ≤ k) (r : Ray T V) (hr : cost r < 4) :
    ∃ t b, ∀ x ∈ fiber r, T x t ≠ b := by
  classical
  have hb := cost_lower h hi hl hs ha hc hd hk r
  by_cases hem : ∀ x ∈ fiber r, amp T V (next x) = 0
  · have hcard : (fiber r).card ≤ 1 := by
      rw [cost, Finset.filter_eq_self.mpr hem] at hr
      omega
    obtain ⟨x, hx⟩ := nonempty r
    obtain ⟨⟨t, b⟩, rfl⟩ := e.surjective x
    refine ⟨t, !b, fun y hy ↦ ?_⟩
    rw [Finset.card_le_one.mp hcard y hy _ hx, before h]
    simp
  push Not at hem
  obtain ⟨x, hx, hn⟩ := hem
  have hturn := turn_mem h hl hs hd hk r hx hn
  have hne : x ≠ turn e x := by
    intro he
    apply nonscalar r (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x) (by omega)
    apply closed_scalar h hs hi ha hc hd _ (Finset.singleton_nonempty x)
    simpa using he.symm
  have he : ({x, turn e x} : Finset _) = fiber r :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hturn))
      (by rw [Finset.card_pair hne]; omega)
  obtain ⟨⟨t, b⟩, rfl⟩ := e.surjective x
  refine ⟨t, !b, ?_⟩
  rw [← he, turn_apply]
  simp [before h, after h]

end Ray

/-- Any code on an induced two-switch cycle with all sites active, correcting
every singleton erasure in logical dimension at least three, needs at least
twice that many physical bits. The encoder may omit arbitrary rows. -/
theorem card_le (h : Directed T e) (hi : Function.Injective T) (hl : ∀ t, Local T t)
    (hs : Supported T V) (ha : Active V) (hc : IsCode V)
    (hr : ∀ t, Recoverable V {t}) (hk : 3 ≤ k) : 2 * k ≤ m := by
  have : NeZero k := ⟨by omega⟩
  have hd := fun t ↦ (hr t).detects
  have hq (r : Ray T V) : 2 ≤ Ray.cost r := by
    have := Finset.card_pos.mpr (Ray.nonempty r)
    have := Ray.cost_lower h hi hl hs ha hc hd hk r
    omega
  have hlower := Ray.budget hs hi ha hc hd Ray.cost hq
    (Ray.constant_of_cost_lt h hi hl hs ha hc hd hk)
  have := hlower.trans Ray.total_cost
  omega

end TDCSG.Tiling.SwitchCode
