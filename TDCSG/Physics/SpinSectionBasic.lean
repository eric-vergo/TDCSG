/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinSectionTransfer
public import Mathlib.Basic.Complex.Basic

/-! # Spin lifts of complete cycles -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One complete active cycle with a constant phase and spin holonomy `-1`. -/
structure Turn (ι : Type*) [Fintype ι] [DecidableEq ι] where
  p : Perm ι
  cycle : p.IsCycle
  z : ℂˣ
  lap : z ^ p.support.card = -1

/-- Sites outside this cycle are inactive. -/
def Turn.phase (a : Turn ι) (i : ι) : ℂˣ := if i ∈ a.p.support then a.z else 1

/-- Attach each further cycle at exactly one point of the existing union. -/
inductive Tree : Finset ι → Set (Turn ι) → Prop
  | first (a : Turn ι) : Tree a.p.support {a}
  | attach {S T} (h : Tree S T) (a : Turn ι) (j : ι)
      (joint : S ∩ a.p.support = {j}) : Tree (S ∪ a.p.support) (insert a T)

/-- Signed words, including inverses. Multiplication acts rightmost first. -/
inductive Reach (T : Set (Turn ι)) : Perm ι → (ι → ℂˣ) → Prop
  | one : Reach T 1 1
  | step {a} (ha : a ∈ T) : Reach T a.p a.phase
  | mul {p q s t} (h : Reach T p s) (k : Reach T q t) :
      Reach T (p * q) (fun i ↦ s (q i) * t i)
  | inv {p s} (h : Reach T p s) : Reach T p⁻¹ (fun i ↦ (s (p⁻¹ i))⁻¹)

/-- Permutations realized by words in the specified turns. -/
def position (T : Set (Turn ι)) : Subgroup (Perm ι) where
  carrier := {p | ∃ s, Reach T p s}
  one_mem' := ⟨_, .one⟩
  mul_mem' := by rintro p q ⟨_, h⟩ ⟨_, k⟩; exact ⟨_, h.mul k⟩
  inv_mem' := by rintro p ⟨_, h⟩; exact ⟨_, h.inv⟩

/-- At least one of the specified cycles has odd length. -/
def oddTurn (T : Set (Turn ι)) := ∃ a ∈ T, Odd a.p.support.card

/-- Permutation sign, included in the nonzero complex scalars. -/
def signature : Perm ι →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp Perm.sign

/-- A multiplicative choice of attained rows over all attained permutations. -/
def Splits (T : Set (Turn ι)) := Compatible (fun p : position T ↦ Reach T p.val)

variable {T U : Set (Turn ι)} {S : Finset ι} {a : Turn ι} {p : Perm ι} {s : ι → ℂˣ}

theorem Reach.mono (h : Reach T p s) (hTU : T ⊆ U) : Reach U p s := by
  induction h with
  | one => exact .one
  | step ha => exact .step (hTU ha)
  | mul _ _ uh vh => exact uh.mul vh
  | inv _ ih => exact ih.inv

theorem position_mono (hTU : T ⊆ U) : position T ≤ position U := by
  rintro q ⟨t, ht⟩
  exact ⟨t, ht.mono hTU⟩

theorem mem_position (ha : a ∈ T) : a.p ∈ position T := ⟨_, .step ha⟩

theorem Tree.support_subset (h : Tree S T) (ha : a ∈ T) : a.p.support ⊆ S := by
  induction h with
  | first b =>
    obtain rfl : a = b := ha
    exact Finset.Subset.refl _
  | attach _ b _ _ ih =>
    rcases ha with rfl | ha
    · exact Finset.subset_union_right
    · exact Finset.Subset.trans (ih ha) Finset.subset_union_left

theorem Tree.cover (h : Tree S T) {i : ι} (hi : i ∈ S) :
    ∃ a ∈ T, i ∈ a.p.support := by
  induction h with
  | first a => exact ⟨a, rfl, hi⟩
  | attach _ b _ _ ih =>
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨a, ha, hia⟩ := ih hi
      exact ⟨a, .inr ha, hia⟩
    · exact ⟨b, .inl rfl, hi⟩

theorem Tree.fixed (h : Tree S T) (hp : p ∈ position T) {i : ι} (hi : i ∉ S) :
    p i = i := by
  obtain ⟨s, hs⟩ := hp
  induction hs with
  | one => rfl
  | step ha => exact Perm.notMem_support.mp fun h' ↦ hi (h.support_subset ha h')
  | mul _ _ hu hv => rw [Perm.mul_apply, hv, hu]
  | @inv q _ _ ih => exact q.symm_apply_eq.mpr ih.symm

theorem Tree.transitive (h : Tree S T) {x y : ι} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ p ∈ position T, p x = y := by
  induction h generalizing x y with
  | first a =>
    obtain ⟨n, hn⟩ := a.cycle.sameCycle (Perm.mem_support.mp hx) (Perm.mem_support.mp hy)
    exact ⟨_, (position {a}).zpow_mem (mem_position (a := a) rfl) n, hn⟩
  | @attach S T _ a j hj ih =>
    obtain ⟨hjS, hja⟩ := Finset.mem_inter.mp (hj.symm ▸ Finset.mem_singleton_self j :
      j ∈ S ∩ a.p.support)
    have aux (i : ι) (hi : i ∈ S ∪ a.p.support) :
        ∃ p ∈ position (insert a T), p j = i := by
      rcases Finset.mem_union.mp hi with hi | hi
      · obtain ⟨p, hp, hpi⟩ := ih hjS hi
        exact ⟨_, position_mono (Set.subset_insert a T) hp, hpi⟩
      · obtain ⟨n, hn⟩ := a.cycle.sameCycle (Perm.mem_support.mp hja) (Perm.mem_support.mp hi)
        exact ⟨_, (position (insert a T)).zpow_mem (mem_position (a := a) (.inl rfl)) n, hn⟩
    obtain ⟨p, hp, rfl⟩ := aux x hx
    obtain ⟨q, hq, rfl⟩ := aux y hy
    exact ⟨q * p⁻¹, (position _).mul_mem hq ((position _).inv_mem hp), by simp⟩

theorem Turn.product (a : Turn ι) : ∏ i, a.phase i = -1 := by
  simp only [phase, ← Finset.prod_filter, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, a.lap]

theorem Turn.power (ha : a ∈ T) (n : ℕ) :
    Reach T (a.p ^ n) (fun i ↦ a.phase i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .one
  | succ n ih =>
    simpa only [pow_succ, phase, Perm.apply_mem_support] using ih.mul (.step ha)

theorem Turn.full (ha : a ∈ T) :
    Reach T 1 (fun i ↦ if i ∈ a.p.support then -1 else 1) := by
  simpa only [pow_orderOf_eq_one, phase, ite_pow, one_pow, ← a.cycle.orderOf,
    show a.z ^ orderOf a.p = -1 by rw [a.cycle.orderOf, a.lap]] using Turn.power ha (orderOf a.p)

theorem signature_neg {q : Perm ι} (hq : Perm.sign q = -1) : signature q = -1 := by
  simp [signature, hq]

theorem signature_sq (q : Perm ι) : signature q ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Perm.sign q) with h | h
  · simp [signature, h]
  · simp [signature_neg h]

/-- If every turn has even length, the phase product records the sign of the permutation. -/
theorem Reach.product (h : Reach T p s) (hT : ¬ oddTurn T) : ∏ i, s i = signature p := by
  induction h with
  | one => simp
  | @step a ha =>
    have he : Even a.p.support.card := Nat.not_odd_iff_even.mp fun ho ↦ hT ⟨_, ha, ho⟩
    rw [Turn.product, signature_neg (by rw [a.cycle.sign, he.neg_one_pow])]
  | @mul p q s t _ _ ih ik =>
    rw [Finset.prod_mul_distrib, Equiv.prod_comp q s, ih, ik, map_mul]
  | @inv p s _ ih =>
    rw [Finset.prod_inv_distrib, Equiv.prod_comp p⁻¹ s, ih, map_inv]

end TDCSG.Physics.SpinSection
