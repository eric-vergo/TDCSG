/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinSectionCorrection

/-! # The section criterion for arbitrary further turns on a spanning tree -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : Set (Turn ι)} {S : Finset ι} {a : Turn ι} {p : Perm ι} {s : ι → ℂˣ}

private theorem odd_card (h : Tree S T) (ho : ∀ a ∈ T, Odd a.p.support.card) :
    Odd S.card := by
  induction h with
  | first a => exact ho a rfl
  | @attach S U _ b j hj ih =>
    have hs := ih fun a ha ↦ ho a (.inr ha)
    have hb := ho b (.inl rfl)
    have hc := Finset.card_union_add_card_inter S b.p.support
    rw [hj, Finset.card_singleton] at hc
    rw [Nat.odd_iff] at hs hb ⊢
    omega

private theorem at_least_five (h : Tree Finset.univ T) (ht : T.Nontrivial)
    (ho : ∀ a ∈ T, Odd a.p.support.card) : 5 ≤ Fintype.card ι := by
  obtain ⟨S, U, a, j, hu, hj, hall, rfl⟩ := h.last ht
  obtain ⟨hjS, _⟩ := Finset.mem_inter.mp (show j ∈ S ∩ a.p.support by rw [hj]; simp)
  obtain ⟨b, hb, _⟩ := hu.cover hjS
  have hc := Finset.card_union_add_card_inter S a.p.support
  rw [hj, hall, Finset.card_singleton, Finset.card_univ] at hc
  have ha := Nat.odd_iff.mp (ho a (.inl rfl))
  have hb' := Nat.odd_iff.mp (ho b (.inr hb))
  have := Finset.card_le_card (hu.support_subset hb)
  have := a.cycle.two_le_card_support
  have := b.cycle.two_le_card_support
  omega

private theorem pure {d : ι → ℂˣ}
    (hturn : ∀ a ∈ T, Reach T a.p (fun i ↦ d (a.p i) / d i)) (h : Reach T p s) :
    Reach T p (fun i ↦ d (p i) / d i) := by
  induction h with
  | one => simp only [Perm.one_apply, div_self']; exact .one
  | step ha => exact hturn _ ha
  | mul _ _ ih ik => simpa only [Perm.mul_apply, div_mul_div_cancel] using ih.mul ik
  | inv _ ih => simpa using ih.inv

variable {U : Set (Turn ι)}

/-- Even if a new turn enlarges an alternating position group to the symmetric one,
the old frame ratios are still available for all the new positions. -/
theorem Tree.odd_extension (h : Tree Finset.univ U) (hu : U.Nontrivial) (hs : U ⊆ T)
    (ho : ∀ a ∈ U, Odd a.p.support.card) {d : ι → ℂˣ} (hd : Frame U d)
    (hp : p ∈ position T) : Reach T p (fun i ↦ d (p i) / d i) := by
  obtain ⟨a, ha⟩ := hu.nonempty
  have hodd : oddTurn U := ⟨_, ha, ho a ha⟩
  have halt (g : Perm ι) (hg : g ∈ alternatingGroup ι) :
      Reach T g (fun i ↦ d (g i) / d i) :=
    Reach.mono ((h.fibre hu hd _ _).mpr ⟨h.alternating hu hg, by simp, .inl hodd⟩) hs
  have hsgn (v : ι → ℂˣ) (hv : ∀ i, v i ^ 2 = 1) : Reach T 1 v :=
    Reach.mono ((h.kernel hu v).mpr ⟨hv, .inl hodd⟩) hs
  obtain ⟨s, hs'⟩ := hp
  refine pure (fun b hb ↦ ?_) hs'
  rcases Nat.even_or_odd b.p.support.card with he | he
  · obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := b.p.support) (t := Finset.univ) (by
        have hn := Nat.odd_iff.mp (odd_card h ho)
        have hl := Finset.card_le_card (Finset.subset_univ b.p.support)
        rw [Nat.even_iff] at he
        omega)
    exact correct_turn (at_least_five h hu ho) d halt hsgn hb (Perm.notMem_support.mp hr)
  · exact halt _ (Perm.mem_alternatingGroup.mpr (by rw [b.cycle.sign, he.neg_one_pow, neg_neg]))

/-- A family containing a spanning tree of at least two full cycles splits precisely
at odd register size or with some odd cycle. Extra turns may meet arbitrarily many sites. -/
theorem Tree.spanning_iff (h : Tree Finset.univ U) (hu : U.Nontrivial) (hs : U ⊆ T) :
    Splits T ↔ oddTurn T ∨ Odd (Fintype.card ι) := by
  by_cases he : ∃ a ∈ U, Even a.p.support.card
  · exact h.spanning hu hs he
  have ho (a : Turn ι) (ha : a ∈ U) : Odd a.p.support.card :=
    Nat.not_even_iff_odd.mp fun hv ↦ he ⟨_, ha, hv⟩
  obtain ⟨a, ha⟩ := hu.nonempty
  obtain ⟨d, hd⟩ := h.frame
  refine iff_of_true ?_ (.inl ⟨_, hs ha, ho a ha⟩)
  exact ⟨fun p i ↦ d (p.val i) / d i,
    fun p ↦ h.odd_extension hu hs ho hd p.property,
    fun p q i ↦ by simp [Subgroup.smul_def, Perm.smul_def]⟩

end TDCSG.Physics.SpinSection
