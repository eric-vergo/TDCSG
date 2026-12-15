/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HingeSpinBasic

/-! # Full-turn words for the sign masks -/

@[expose] public section

open Equiv Metric Set TDCSG.Family

namespace TDCSG.Physics.HingeSpin

open SpinMask

noncomputable section

variable {ι : Type*} [Fintype ι] {N M : ℕ} {R : ℝ}
variable {P : Register ι N M R}

theorem Signs.congr {w : Word} {s t : ι → Prop} (h : Signs P w s)
    (he : ∀ i, s i ↔ t i) : Signs P w t := by
  rwa [show s = t from funext fun i ↦ propext (he i)] at h

theorem Signs.xor {u w : Word} {s t : ι → Prop}
    (hs : Signs P u s) (ht : Signs P w t) : Signs P (u ++ w) (fun i ↦ s i ↔ ¬ t i) := by
  classical
  refine ⟨by simp [hs.1, ht.1], fun i v ↦ ?_⟩
  rw [eval_append, Prod.snd_mul, Perm.mul_apply, ht.2, hs.2]
  by_cases h : s i <;> by_cases h' : t i <;> simp [h, h']

/-- Pull the test of a full turn back along the access permutation. -/
theorem signs_test (P : Register ι N M R) (b : Bool) (u : Word) (p : Perm ι)
    (hp : ∀ i, (eval N M R u).1 (P.site i) = P.site (p i)) :
    Signs P (test b (order N M b) u) (fun i ↦ P.active b (p i)) := by
  classical
  have ht : eval N M R (test b (order N M b) u) =
      (1, signPerm {z | (eval N M R u).1 z ∈ closedBall (center b) R}) :=
    eval_test P.radius_pos b (P.order_ne_zero b) u
  refine ⟨congrArg Prod.fst ht, fun i v ↦ ?_⟩
  rw [ht, signPerm_apply, Set.mem_ofPred_eq, hp, P.mem_closedBall_iff]

/-- A full turn is the actual scalar test of its active cycle. -/
theorem signs_full (P : Register ι N M R) (b : Bool) :
    Signs P [(b, (order N M b : ℤ))] (P.active b) := by
  simpa [test, undo] using signs_test P b [] 1 (by simp)

private def Has (P : Register ι N M R) (s : ι → Prop) : Prop := ∃ w, Signs P w s

private theorem Has.congr {s t : ι → Prop} (hs : Has P s) (h : ∀ i, s i ↔ t i) :
    Has P t := by
  obtain ⟨w, hw⟩ := hs
  exact ⟨w, hw.congr h⟩

private theorem Has.xor {s t : ι → Prop} (hs : Has P s) (ht : Has P t) :
    Has P (fun i ↦ s i ↔ ¬ t i) := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨w, hw⟩ := ht
  exact ⟨u ++ w, hu.xor hw⟩

private theorem has_empty : Has P (fun _ ↦ False) := ⟨[], rfl, by simp⟩

private theorem both_active (b : Bool) (i : ι) :
    P.active (!b) i ∧ P.active b i ↔ i = P.joint := by
  cases b
  · exact and_comm.trans (P.overlap i)
  · exact P.overlap i

private theorem active_zpow (b : Bool) (k : ℤ) (i : ι) :
    P.active b ((P.turn b ^ k) i) ↔ P.active b i := by
  have hn (k : ℕ) (i : ι) : P.active b ((P.turn b ^ k) i) ↔ P.active b i := by
    induction k generalizing i with
    | zero => simp
    | succ k ih => rw [pow_succ, Perm.mul_apply, ih, P.active_turn]
  cases k with
  | ofNat k => exact hn k i
  | negSucc k =>
    simp only [zpow_negSucc]
    have h := hn (k + 1) ((P.turn b ^ (k + 1)).symm i)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

private theorem joint_pair (b : Bool) {a : ι} (ha : P.active b a) (hne : a ≠ P.joint) :
    Has P (fun i ↦ i = P.joint ∨ i = a) := by
  obtain ⟨k, hk⟩ := P.reachable b a ha
  let p := P.turn b ^ (-(k : ℤ))
  have hap : p a = P.joint := by simp [p, ← hk]
  refine ⟨[(!b, (order N M (!b) : ℤ))] ++ test (!b) _ [(b, -(k : ℤ))],
    ((signs_full P (!b)).xor (signs_test P (!b) _ p (P.step_zpow b _))).congr ?_⟩
  intro i
  by_cases hi : P.active b i
  · have hp : P.active b (p i) := (active_zpow b _ i).mpr hi
    have hl : P.active (!b) i ↔ i = P.joint := by
      simpa [hi] using (both_active (P := P) b i)
    have hr : P.active (!b) (p i) ↔ i = a := by
      simpa [hp, ← hap, p.injective.eq_iff] using (both_active (P := P) b (p i))
    rw [hl, hr]
    by_cases h : i = P.joint <;> by_cases h' : i = a <;> simp_all
  · have hf : p i = i := Perm.zpow_apply_eq_self_of_apply_eq_self (P.turn_fixed b i hi) _
    have hj : i ≠ P.joint := fun h ↦ hi (h ▸ P.active_joint b)
    have ha' : i ≠ a := fun h ↦ hi (h ▸ ha)
    simp [hf, hj, ha']

private theorem pair (a b : ι) (hne : a ≠ b) : Has P (fun i ↦ i = a ∨ i = b) := by
  have hj (i : ι) (hi : i ≠ P.joint) : Has P (fun x ↦ x = P.joint ∨ x = i) := by
    rcases P.cover i with h | h
    · exact joint_pair false h hi
    · exact joint_pair true h hi
  by_cases ha : a = P.joint
  · exact ha ▸ hj b (fun hb ↦ hne (ha.trans hb.symm))
  by_cases hb : b = P.joint
  · exact hb ▸ (hj a ha).congr (fun _ ↦ or_comm)
  refine ((hj a ha).xor (hj b hb)).congr (fun i ↦ ?_)
  by_cases hi : i = P.joint <;> by_cases hia : i = a <;> by_cases hib : i = b <;>
    simp_all

private theorem has_even (S : Finset ι) (h : Even S.card) :
    Has P (fun i ↦ i ∈ S) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact has_empty.congr (by simp)
    have hpos := Finset.card_pos.mpr hS
    obtain ⟨a, ha⟩ := hS
    have hc := Finset.card_erase_of_mem ha
    have hab : (S.erase a).Nonempty := Finset.card_pos.mp (by
      obtain ⟨m, hm⟩ := h
      omega)
    have habpos := Finset.card_pos.mpr hab
    obtain ⟨b, hb⟩ := hab
    have hb' := Finset.mem_of_mem_erase hb
    have hne := Finset.ne_of_mem_erase hb
    have hc' := Finset.card_erase_of_mem hb
    have he : Even ((S.erase a).erase b).card := by
      obtain ⟨m, hm⟩ := h
      exact ⟨m - 1, by omega⟩
    have hlt : ((S.erase a).erase b).card < n := by omega
    refine ((pair a b hne.symm).xor (ih _ hlt _ he rfl)).congr (fun i ↦ ?_)
    by_cases hi : i = a <;> by_cases hj : i = b <;> simp_all [Finset.mem_erase]

private theorem has_of_odd (b : Bool) (h : Odd (order N M b)) (S : Finset ι) :
    Has P (fun i ↦ i ∈ S) := by
  classical
  let A := Finset.univ.filter (P.active b)
  have hA : A.card = order N M b := by
    rw [← P.card_active b, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (p := P.active b)).symm
  have hj : P.joint ∈ A := by simp [A, P.active_joint]
  have hcard : Even (A.erase P.joint).card := by
    rw [Finset.card_erase_of_mem hj, hA]
    obtain ⟨m, hm⟩ := h
    exact ⟨m, by omega⟩
  have hs : Has P (fun i ↦ i = P.joint) := by
    have hfull : Has P (P.active b) := ⟨_, signs_full P b⟩
    refine (hfull.xor (has_even _ hcard)).congr (fun i ↦ ?_)
    by_cases hi : i = P.joint <;> by_cases hbi : P.active b i <;>
      simp_all [A]
  have hsingle (a : ι) : Has P (fun i ↦ i = a) := by
    by_cases ha : a = P.joint
    · simpa [ha] using hs
    refine (hs.xor (pair P.joint a (Ne.symm ha))).congr (fun i ↦ ?_)
    by_cases hi : i = P.joint <;> by_cases hj : i = a <;> simp_all
  induction S using Finset.induction_on with
  | empty => exact has_empty.congr (by simp)
  | insert a S ha ih =>
    refine ((hsingle a).xor ih).congr (fun i ↦ ?_)
    by_cases hi : i = a <;> simp_all

/-- Every even mask is realized by products of transported full turns, as is
every mask when either disk order is odd. -/
theorem realizes (P : Register ι N M R) (S : Finset ι)
    (h : Odd N ∨ Odd M ∨ Even S.card) : ∃ w, Realizes P w S := by
  rcases h with h | h | h
  · exact has_of_odd (P := P) false h S
  · exact has_of_odd (P := P) true h S
  · exact has_even (P := P) S h

end
end TDCSG.Physics.HingeSpin
