/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Choose

/-!
# Visiting a countable set of vertices repeatedly

In a symmetric relation with a loop at the root, a single walk from the root visits
each member of any countable set of reachable vertices infinitely often.
-/

public section

open Set

namespace Relation

variable {α : Type*} {E : α → α → Prop} {x y : α}

/-- Append a path to a finite walk, holding the endpoint fixed after the last step. -/
private theorem ReflTransGen.append_walk (h : ReflTransGen E x y) {f : ℕ → α} {k : ℕ}
    (hf : ∀ i ≥ k, f i = x) (he : ∀ i < k, E (f i) (f (i + 1))) :
    ∃ l ≥ k, ∃ g : ℕ → α, (∀ i ≤ k, g i = f i) ∧ (∀ i ≥ l, g i = y) ∧
      ∀ i < l, E (g i) (g (i + 1)) := by
  induction h with
  | refl => exact ⟨k, le_rfl, f, fun _ _ ↦ rfl, hf, he⟩
  | @tail a b _ hab ih =>
    obtain ⟨l, hl, g, hgf, hg, hstep⟩ := ih
    refine ⟨l + 1, hl.trans (Nat.le_succ _), fun i ↦ if i ≤ l then g i else b,
      fun i hi ↦ (ite_eq_left (hi.trans hl)).trans (hgf i hi),
      fun _ hi ↦ ite_eq_right (not_le.mpr hi), ?_⟩
    intro i hi
    dsimp only
    rw [ite_eq_left (Nat.le_of_lt_succ hi)]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
    · rwa [ite_eq_right (Nat.not_succ_le_self _), hg _ le_rfl]
    · rw [ite_eq_left (show i + 1 ≤ l from hlt)]
      exact hstep i hlt

/-- Starting at a vertex with a loop in a symmetric relation, there is a walk whose
every tail visits a prescribed countable set of reachable vertices. -/
theorem exists_recurrent_walk [Std.Symm E] {S : Set α} (hxx : E x x) (hS : S.Countable)
    (hreach : ∀ y ∈ S, ReflTransGen E x y) :
    ∃ v : ℕ → α, v 0 = x ∧ (∀ i, E (v i) (v (i + 1))) ∧
      ∀ m : ℕ, ∀ y ∈ S, ∃ i ≥ m, v i = y := by
  obtain ⟨target, ht⟩ := (hS.insert x).exists_eq_range (insert_nonempty _ _)
  have htarget (i : ℕ) : ReflTransGen E x (target i) := by
    have hi : target i ∈ insert x S := ht.symm ▸ mem_range_self i
    rcases mem_insert_iff.mp hi with h | h
    · rw [h]
    · exact hreach _ h
  -- A finite loop is recorded by its length and its continuation at the root.
  let Loop := {p : ℕ × (ℕ → α) // (∀ i ≥ p.1, p.2 i = x) ∧
    ∀ i < p.1, E (p.2 i) (p.2 (i + 1))}
  have hext (i : ℕ) (p : Loop) :
      ∃ q : Loop, p.1.1 < q.1.1 ∧ (∀ j ≤ p.1.1, q.1.2 j = p.1.2 j) ∧
        ∃ j ∈ Icc p.1.1 q.1.1, q.1.2 j = target i := by
    have hstep (j : ℕ) (hj : j < p.1.1 + 1) : E (p.1.2 j) (p.1.2 (j + 1)) := by
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hlt
      · rw [p.2.1 _ le_rfl, p.2.1 _ (Nat.le_succ _)]
        exact hxx
      · exact p.2.2 _ hlt
    obtain ⟨k, hk, f, hfp, hf, he⟩ := (htarget i).append_walk
      (fun j hj ↦ p.2.1 j ((Nat.le_succ _).trans hj)) hstep
    obtain ⟨l, hl, g, hgf, hg, he'⟩ :=
      (ReflTransGen.stdSymm.symm _ _ (htarget i)).append_walk hf he
    refine ⟨⟨(l, g), hg, he'⟩, hk.trans hl, fun j hj ↦ ?_, k, ⟨Nat.le_of_lt hk, hl⟩, ?_⟩
    · exact (hgf j (hj.trans (Nat.le_of_lt hk))).trans (hfp j (hj.trans (Nat.le_succ _)))
    · exact (hgf k le_rfl).trans (hf k le_rfl)
  choose extend hlt heq hvis using hext
  -- The pair (m, i) schedules a visit to target i at some index at least m.
  let start : Loop := ⟨(0, fun _ ↦ x), fun _ _ ↦ rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  let p : ℕ → Loop := Nat.rec start (fun n q ↦ extend (Nat.unpair n).2 q)
  let l (n : ℕ) := (p n).1.1
  let f (n : ℕ) := (p n).1.2
  have hl : StrictMono l := strictMono_nat_of_lt_succ fun n ↦ hlt _ (p n)
  have hstable (n m : ℕ) (hnm : n ≤ m) (i : ℕ) (hi : i ≤ l n) : f m i = f n i := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => exact (heq _ (p m) i (hi.trans (hl.monotone hnm))).trans ih
  let v (i : ℕ) := f i i
  have hv (n i : ℕ) (hi : i ≤ l n) : v i = f n i := by
    rcases le_total i n with h | h
    · exact (hstable i n h i (hl.id_le i)).symm
    · exact hstable n i h i hi
  refine ⟨v, rfl, fun i ↦ ?_, fun m y hy ↦ ?_⟩
  · rw [hv (i + 1) i ((Nat.le_succ _).trans (hl.id_le _))]
    exact (p (i + 1)).2.2 i (hl.id_le (i + 1))
  · obtain ⟨i, rfl⟩ := (show y ∈ range target from ht ▸ mem_insert_of_mem x hy)
    let n := Nat.pair m i
    obtain ⟨j, hj, he⟩ := hvis (Nat.unpair n).2 (p n)
    refine ⟨j, (Nat.left_le_pair m i).trans ((hl.id_le n).trans hj.1), ?_⟩
    rw [hv (n + 1) j hj.2]
    exact he.trans (by rw [show Nat.unpair n = (m, i) from Nat.unpair_pair _ _])

end Relation
