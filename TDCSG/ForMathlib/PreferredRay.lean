/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Choose

/-!
# A preferred shortest ray

In a finitely branching directed graph with infinitely many vertices reachable from a root,
one can choose a ray from the root whose segments are shortest and minimize the first
edge label among all shortest paths with the same endpoints.
-/

@[expose] public section

open Set

namespace Relation

variable {α β : Type*} [LinearOrder β] {E : α → α → Prop} {o : α}

namespace PreferredRay

variable {a b : α} {n m : ℕ}

/-- Reachability along exactly `n` edges. -/
private inductive Steps (E : α → α → Prop) (o : α) : α → ℕ → Prop
  | refl : Steps E o o 0
  | tail {a b : α} {n : ℕ} : Steps E o a n → E a b → Steps E o b (n + 1)

/-- The distance from the root is exactly `n`. -/
private def Shortest (E : α → α → Prop) (o a : α) (n : ℕ) : Prop :=
  Steps E o a n ∧ ∀ m, Steps E o a m → n ≤ m

private theorem Shortest.unique (hn : Shortest E o a n) (hm : Shortest E o a m) : n = m :=
  le_antisymm (hn.2 m hm.1) (hm.2 n hn.1)

/-- Edges which increase the distance from the root by one. -/
private def Forward (E : α → α → Prop) (o a b : α) : Prop :=
  E a b ∧ ∀ n, Shortest E o a n → Shortest E o b (n + 1)

/-- Every prefix of a shortest path is shortest. -/
private theorem Shortest.prefix (hb : Shortest E o b (n + 1)) (ha : Steps E o a n)
    (hab : E a b) : Shortest E o a n ∧ Forward E o a b := by
  have h : Shortest E o a n :=
    ⟨ha, fun m hm ↦ Nat.succ_le_succ_iff.1 (hb.2 _ (hm.tail hab))⟩
  refine ⟨h, hab, fun m hm ↦ ?_⟩
  rwa [hm.unique h]

/-- Keeping only forward edges preserves reachability from the root. -/
private theorem forward_reachable (ha : ReflTransGen E o a) :
    ReflTransGen (Forward E o) o a := by
  classical
  have hex : ∃ n, Steps E o a n := by
    induction ha with
    | refl => exact ⟨0, .refl⟩
    | tail _ e ih => exact ⟨_, ih.choose_spec.tail e⟩
  suffices ∀ {x n}, Steps E o x n → Shortest E o x n → ReflTransGen (Forward E o) o x from
    this (Nat.find_spec hex) ⟨Nat.find_spec hex, fun _ ↦ Nat.find_min' hex⟩
  intro x n h
  induction h with
  | refl => exact fun _ ↦ .refl
  | tail h e ih =>
    intro hs
    obtain ⟨hprev, hstep⟩ := hs.prefix h e
    exact (ih hprev).tail hstep

/-- A vertex has infinitely many reachable descendants. -/
private def Branches (E : α → α → Prop) (a : α) : Prop :=
  {z | ReflTransGen E a z}.Infinite

/-- Choose the least label among the successors with infinitely many descendants. -/
private theorem greedy_ray (f : α → α → β) (hfinite : ∀ x, {y | E x y}.Finite)
    (hinfinite : Branches E o) :
    ∃ x : ℕ → α, x 0 = o ∧ (∀ i, Branches E (x i)) ∧ (∀ i, E (x i) (x (i + 1))) ∧
      ∀ i y, E (x i) y → Branches E y → f (x i) (x (i + 1)) ≤ f (x i) y := by
  let V := {a // Branches E a}
  have hstep (a : V) : ∃ b : V, E a b ∧ ∀ y, E a y → Branches E y → f a b ≤ f a y := by
    let S := {y | E a y ∧ Branches E y}
    have hS : S.Finite := (hfinite a).subset fun _ h ↦ h.1
    have hne : S.Nonempty := by
      by_contra h
      have hfin (y : α) (hy : E a y) : {z | ReflTransGen E y z}.Finite :=
        not_infinite.1 fun h' ↦ h ⟨y, hy, h'⟩
      apply a.property (((hfinite a).biUnion hfin).insert a.val |>.subset ?_)
      intro z hz
      rcases ReflTransGen.cases_head hz with rfl | ⟨y, hy, hyz⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_iUnion₂.2 ⟨y, hy, hyz⟩)
    obtain ⟨b, hb, hmin⟩ := S.exists_min_image (f a) hS hne
    exact ⟨⟨b, hb.2⟩, hb.1, fun y hy h ↦ hmin y ⟨hy, h⟩⟩
  choose next hE hmin using hstep
  let v : ℕ → V := Nat.rec ⟨o, hinfinite⟩ (fun _ a ↦ next a)
  exact ⟨fun i ↦ (v i).val, rfl, fun i ↦ (v i).property, fun i ↦ hE (v i), fun i ↦ hmin (v i)⟩

end PreferredRay

open PreferredRay

/-- A root with infinitely many reachable vertices in a finitely branching relation starts
an injective ray. Every segment is shortest between its endpoints and, for a nonempty
segment, has least first edge label among such shortest walks. -/
theorem exists_preferred_ray (f : α → α → β) (hfinite : ∀ x, {y | E x y}.Finite)
    (hinfinite : {y | ReflTransGen E o y}.Infinite) :
    ∃ x : ℕ → α, x 0 = o ∧ Function.Injective x ∧ (∀ i, E (x i) (x (i + 1))) ∧
      ∀ (i m k : ℕ) (y : ℕ → α), (∀ j < k, E (y j) (y (j + 1))) →
        y 0 = x i → y k = x (i + m) →
          m ≤ k ∧ (m = k → 0 < m → f (x i) (x (i + 1)) ≤ f (y 0) (y 1)) := by
  have hfin (a : α) : {b | Forward E o a b}.Finite := (hfinite a).subset fun _ h ↦ h.1
  have hinf : Branches (Forward E o) o := hinfinite.mono fun _ h ↦ forward_reachable h
  obtain ⟨x, hx, hbranch, hstep, hmin⟩ := greedy_ray f hfin hinf
  have hdist (i : ℕ) : Shortest E o (x i) i := by
    induction i with
    | zero => rw [hx]; exact ⟨.refl, fun n _ ↦ Nat.zero_le n⟩
    | succ i ih => exact (hstep i).2 i ih
  refine ⟨x, hx, ?_, fun i ↦ (hstep i).1, ?_⟩
  · intro i j hij
    exact (hdist i).unique (hij.symm ▸ hdist j)
  intro i m k y hy hstart hend
  have hpath (j : ℕ) (hj : j ≤ k) : Steps E o (y j) (i + j) := by
    induction j with
    | zero => rw [hstart]; exact (hdist i).1
    | succ j ih => exact (ih (Nat.le_of_succ_le hj)).tail (hy j hj)
  have htarget : Shortest E o (y k) (i + m) := hend.symm ▸ hdist (i + m)
  refine ⟨Nat.le_of_add_le_add_left (htarget.2 _ (hpath k le_rfl)), ?_⟩
  rintro rfl hm
  -- A tied path to the ray also uses forward edges and inherits infinitely many descendants.
  have hback (j : ℕ) (hj : j ≤ m) : Shortest E o (y j) (i + j) ∧ Branches (Forward E o) (y j) := by
    induction hj using Nat.decreasingInduction with
    | self => exact ⟨htarget, hend.symm ▸ hbranch (i + m)⟩
    | of_succ j hj ih =>
      obtain ⟨hprev, hforward⟩ := ih.1.prefix (hpath j hj.le) (hy j hj)
      exact ⟨hprev, Set.Infinite.mono (fun _ h ↦ ReflTransGen.head hforward h) ih.2⟩
  obtain ⟨h1, hbranch1⟩ := hback 1 hm
  have hforward := (h1.prefix (hpath 0 hm.le) (hy 0 hm)).2
  rw [hstart] at hforward ⊢
  exact hmin i _ hforward hbranch1

end Relation

end
