/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RouteSpectrumMasks
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! # The odd girth of a family of equality tests -/

@[expose] public section

open SimpleGraph SimpleGraph.Walk

namespace TDCSG.Physics.RouteSpectrum

variable {ι J : Type*}

private theorem shorter_walk {G : SimpleGraph ι} {u v : ι} (p : G.Walk u v)
    (h : ¬p.IsPath) :
    ∃ w, ∃ q : G.Walk w w, ∃ r : G.Walk u v, 0 < q.length ∧
      p.length = q.length + r.length := by
  induction p with
  | nil => exact absurd IsPath.nil h
  | @cons u v w huv p ih =>
    by_cases hp : p.IsPath
    · obtain ⟨q, r, rfl⟩ := mem_support_iff_exists_append.mp
        (show u ∈ p.support by by_contra hn; exact h (hp.cons hn))
      exact ⟨u, .cons huv q, r, by simp, by simp [add_right_comm]⟩
    obtain ⟨x, q, r, hq, hr⟩ := ih hp
    exact ⟨x, q, .cons huv r, hq, by simp [hr, add_assoc]⟩

/-- A shortest odd closed walk is a simple cycle. -/
theorem odd_cycle_of_not_bipartite {G : SimpleGraph ι} (h : ¬ G.IsBipartite) :
    ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ Odd p.length := by
  classical
  rw [isBipartite_iff_forall_walk_even_length] at h
  push Not at h
  let hit := fun n : ℕ ↦ ∃ v, ∃ p : G.Walk v v, Odd p.length ∧ p.length = n
  have H : ∃ n, hit n := by
    obtain ⟨v, p, hp⟩ := h
    exact ⟨p.length, v, p, hp, rfl⟩
  obtain ⟨v, p, hp, he⟩ := Nat.find_spec H
  have hmin {x} (q : G.Walk x x) (hq : Odd q.length) : p.length ≤ q.length :=
    he ▸ Nat.find_min' H (show hit q.length from ⟨_, q, hq, rfl⟩)
  refine ⟨v, p, ?_, hp⟩
  cases p with
  | nil => simp at hp
  | cons e p =>
    rw [isCycle_iff_isPath_tail_and_le_length]
    have ho := Nat.odd_iff.mp hp
    rw [length_cons] at ho
    constructor
    · simp only [getVert_cons_succ, tail_cons, isPath_copy]
      by_contra hn
      obtain ⟨x, q, r, hq, hr⟩ := shorter_walk p hn
      by_cases hodd : Odd q.length
      · have hm := hmin q hodd
        rw [length_cons] at hm
        omega
      have hm := hmin (cons e r) (by
        rw [Nat.odd_iff, length_cons]
        rw [Nat.odd_iff] at hodd
        omega)
      simp only [length_cons] at hm
      omega
    rw [length_cons]
    have hn : 0 < p.length := by
      cases p with
      | nil => exact (e.ne rfl).elim
      | cons => simp
    omega

/-- One edge for each bit comparison. Parallel tests need only one edge. -/
def graph (a b : J → ι) (A : Finset J) : SimpleGraph ι :=
  fromEdgeSet ((fun j ↦ s(a j, b j)) '' (A : Set J))

variable {a b : J → ι} {A : Finset J}

private theorem edge {u v : ι} (h : (graph a b A).Adj u v) :
    ∃ j ∈ A, a j = u ∧ b j = v ∨ a j = v ∧ b j = u := by
  simpa only [Set.mem_image, Finset.mem_coe, Sym2.eq_iff] using (fromEdgeSet_adj _).mp h |>.1

private theorem not_bipartite (h : ∀ j ∈ A, a j ≠ b j)
    (hc : ∀ x : ι → ZMod 2, ∃ j ∈ A, x (a j) = x (b j)) :
    ¬ (graph a b A).IsBipartite := by
  rintro ⟨f⟩
  let e : Fin 2 ≃ ZMod 2 := Fintype.equivOfCardEq (by simp [ZMod.card])
  obtain ⟨j, hj, he⟩ := hc (fun i ↦ e (f i))
  have ht : (graph a b A).Adj (a j) (b j) := (fromEdgeSet_adj _).mpr
    ⟨⟨j, hj, rfl⟩, h j hj⟩
  exact f.valid ht (e.injective he)

private theorem walk_tests {u v : ι} (p : (graph a b A).Walk u v) :
    ∃ B ⊆ A, B.card ≤ p.length ∧
      ∀ x : ι → ZMod 2, (∀ j ∈ B, x (a j) ≠ x (b j)) → (Even p.length ↔ x u = x v) := by
  classical
  induction p with
  | nil => exact ⟨∅, by simp⟩
  | @cons u v w e p ih =>
    obtain ⟨B, hB, hl, ht⟩ := ih
    obtain ⟨j, hj, he⟩ := edge e
    refine ⟨insert j B, Finset.insert_subset hj hB, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hl)
    intro x hx
    rw [length_cons, Nat.even_add_one, ht x (fun k hk ↦ hx k (Finset.mem_insert_of_mem hk))]
    have hu : x u ≠ x v := by
      have hn := hx j (Finset.mem_insert_self _ _)
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn
      · exact hn.symm
    exact (by decide +kernel : ∀ a b c : ZMod 2, a ≠ b → (¬ b = c ↔ a = c)) _ _ _ hu

/-- The least number of equality tests covering all free bit assignments equals the
shortest odd cycle length. The equivalence for every budget also covers bipartite graphs. -/
theorem odd_girth_iff (h : ∀ j ∈ A, a j ≠ b j) (k : ℕ) :
    (∃ B ⊆ A, B.card ≤ k ∧ ∀ x : ι → ZMod 2, ∃ j ∈ B, x (a j) = x (b j)) ↔
      ∃ v, ∃ p : (graph a b A).Walk v v, p.IsCycle ∧ Odd p.length ∧ p.length ≤ k := by
  classical
  constructor
  · rintro ⟨B, hB, hk, hc⟩
    obtain ⟨v, p, hp, ho⟩ := odd_cycle_of_not_bipartite
      (not_bipartite (fun j hj ↦ h j (hB hj)) hc)
    have hg : graph a b B ≤ graph a b A := by
      intro u v huv
      exact (fromEdgeSet_adj _).mpr
        ⟨Set.image_mono (Finset.coe_subset.mpr hB) ((fromEdgeSet_adj _).mp huv).1, huv.ne⟩
    refine ⟨v, p.mapLe hg, hp.mapLe hg, by simpa using ho, ?_⟩
    rw [length_mapLe]
    have hs : (graph a b B).edgeSet ⊆ ↑(B.image (fun j ↦ s(a j, b j))) := by
      rw [graph, edgeSet_fromEdgeSet, Finset.coe_image]
      exact Set.sdiff_subset
    exact (hp.isTrail.edges_nodup.length_le_ncard (Finset.finite_toSet _)
      (fun _ he ↦ hs (p.edges_subset_edgeSet he))).trans (by
        rw [Set.ncard_coe_finset]
        exact Finset.card_image_le.trans hk) |>.trans' (length_edges p).ge
  rintro ⟨v, p, -, ho, hk⟩
  obtain ⟨B, hB, hl, ht⟩ := walk_tests p
  refine ⟨B, hB, hl.trans hk, fun x ↦ ?_⟩
  by_contra! hn
  exact (Nat.not_even_iff_odd.mpr ho) ((ht x hn).mpr rfl)

end TDCSG.Physics.RouteSpectrum
end
