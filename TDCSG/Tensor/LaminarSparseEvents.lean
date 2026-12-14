/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarSparseBasic
public import TDCSG.Tensor.LaminarSparseSampling

/-!
# Symbol and site requirements for triangles and their competitors
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Sparse

open Finset

noncomputable section

variable {n : ℕ} {α : Type*} [DecidableEq α]

/-- Retain a separate symbol at every index. -/
def graph (d : Fin 3 → α) := univ.image fun i ↦ (i, d i)

@[simp] theorem mem_graph {d : Fin 3 → α} {i : Fin 3} {x : α} :
    (i, x) ∈ graph d ↔ d i = x := by simp [graph]

@[simp] theorem card_graph (d : Fin 3 → α) : #(graph d) = 3 := by
  rw [graph, card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
  simp

abbrev Wire (n : ℕ) := Fin 3 × Fin n

abbrev Pair (n : ℕ) := Fin 3 × Fin n × Fin n

/-- The wire-symbol and local-pair choices required by one address. -/
def request (a : Addr n) : Event (Wire n) (Pair n) :=
  (graph (fun i ↦ (a i).1) ∪ univ.image (fun i ↦ (i + 1, (a i).2)), graph a)

theorem request_triangle (d : Triple n) :
    request (triangle d) = (graph d, graph (triangle d)) := by
  refine Prod.ext (union_eq_left.mpr ?_) rfl
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact mem_graph.mpr rfl

theorem off_wire (a : Addr n) (ha : a ∉ Set.range triangle) :
    4 ≤ #(request a).1 := by
  let d := fun i ↦ (a i).1
  have h : ∃ i, d (i + 1) ≠ (a i).2 := by
    by_contra! h
    exact ha ⟨d, funext fun i ↦ Prod.ext rfl (h i)⟩
  obtain ⟨i, hi⟩ := h
  have hl : insert (i + 1, (a i).2) (graph d) ⊆ (request a).1 :=
    insert_subset (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)) subset_union_left
  have hc := card_le_card hl
  rw [card_insert_of_notMem (mt mem_graph.mp hi), card_graph] at hc
  exact hc

/-- A competitor shares the pair at the recorded site with a healthy centre. -/
def rivals (H : Finset (Triple n)) : Finset (Triple n × Fin 3 × Triple n) :=
  {x | x.1 ∈ H ∧ x.1 ≠ x.2.2 ∧ triangle x.1 x.2.1 = triangle x.2.2 x.2.1}

def joint (x : Triple n × Fin 3 × Triple n) : Event (Wire n) (Pair n) :=
  (graph x.1 ∪ graph x.2.2, graph (triangle x.1) ∪ graph (triangle x.2.2))

private theorem ext_three {d e : Triple n} (i : Fin 3)
    (h : triangle d i = triangle e i) (he : d (i + 2) = e (i + 2)) : d = e := by
  funext j
  have h3 : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
  rcases h3 i j with rfl | rfl | rfl
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · exact he

theorem card_rivals (H : Finset (Triple n)) : #(rivals H) ≤ #H * (3 * n) := by
  let f (x : Triple n × Fin 3 × Triple n) := (x.1, x.2.1, x.2.2 (x.2.1 + 2))
  have hl : #(rivals H) ≤ #(H ×ˢ (univ : Finset (Fin 3 × Fin n))) := by
    apply card_le_card_of_injOn f
    · intro x hx
      exact mem_product.mpr ⟨(mem_filter.mp hx).2.1, mem_univ _⟩
    · rintro ⟨d, i, e⟩ hx ⟨d', i', e'⟩ hy he
      obtain ⟨rfl, hpair⟩ := Prod.mk.inj he
      obtain ⟨rfl, he⟩ := Prod.mk.inj hpair
      have h := (mem_filter.mp hx).2.2.2.symm.trans (mem_filter.mp hy).2.2.2
      exact Prod.ext rfl (Prod.ext rfl (ext_three i h he))
  simpa using hl

theorem joint_counts (H : Finset (Triple n)) (x : Triple n × Fin 3 × Triple n)
    (hx : x ∈ rivals H) : 4 ≤ #(joint x).1 ∧ 5 ≤ #(joint x).2 := by
  rcases x with ⟨d, i, e⟩
  obtain ⟨_, hne, h⟩ := (mem_filter.mp hx).2
  have h2 : d (i + 2) ≠ e (i + 2) := fun he ↦ hne (ext_three i h he)
  have h3 : (i + 1) + 1 = i + 2 := add_assoc i 1 1
  constructor
  · have hl : insert (i + 2, e (i + 2)) (graph d) ⊆ graph d ∪ graph e :=
      insert_subset (mem_union_right _ (mem_graph.mpr rfl)) subset_union_left
    have hc := card_le_card hl
    rw [card_insert_of_notMem (mt mem_graph.mp h2), card_graph] at hc
    exact hc
  · let a := triangle d
    let b := triangle e
    have h1 : a (i + 1) ≠ b (i + 1) := by
      intro h'
      have he : d (i + 1 + 1) = e (i + 1 + 1) := congrArg Prod.snd h'
      exact h2 (h3 ▸ he)
    have h2' : a (i + 2) ≠ b (i + 2) := fun he ↦ h2 (congrArg Prod.fst he)
    have hn : i + 1 ≠ i + 2 := fun he ↦ (by decide : (1 : Fin 3) ≠ 2) (add_left_cancel he)
    have hl : insert (i + 1, b (i + 1)) (insert (i + 2, b (i + 2)) (graph a)) ⊆
        graph a ∪ graph b :=
      insert_subset (mem_union_right _ (mem_graph.mpr rfl))
        (insert_subset (mem_union_right _ (mem_graph.mpr rfl)) subset_union_left)
    have hc := card_le_card hl
    rw [card_insert_of_notMem (by simp [hn, h1]), card_insert_of_notMem (mt mem_graph.mp h2'),
      card_graph] at hc
    exact hc

variable {w : Sample (Wire n) (Pair n)}

theorem kept_triangle (d : Triple n) : Kept w (request (triangle d)) ↔
    (∀ i, w.1 (i, d i) = true) ∧ ∀ i, w.2 (i, triangle d i) = true := by
  rw [request_triangle]
  simp [Kept, graph]

theorem kept_joint {d e : Triple n} (hd : Kept w (request (triangle d)))
    (he : Kept w (request (triangle e))) (i : Fin 3) : Kept w (joint (d, i, e)) := by
  rw [request_triangle] at hd he
  exact ⟨fun j hj ↦ (mem_union.mp hj).elim (hd.1 j) (he.1 j),
    fun j hj ↦ (mem_union.mp hj).elim (hd.2 j) (he.2 j)⟩

/-- Choosing a different surviving triangle at every site still uses only
retained wire symbols and retained local pairs. -/
theorem kept_mix (d : Fin 3 → Triple n) (hd : ∀ i, Kept w (request (triangle (d i)))) :
    Kept w (request fun i ↦ triangle (d i) i) := by
  constructor
  · intro j hj
    rcases mem_union.mp hj with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact ((kept_triangle _).mp (hd i)).1 i
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact ((kept_triangle _).mp (hd i)).1 (i + 1)
  · intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact ((kept_triangle _).mp (hd i)).2 i

end

end TDCSG.Tensor.Laminar.Sparse
