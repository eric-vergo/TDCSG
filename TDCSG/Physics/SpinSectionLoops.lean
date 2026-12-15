/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SpinSectionSplit

/-! # Path and loop controls for the section criterion -/

@[expose] public noncomputable section

open Equiv

namespace TDCSG.Physics.SpinSection

/-- The selected phase for a clockwise half-turn. -/
def quarter : ℂˣ := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)

theorem quarter_sq : quarter ^ 2 = -1 := by
  apply Units.ext
  simp [quarter, Complex.I_sq]

/-- A complete two-site cycle. -/
def edge {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) (h : x ≠ y) : Turn ι where
  p := swap x y
  cycle := Perm.IsSwap.isCycle ⟨x, y, h, rfl⟩
  z := quarter
  lap := by rw [Perm.support_swap h, Finset.card_pair h, quarter_sq]

theorem edge_card {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : ι} (h : x ≠ y) :
    (edge x y h).p.support.card = 2 := by
  rw [edge, Perm.support_swap h, Finset.card_pair h]

/-- Three allowed half-turns in a path. -/
def path : Set (Turn (Fin 4)) :=
  {edge 2 3 (by decide), edge 1 2 (by decide), edge 0 1 (by decide)}

theorem path_tree : Tree Finset.univ path := by
  let a := edge (0 : Fin 4) 1 (by decide)
  let b := edge (1 : Fin 4) 2 (by decide)
  let c := edge (2 : Fin 4) 3 (by decide)
  have h := (Tree.first a).attach b 1 (by decide)
  have k := h.attach c 2 (by decide)
  rw [show a.p.support ∪ b.p.support ∪ c.p.support = Finset.univ by decide] at k
  exact k

theorem path_nontrivial : path.Nontrivial := by
  refine ⟨edge 2 3 (by decide), .inl rfl, edge 1 2 (by decide), .inr (.inl rfl), fun h ↦ ?_⟩
  exact (by decide : (swap (2 : Fin 4) 3) ≠ swap 1 2) (congrArg Turn.p h)

theorem path_even : ¬ oddTurn path := by
  rintro ⟨a, ha, ho⟩
  rcases ha with rfl | rfl | ha
  · rw [edge_card] at ho; exact (by decide : ¬Odd 2) ho
  · rw [edge_card] at ho; exact (by decide : ¬Odd 2) ho
  · obtain rfl : a = edge (0 : Fin 4) 1 (by decide) := ha
    rw [edge_card] at ho
    exact (by decide : ¬Odd 2) ho

/-- Four sites give the obstruction already on a path. -/
theorem path_obstruction : ¬ Splits path := by
  rw [path_tree.splits_iff path_nontrivial]
  exact not_or.mpr ⟨path_even, by decide⟩

/-- Adding a cycle repairs this obstruction exactly at odd length. -/
theorem path_add (a : Turn (Fin 4)) :
    Splits (insert a path) ↔ Odd a.p.support.card := by
  have he : ∃ b ∈ path, Even b.p.support.card :=
    ⟨edge 2 3 (by decide), .inl rfl, by rw [edge_card]; decide⟩
  rw [path_tree.spanning path_nontrivial (Set.subset_insert a path) he]
  constructor
  · rintro (⟨b, rfl | hb, ho⟩ | ho)
    · exact ho
    · exact (path_even ⟨_, hb, ho⟩).elim
    · exact (show ¬Odd (Fintype.card (Fin 4)) by decide) ho |>.elim
  · exact fun ho ↦ .inl ⟨a, .inl rfl, ho⟩

/-- Closing the three-site path with its third edge. -/
def triangle : Set (Turn (Fin 3)) :=
  {edge 2 0 (by decide), edge 1 2 (by decide), edge 0 1 (by decide)}

/-- The triangular loop destroys the frame but preserves splitting. -/
theorem triangle_section : Splits triangle ∧ ¬ ∃ d, Frame triangle d := by
  let a := edge (0 : Fin 3) 1 (by decide)
  let b := edge (1 : Fin 3) 2 (by decide)
  let c := edge (2 : Fin 3) 0 (by decide)
  have h := (Tree.first a).attach b 1 (by decide)
  rw [show a.p.support ∪ b.p.support = Finset.univ by decide] at h
  have hn : (insert b {a} : Set _).Nontrivial :=
    ⟨b, .inl rfl, a, .inr rfl, fun he ↦ (by decide : b.p ≠ a.p) (congrArg Turn.p he)⟩
  constructor
  · exact (h.spanning hn (Set.subset_insert c _) ⟨b, .inl rfl,
      by rw [show b.p.support.card = 2 by decide]; decide⟩).mpr (.inr (by decide))
  rintro ⟨d, hd⟩
  have step (x y : Fin 3) (hxy : x ≠ y) (he : edge x y hxy ∈ triangle) :
      -d x ^ 2 = d y ^ 2 := by
    have hv := hd _ he x
    simpa only [Turn.phase, edge, Perm.support_swap hxy, Finset.mem_insert_self,
      ite_true, mul_pow, quarter_sq, neg_one_mul, swap_apply_left] using hv
  have ha := step 0 1 (by decide) (.inr (.inr rfl))
  have hb := step 1 2 (by decide) (.inr (.inl rfl))
  have hc := step 2 0 (by decide) (.inl rfl)
  rw [← hb, ← ha, neg_neg] at hc
  have hm : (-1 : ℂˣ) = 1 :=
    mul_right_cancel (show -1 * d 0 ^ 2 = 1 * d 0 ^ 2 by rwa [neg_one_mul, one_mul])
  exact (show (-1 : ℂ) ≠ 1 by norm_num) (congrArg Units.val hm)

end TDCSG.Physics.SpinSection
