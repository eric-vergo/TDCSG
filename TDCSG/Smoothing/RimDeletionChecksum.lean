/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimScale

/-!
# Single-deletion checksums on a finite alphabet

We use the nonbinary Tenengolts construction with the binary weights counted
from the right. All arguments work before imposing the rim adjacency rule.
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.Deletion

variable {α : Type} {m : ℕ}

/-- A common output, allowing different missing positions. -/
def Collision (x y : List α) : Prop :=
  ∃ i < x.length, ∃ j < y.length, x.eraseIdx i = y.eraseIdx j

private inductive Loss (a : α) : List α → List α → Prop
  | head (l) : Loss a (a :: l) l
  | next (b) {x y} : Loss a x y → Loss a (b :: x) (b :: y)

private theorem loss_of_lt {l : List α} {i : ℕ} (hi : i < l.length) :
    Loss l[i] l (l.eraseIdx i) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => exact .head _
    | succ i => exact .next _ (ih (Nat.lt_of_succ_lt_succ hi))

def weight : List Bool → ℕ
  | [] => 0
  | b :: l => weight l + if b then l.length + 1 else 0

private def ones : List Bool → ℕ
  | [] => 0
  | b :: l => ones l + if b then 1 else 0

private theorem ones_le (l : List Bool) : ones l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih => cases b <;> simp [ones] <;> omega

private theorem weight_bounds {a : Bool} {x l : List Bool} (h : Loss a x l) :
    x.length = l.length + 1 ∧ weight l ≤ weight x ∧ weight x ≤ weight l + x.length ∧
    (a = false → weight x ≤ weight l + ones l) ∧
    (a = true → weight l + ones l < weight x) := by
  induction h with
  | head l =>
    have := ones_le l
    cases a <;> simp [weight]; omega
  | next b h ih =>
    cases b <;> simp only [weight, ones, List.length_cons, Bool.false_eq_true,
      ↓reduceIte] <;> grind

private theorem weight_head {a : Bool} {x l : List Bool} (h : Loss a x l)
    (hw : weight x = weight (a :: l)) : x = a :: l := by
  induction h with
  | head => rfl
  | @next b x l h ih =>
    have hb := weight_bounds h
    cases b <;> cases a <;> simp only [weight, List.length_cons, List.cons.injEq,
      Bool.false_eq_true, ↓reduceIte] at hw ih ⊢ <;> grind

private theorem weight_unique {a b : Bool} {x y l : List Bool} (hx : Loss a x l)
    (hy : Loss b y l) (hw : weight x = weight y) : x = y := by
  have he : a = b := by
    have h := weight_bounds hx
    have h' := weight_bounds hy
    cases a <;> cases b <;> grind
  subst b
  induction hx generalizing y with
  | head l => exact (weight_head hy hw.symm).symm
  | @next c x l hx ih =>
    cases hy with
    | head => exact weight_head (.next c hx) hw
    | next _ hy =>
      have h := (weight_bounds hx).1
      have h' := (weight_bounds hy).1
      rw [weight, weight, h, h'] at hw
      exact congrArg (c :: ·) (ih (Nat.add_right_cancel hw) hy)

def rise [LinearOrder α] : List α → List Bool
  | a :: b :: l => decide (a ≤ b) :: rise (b :: l)
  | _ => []

private theorem length_rise [LinearOrder α] (l : List α) : (rise l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => cases l <;> simp [rise, ih]

private theorem rise_loss [LinearOrder α] {a : α} {x l : List α} (h : Loss a x l)
    (hl : l ≠ []) : ∃ b, Loss b (rise x) (rise l) := by
  induction h with
  | head l =>
    obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    exact ⟨_, .head _⟩
  | @next b x l h ih =>
    cases h with
    | head =>
      cases l with
      | nil => exact ⟨_, .head _⟩
      | cons c l =>
        by_cases e : decide (a ≤ c) = decide (b ≤ c)
        · rw [rise, rise, rise, e]
          exact ⟨_, .head _⟩
        · have e' : decide (b ≤ a) = decide (b ≤ c) := by grind
          rw [rise, rise, rise, e']
          exact ⟨_, .next _ (.head _)⟩
    | next c h =>
      obtain ⟨u, hu⟩ := ih (by simp)
      exact ⟨u, .next _ hu⟩

private theorem rise_order [LinearOrder α] {a b c : α} {x l : List α}
    (h : Loss a x l) (he : rise (b :: c :: l) = rise (c :: x)) :
    (b ≤ c ↔ c ≤ a) := by
  induction h generalizing b c with
  | head l => rw [rise, rise] at he; exact decide_eq_decide.mp (List.cons.inj he).1
  | next d h ih =>
    rw [rise, rise] at he
    have h₁ := decide_eq_decide.mp (List.cons.inj he).1
    have h₂ := ih (List.cons.inj he).2
    grind

private theorem rise_head [LinearOrder α] {a : α} {x l : List α}
    (h : Loss a x l) (he : rise (a :: l) = rise x) : a :: l = x := by
  induction h with
  | head => rfl
  | next c h ih =>
    have hac : a = c := by have := rise_order h he; grind
    subst c
    rw [rise] at he
    cases h with
    | head => rfl
    | next d h =>
      rw [rise] at he
      exact congrArg (a :: ·) (ih (List.cons.inj he).2)

private theorem rise_unique [LinearOrder α] {a : α} {x y l : List α} (hx : Loss a x l)
    (hy : Loss a y l) (he : rise x = rise y) : x = y := by
  induction hx generalizing y with
  | head => exact rise_head hy he
  | @next c x l h ih =>
    cases hy with
    | head => exact (rise_head (.next c h) he.symm).symm
    | @next _ y _ h' =>
      suffices rise x = rise y from congrArg (c :: ·) (ih h' this)
      have tail (z : List α) : (rise (c :: z)).tail = rise z := by cases z <;> rfl
      rw [← tail x, ← tail y, he]

private theorem same_rise [LinearOrder α] {a : α} {x y l : List α}
    (hx : Loss a x l) (hy : Loss a y l) (hn : x.length = m + 1) (hn' : y.length = m + 1)
    (hw : weight (rise x) ≡ weight (rise y) [MOD m + 1]) : rise x = rise y := by
  by_cases hl : l = []
  · subst l
    cases hx
    cases hy
    rfl
  obtain ⟨_, h⟩ := rise_loss hx hl
  obtain ⟨_, h'⟩ := rise_loss hy hl
  refine weight_unique h h' ?_
  have hb := weight_bounds h
  have hb' := weight_bounds h'
  rw [length_rise, hn] at hb
  rw [length_rise, hn'] at hb'
  have he := Nat.ModEq.add_left_cancel' (weight (rise l))
    (show weight (rise l) + (weight (rise x) - weight (rise l)) ≡
      weight (rise l) + (weight (rise y) - weight (rise l)) [MOD m + 1] by
        rwa [Nat.add_sub_of_le hb.2.1, Nat.add_sub_of_le hb'.2.1])
  have := he.eq_of_lt_of_lt (by omega) (by omega)
  omega

variable [Fintype α] [Nonempty α]

/-- Two residues suffice. The symbol numbering can be chosen freely. -/
def checksum (e : α ≃ Fin (Fintype.card α)) (m : ℕ) (x : List α) :
    Fin (Fintype.card α) × Fin (m + 1) :=
  letI := LinearOrder.lift' e e.injective
  (⟨(x.map (fun a ↦ (e a).val)).sum % Fintype.card α, Nat.mod_lt _ Fintype.card_pos⟩,
   ⟨weight (rise x) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

/-- Inside one checksum class, equal survivors imply equal original words. -/
theorem checksum_unique (e : α ≃ Fin (Fintype.card α)) {x y : List α}
    (hn : x.length = m + 1) (hn' : y.length = m + 1)
    (hc : checksum e m x = checksum e m y) (h : Collision x y) : x = y := by
  let := LinearOrder.lift' e e.injective
  obtain ⟨i, hi, j, hj, hij⟩ := h
  let f := fun a ↦ (e a).val
  have hs : (x.map f).sum ≡ (y.map f).sum [MOD Fintype.card α] :=
    congrArg Fin.val (congrArg Prod.fst hc)
  rw [← ((List.getElem_cons_eraseIdx_perm hi).map f).sum_eq,
    ← ((List.getElem_cons_eraseIdx_perm hj).map f).sum_eq, hij] at hs
  simp only [List.map_cons, List.sum_cons] at hs
  have he : x[i] = y[j] := e.injective (Fin.ext
    ((Nat.ModEq.add_right_cancel' _ hs).eq_of_lt_of_lt (e x[i]).isLt (e y[j]).isLt))
  have hx := loss_of_lt hi
  rw [hij, he] at hx
  apply rise_unique hx (loss_of_lt hj)
  exact same_rise hx (loss_of_lt hj) hn hn' (congrArg Fin.val (congrArg Prod.snd hc))

end TDCSG.Smoothing.Horseshoe.Rim.Deletion
