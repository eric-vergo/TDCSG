/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimShiftSeam

/-!
# The checksum obstruction to exchanging the two cuts
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift

open Deletion

variable {α : Type} {a b z : α} {x y u v : List α} {m : ℕ}

private theorem weight_append (p q : List Bool) :
    weight (p ++ q) = weight p + weight q + q.length * p.count true := by
  induction p with
  | nil => simp [weight]
  | cons d p ih =>
    cases d <;> simp [weight, ih]
    ring

private theorem obstruction {p q : List Bool}
    (h : weight (p ++ q) ≡ weight (q ++ p) [MOD m])
    (hn : m = p.length + q.length) : m ∣ p.length * (p.count true + q.count true) := by
  rw [weight_append, weight_append, add_comm (weight q)] at h
  have ht := (Nat.ModEq.add_left_cancel' _ h).symm.add_left (p.length * p.count true)
  rw [← Nat.mul_add, ← Nat.add_mul, ← hn] at ht
  exact Nat.modEq_zero_iff_dvd.mp (ht.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))

section Order

variable [LinearOrder α]

private def block (z : α) (u : List α) := rise (z :: (u ++ [z]))

private theorem size (z : α) (u : List α) : (block z u).length = u.length + 1 := by
  have h (a : α) (l : List α) : (rise (a :: l)).length = l.length := by
    induction l generalizing a with
    | nil => rfl
    | cons b l ih => simp [rise, ih]
  simp [block, h]

private theorem partial_counts (a z : α) (u : List α) :
    let r := rise (a :: (u ++ [z]))
    (r.count true = 0 → z < a) ∧
    (r.count true = r.length → a ≤ z ∧ ∀ b ∈ u, a ≤ b ∧ b ≤ z) := by
  induction u generalizing a with
  | nil =>
    by_cases h : a ≤ z <;> simp [rise, h]
    grind
  | cons b l ih =>
    have ht := ih b
    have hb := List.count_le_length (a := true) (l := rise (b :: (l ++ [z])))
    by_cases h : a ≤ b <;>
      simp only [List.cons_append, rise, List.count_cons, List.length_cons,
        List.mem_cons, h, decide_true, decide_false] <;> grind

private theorem strict (hu : u.head? = some a) (hv : u.getLast? = some b) (hne : a ≠ b) (z : α) :
    0 < (block z u).count true ∧ (block z u).count true < (block z u).length := by
  obtain ⟨hl, hr⟩ := partial_counts z z u
  refine ⟨Nat.pos_of_ne_zero fun hz ↦ lt_irrefl _ (hl hz),
    lt_of_le_of_ne List.count_le_length ?_⟩
  intro he
  have ha : a ∈ u := by obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hu; simp
  have hb : b ∈ u := by obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hv; simp
  have h := (hr he).2
  exact hne ((le_antisymm (h a ha).2 (h a ha).1).trans (le_antisymm (h b hb).1 (h b hb).2))

private theorem split_rise (p q : List α) (z : α) :
    rise (p ++ z :: q) = rise (p ++ [z]) ++ rise (z :: q) := by
  induction p with
  | nil => simp [rise]
  | cons a p ih =>
    cases p with
    | nil => simp [rise]
    | cons b p => simpa only [List.cons_append, rise, List.cons.injEq, true_and] using ih

private theorem complete (hp : x.head? = some a) (hq : x.getLast? = some b) (z : α) :
    weight (block z x) + 1 = weight (rise (x ++ [b])) +
      (if b ≤ z then 1 else 0) + (if z ≤ a then x.length + 1 else 0) := by
  have ht (t : α) : rise (x ++ [t]) = rise x ++ [decide (b ≤ t)] := by
    obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.mp hq
    rw [List.append_assoc, List.singleton_append, split_rise]
    rfl
  have h : block z x = decide (z ≤ a) :: rise (x ++ [z]) := by
    obtain ⟨p, rfl⟩ := List.head?_eq_some_iff.mp hp
    rfl
  have hl := size z x
  rw [h, List.length_cons, Nat.succ.injEq] at hl
  rw [h, weight, hl, ht, ht, weight_append, weight_append]
  simp [weight]
  omega

private theorem expanded (x u v : List α) (z : α) (hx : x = u ++ z :: v)
    (hu : u.head? = some a) (hv : v.getLast? = some b) :
    weight (block z u ++ block z v) + 1 = weight (rise (x ++ [b])) +
      (if b ≤ z then 1 else 0) + (if z ≤ a then x.length + 1 else 0) := by
  have hp : x.head? = some a := by simp [hx, List.head?_append, hu]
  have hq : x.getLast? = some b := by
    rw [hx, show u ++ z :: v = (u ++ [z]) ++ v by simp]
    rw [List.getLast?_append, hv]
    rfl
  rw [← complete hp hq z]
  have he : block z x = block z u ++ block z v := by
    simp only [block, hx, List.append_assoc, List.cons_append]
    exact split_rise (z :: u) (v ++ [z]) z
  rw [he]

/-- Signed difference of right-weighted rise sums for two rival seams.
Each rise count on the right and left includes both edges incident to the lost symbol. -/
theorem swap_weight (hu : u.head? = some a) (hv : v.head? = some a)
    (hu' : u.getLast? = some b) (hv' : v.getLast? = some b) (z : α) :
    weight (rise ((u ++ z :: v) ++ [b])) +
      (u.length + 1) * (rise (z :: (v ++ [z]))).count true =
    weight (rise ((v ++ z :: u) ++ [b])) +
      (v.length + 1) * (rise (z :: (u ++ [z]))).count true := by
  have h := expanded _ u v z rfl hu hv'
  have h' := expanded _ v u z rfl hv hu'
  rw [weight_append, size, List.length_append, List.length_cons] at h h'
  have he : v.length + (u.length + 1) = u.length + (v.length + 1) := by omega
  rw [he] at h'
  unfold block at h h'
  omega

private theorem swapped (hu : u.head? = some a) (hv : v.head? = some a)
    (hu' : u.getLast? = some b) (hv' : v.getLast? = some b)
    (hn : x.length = m + 1) (hn' : y.length = m + 1)
    (hx : x = u ++ z :: v) (hy : y = v ++ z :: u)
    (hc : weight (rise (x ++ [b])) ≡ weight (rise (y ++ [b])) [MOD m + 2]) :
    m + 2 ∣ (u.length + 1) * ((block z u).count true + (block z v).count true) := by
  rw [← size z u]
  apply obstruction
  · apply Nat.ModEq.add_right_cancel' 1
    rw [expanded x u v z hx hu hv', expanded y v u z hy hv hu', hn, hn']
    exact (hc.add_right _).add_right _
  · rw [size, size]
    rw [hx, List.length_append, List.length_cons] at hn
    omega

end Order

variable [Fintype α] [Nonempty α]

/-- Add one final copy of the fixed right guard for the extra checksum position. -/
def tag (e : α ≃ Fin (Fintype.card α)) (b : α) (m : ℕ) (x : List α) :=
  checksum e (m + 1) (x ++ [b])

/-- Equal tags leave only an exchange about the same missing symbol. -/
theorem exchange {R : α → α → Prop}
    (e : α ≃ Fin (Fintype.card α)) (hx : Guard a b x) (hy : Guard a b y)
    (hr : x.IsChain R) (hs : y.IsChain R) (hab : ¬R b a)
    (hn : x.length = m + 1) (hn' : y.length = m + 1)
    (hc : tag e b m x = tag e b m y)
    (h : Clash x y) (hne : x ≠ y) :
    ∃ i, ∃ hi : i < x.length, ∃ u v, x = u ++ x[i] :: v ∧ y = v ++ x[i] :: u ∧
      i = u.length ∧
      ∃ t, 0 < t ∧ t < m + 2 ∧ m + 2 ∣ (i + 1) * t := by
  let := LinearOrder.lift' e e.injective
  obtain ⟨i, hi, j, hj, hij⟩ := h
  rcases cuts hx hy hr hs hab hi hj hij with he | ⟨u, v, hu, hv, hu', hv', h₁, h₂, hi'⟩
  · have ht := checksum_unique e (by simp [hn] : (x ++ [b]).length = m + 2)
      (by simp [hn'] : (y ++ [b]).length = m + 2) hc
      ⟨i, by simp; omega, j, by simp; omega, by
        rw [List.eraseIdx_append_of_lt_length hi, List.eraseIdx_append_of_lt_length hj, he]⟩
    exact (hne (List.append_inj_left ht (hn.trans hn'.symm))).elim
  have he : x[i] = y[j] := by
    let f := fun a ↦ (e a).val
    have ht : ((x ++ [b]).map f).sum ≡ ((y ++ [b]).map f).sum [MOD Fintype.card α] :=
      congrArg Fin.val (congrArg Prod.fst hc)
    simp only [List.map_append, List.sum_append] at ht
    replace ht := Nat.ModEq.add_right_cancel' _ ht
    rw [← ((List.getElem_cons_eraseIdx_perm hi).map f).sum_eq,
      ← ((List.getElem_cons_eraseIdx_perm hj).map f).sum_eq,
      List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, (hij.perm.map f).sum_eq] at ht
    exact e.injective (Fin.ext ((Nat.ModEq.add_right_cancel' _ ht).eq_of_lt_of_lt
      (e x[i]).isLt (e y[j]).isLt))
  rw [← he] at h₂
  have hnab : a ≠ b := by
    obtain ⟨l, rfl⟩ := hx
    exact fun he ↦ hab (he ▸ hr.rel)
  have h₃ := strict hu hu' hnab x[i]
  have h₄ := strict hv hv' hnab x[i]
  rw [size] at h₃ h₄
  have hlen := congrArg List.length h₁
  rw [List.length_append, List.length_cons] at hlen
  refine ⟨i, hi, u, v, h₁, h₂, hi',
    (block x[i] u).count true + (block x[i] v).count true, ?_, ?_, ?_⟩
  · exact Nat.add_pos_left h₃.1 _
  · omega
  · simpa only [← hi'] using swapped hu hv hu' hv' hn hn' h₁ h₂
      (congrArg Fin.val (congrArg Prod.snd hc))

end TDCSG.Smoothing.Horseshoe.Rim.RimShift
