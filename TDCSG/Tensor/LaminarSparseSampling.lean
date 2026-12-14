/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarField

/-!
# Counting events requiring two families of independent choices
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Sparse

open Finset

noncomputable section

variable {X Y A : Type*} [Fintype X] [Fintype Y]

/-- An independent decision at every symbol. -/
def weight (r : ℝ) (w : X → Bool) : ℝ := ∏ i, if w i then r else 1 - r

open Classical in
private theorem weight_kept (r : ℝ) (t : Finset X) :
    ∑ w : X → Bool, (if ∀ i ∈ t, w i = true then weight r w else 0) = r ^ #t := by
  let f (i : X) (b : Bool) : ℝ :=
    (if i ∈ t → b = true then 1 else 0) * (if b then r else 1 - r)
  have h (w : X → Bool) : (∏ i, f i (w i)) =
      if ∀ i ∈ t, w i = true then weight r w else 0 := by
    unfold f
    rw [prod_mul_distrib, prod_boole]
    simp [ite_mul, weight]
  simp_rw [← h]
  rw [← Fintype.prod_sum f]
  have hf (i : X) : ∑ b, f i b = if i ∈ t then r else 1 := by
    by_cases hi : i ∈ t <;> simp [f, hi]
  simp_rw [hf]
  rw [prod_ite_mem]
  simp

/-- A single event specifies every symbol and every site pair required. -/
abbrev Event (X Y : Type*) := Finset X × Finset Y

abbrev Sample (X Y : Type*) := (X → Bool) × (Y → Bool)

def Kept (w : Sample X Y) (t : Event X Y) : Prop :=
  (∀ i ∈ t.1, w.1 i = true) ∧ ∀ j ∈ t.2, w.2 j = true

open Classical in
def average (s p : ℝ) (f : Sample X Y → ℝ) : ℝ :=
  ∑ w, weight s w.1 * weight p w.2 * f w

open Classical in
theorem average_count (s p : ℝ) (B : Finset A) (f : A → Event X Y) :
    average s p (fun w ↦ (#{a ∈ B | Kept w (f a)} : ℝ)) =
      ∑ a ∈ B, s ^ #(f a).1 * p ^ #(f a).2 := by
  unfold average
  simp_rw [← sum_boole, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← weight_kept s (f a).1, ← weight_kept p (f a).2, sum_mul, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  have hi (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] (a b : ℝ) :
      a * b * (if P ∧ Q then 1 else 0) = (if P then a else 0) * (if Q then b else 0) := by
    by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]
  exact @hi (∀ i ∈ (f a).1, x i = true) (∀ j ∈ (f a).2, y j = true)
    _ _ (propDecidable _) _ _

private theorem weight_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (w : X → Bool) : 0 ≤ weight r w :=
  prod_nonneg fun _ _ ↦ ite_nonneg hr.1 (sub_nonneg.mpr hr.2)

open Classical in
private theorem weight_sum (u : ℝ) : ∑ w : X → Bool, weight u w = 1 := by
  simpa using weight_kept u (∅ : Finset X)

open Classical in
private theorem average_const (s p r : ℝ) :
    average (X := X) (Y := Y) s p (fun _ ↦ r) = r := by
  rw [average, ← sum_mul, Fintype.sum_prod_type]
  simp [← mul_sum, weight_sum]

variable {U V : Type*} [Finite U] [Finite V]

open Classical in
/-- Average a pointwise inequality charging failures to two lists of events. -/
theorem average_bound {B C : Type*} {s p R : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (D : Finset A) (M : Finset B) (N : Finset C)
    (f : A → Event U V) (g : B → Event U V) (h : C → Event U V)
    (he : ∀ w : Sample U V, (#{a ∈ D | Kept w (f a)} : ℝ) ≤
        R + (#{b ∈ M | Kept w (g b)} : ℝ) + (#{c ∈ N | Kept w (h c)} : ℝ)) :
    ∑ a ∈ D, s ^ #(f a).1 * p ^ #(f a).2 ≤
      R + (∑ b ∈ M, s ^ #(g b).1 * p ^ #(g b).2) +
        ∑ c ∈ N, s ^ #(h c).1 * p ^ #(h c).2 := by
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  rw [← average_count, ← average_count, ← average_count,
    ← average_const (X := U) (Y := V) s p R]
  unfold average
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun w _ ↦ ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (he w) (mul_nonneg (weight_nonneg hs _) (weight_nonneg hp _))

end

end TDCSG.Tensor.Laminar.Sparse
