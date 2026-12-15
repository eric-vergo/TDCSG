/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-!
# Counting completions of a residue constraint

A complete survivor word prescribes one vector of erased residues.
The Fourier tail below is independent of that vector.
-/

@[expose] public noncomputable section

open ZMod AddChar Finset

namespace TDCSG.Physics.SurplusMemory

variable {L k : ℕ} [NeZero L] {α : Type*} [Fintype α] [DecidableEq α]

/-- The occupation vector reduced modulo the phase order. -/
def residue (x : Fin k → α) (i : α) : ZMod L := Fintype.card {j // x j = i}

/-- Number of ordered strings with specified residues. -/
def completions (k : ℕ) (b : α → ZMod L) : ℕ :=
  (univ.filter fun x : Fin k → α ↦ residue x = b).card

/-- The character weight of a specified residue vector. -/
def weight (b t : α → ZMod L) : ℂ := ∏ i, stdAddChar (-b i * t i)

/-- Unnormalized Fourier coefficient of a single uniform draw. -/
def mode (t : α → ZMod L) : ℂ := ∑ i, stdAddChar (t i)

private theorem fiber (x : Fin k → α) (t : α → ZMod L) :
    ∏ j, stdAddChar (t (x j)) = ∏ i, stdAddChar (residue x i * t i) := by
  rw [← Fintype.prod_fiberwise x (fun j ↦ stdAddChar (t (x j)))]
  apply prod_congr rfl
  intro i _
  have he (j : {j // x j = i}) : t (x j) = t i := congrArg t j.property
  simp only [he, prod_const, card_univ, residue, ← nsmul_eq_mul, map_nsmul_eq_pow]

private theorem extract (b : α → ZMod L) (x : Fin k → α) :
    ∑ t, weight b t * ∏ j, stdAddChar (t (x j)) =
      if residue x = b then (L : ℂ) ^ Fintype.card α else 0 := by
  have hs (u : ZMod L) : ∑ i, stdAddChar (u * i) = if u = 0 then ↑L else 0 := by
    split_ifs with hu
    · simp [hu, ZMod.card]
    exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar L hu)
  simp_rw [fiber, weight, ← prod_mul_distrib, ← map_add_eq_mul, ← add_mul]
  rw [← Fintype.prod_sum (fun i c ↦ stdAddChar ((-b i + residue x i) * c))]
  simp only [hs, prod_ite_zero, mem_univ, forall_const, prod_const, card_univ,
    neg_add_eq_zero, ← funext_iff, eq_comm (a := b)]

/-- Exact residue count by the character table of the cyclic phase group. -/
theorem spectrum (k : ℕ) (b : α → ZMod L) :
    (L : ℂ) ^ Fintype.card α * completions k b =
      ∑ t, weight b t * mode t ^ k := by
  simp only [mode, Fintype.sum_pow, mul_sum]
  rw [sum_comm]
  simp_rw [extract]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

omit [Fintype α] [DecidableEq α] in
private theorem prod_char (s : Finset α) (a : α → ZMod L) :
    ∏ i ∈ s, stdAddChar (a i) = stdAddChar (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, map_add_eq_mul]

omit [DecidableEq α] in
private theorem constant_term (b : α → ZMod L) (hb : ∑ i, b i = k) (c : ZMod L) :
    weight b (fun _ ↦ c) * mode (fun _ : α ↦ c) ^ k = (Fintype.card α : ℂ) ^ k := by
  simp only [weight, prod_char, ← sum_mul, sum_neg_distrib, hb, mode, sum_const, card_univ,
    nsmul_eq_mul, mul_pow]
  rw [mul_left_comm, ← map_nsmul_eq_pow, nsmul_eq_mul, ← map_add_eq_mul, neg_mul,
    neg_add_cancel, map_zero_eq_one, mul_one]

/-- For every compatible vector the same tail bounds the deviation of the count.
The factor of the phase order in the main term accounts for the sum constraint. -/
theorem uniform_tail [Nonempty α] (k : ℕ) (b : α → ZMod L) (hb : ∑ i, b i = k) :
    ‖(L : ℂ) ^ Fintype.card α * completions k b - L * (Fintype.card α : ℂ) ^ k‖ ≤
      ∑ t : α → ZMod L with ¬∃ c, t = fun _ ↦ c, ‖mode t‖ ^ k := by
  let P (t : α → ZMod L) := ∃ c, t = fun _ ↦ c
  have he : univ.filter P = univ.image (fun c : ZMod L ↦ fun _ : α ↦ c) := by
    ext t
    simp [P, eq_comm (a := t)]
  have hi : Function.Injective (fun c : ZMod L ↦ fun _ : α ↦ c) := by
    obtain ⟨x⟩ := ‹Nonempty α›
    exact fun _ _ h ↦ congrFun h x
  rw [spectrum, ← sum_filter_add_sum_filter_not univ P, he, sum_image hi.injOn]
  simp only [constant_term b hb, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ ↦ ?_)
  simp [weight, norm_prod, AddChar.norm_apply]

end TDCSG.Physics.SurplusMemory
