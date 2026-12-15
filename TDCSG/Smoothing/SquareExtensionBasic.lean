/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.SquareLiftWords
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.GroupTheory.Perm.Sign

/-!
# The phase fibres of the two-square action

The site colours give local congruences and the permutation sign gives the total tick residue.
Pair loops then generate the full fibre allowed by those congruences.
-/

@[expose] public section

namespace TDCSG.Smoothing.SquareExtension

open SquareLift
open scoped BigOperators

/-- A bipartite colouring of the square chart. -/
def color : Site → Fin 2 := ![0, 1, 0, 1, 1, 0]

/-- Reduction of an eighth-turn tick modulo two. -/
def parity (e : Fin 8) : Fin 2 := Fin.ofNat 2 e.val

/-- Embed fourth-turn ticks as even eighth-turn ticks. -/
def double (e : Fin 4) : Fin 8 := Fin.ofNat 8 (2 * e.val)

theorem parity_add (e f : Fin 8) : parity (e + f) = parity e + parity f := by
  revert e f
  decide +kernel

theorem parity_sub (e f : Fin 8) : parity (e - f) = parity e - parity f := by
  revert e f
  decide +kernel

theorem double_injective : Function.Injective double := by
  intro e f
  revert e f
  decide +kernel

theorem parity_double (e : Fin 4) : parity (double e) = 0 := by
  revert e
  decide +kernel

theorem exists_double_iff (e : Fin 8) : (∃ a, double a = e) ↔ parity e = 0 := by
  revert e
  decide +kernel

/-- Total tick residue imposed by the sign of the site permutation. -/
def signTotal (p : Equiv.Perm Site) : Fin 8 := if Equiv.Perm.sign p = 1 then 0 else 4

/-- The two congruences for a tick vector over a site permutation. -/
def Compatible (p : Equiv.Perm Site) (t : Site → Fin 8) : Prop :=
  (∀ i, parity (t i) = color (p i) - color i) ∧ ∑ i, t i = signTotal p

/-- The permutations reached by signed words. -/
def positions : Set (Equiv.Perm Site) := Set.range perm

/-- The complete action of a word, with ticks indexed by input site. -/
def row (w : Word) : Equiv.Perm Site × (Site → Fin 8) := (perm w, ticks w)

/-- The tick vectors above a chosen site permutation. -/
def Fibre (p : Equiv.Perm Site) := {t : Site → Fin 8 // (p, t) ∈ Set.range row}

theorem perm_append (u v : Word) : perm (u ++ v) = (perm u).trans (perm v) :=
  Equiv.ext (dest_append u v)

private theorem perm_cons (l : Letter) (w : Word) : perm (l :: w) = perm w * perm [l] :=
  Equiv.ext fun _ ↦ rfl

private theorem tick_parity (l : Letter) (i : Site) :
    parity (tick l i) = color (move l i) - color i := by
  revert l i
  decide +kernel

private theorem tick_sum (l : Letter) : ∑ i, tick l i = 4 := by
  revert l
  decide +kernel

private theorem sign_letter (l : Letter) : Equiv.Perm.sign (perm [l]) = -1 := by
  have hA : perm [A] = Equiv.swap (0 : Site) 3 * Equiv.swap 0 2 * Equiv.swap 0 1 := by
    ext i
    revert i
    decide +kernel
  have hB : perm [B] = Equiv.swap (0 : Site) 1 * Equiv.swap 0 5 * Equiv.swap 0 4 := by
    ext i
    revert i
    decide +kernel
  have hback (x : Letter) : perm [back x] = (perm [x])⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply Equiv.ext
    intro i
    exact dest_undo [x] i
  have ha : Equiv.Perm.sign (perm [A]) = -1 := by rw [hA]; simp
  have hb : Equiv.Perm.sign (perm [B]) = -1 := by rw [hB]; simp
  rcases l with ⟨_ | _, _ | _⟩
  · change Equiv.Perm.sign (perm [back A]) = -1
    rw [hback, map_inv, ha]
    simp
  · exact ha
  · change Equiv.Perm.sign (perm [back B]) = -1
    rw [hback, map_inv, hb]
    simp
  · exact hb

private theorem sign_cons (l : Letter) (w : Word) :
    signTotal (perm (l :: w)) = 4 + signTotal (perm w) := by
  rw [perm_cons, signTotal, map_mul, sign_letter]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (perm w)) with h | h <;>
    simp [signTotal, h]

theorem ticks_parity (w : Word) (i : Site) :
    parity (ticks w i) = color (dest w i) - color i := by
  induction w generalizing i with
  | nil => simp [ticks, dest, parity]
  | cons l w ih =>
    rw [ticks, parity_add, tick_parity, ih, dest]
    abel

theorem ticks_sum (w : Word) : ∑ i, ticks w i = signTotal (perm w) := by
  induction w with
  | nil => simp [ticks, signTotal, show perm [] = 1 by rfl]
  | cons l w ih =>
    simp only [ticks, Finset.sum_add_distrib, tick_sum]
    have h : (∑ i, ticks w (move l i)) = ∑ i, ticks w i :=
      Equiv.sum_comp (perm [l]) (ticks w)
    rw [h, ih, sign_cons]

theorem ticks_compatible (w : Word) : Compatible (perm w) (ticks w) :=
  ⟨ticks_parity w, ticks_sum w⟩

/-- An identity word with the given tick vector. -/
private def Diagonal (t : Site → Fin 8) : Prop :=
  ∃ w, ∀ i, dest w i = i ∧ ticks w i = t i

private theorem diagonal_zero : Diagonal 0 := ⟨[], fun _ ↦ ⟨rfl, rfl⟩⟩

private theorem Diagonal.add {t s : Site → Fin 8} (ht : Diagonal t) (hs : Diagonal s) :
    Diagonal (t + s) := by
  obtain ⟨u, hu⟩ := ht
  obtain ⟨v, hv⟩ := hs
  refine ⟨u ++ v, fun i ↦ ?_⟩
  rw [dest_append, ticks_append, (hu i).1, (hu i).2, (hv i).1, (hv i).2]
  exact ⟨rfl, rfl⟩

private theorem Diagonal.nsmul {t : Site → Fin 8} (ht : Diagonal t) (n : ℕ) :
    Diagonal (n • t) := by
  induction n with
  | zero => simpa only [zero_nsmul] using diagonal_zero
  | succ n ih => simpa only [succ_nsmul] using ih.add ht

private theorem diagonal_sum {ι : Type*} (s : Finset ι) (t : ι → Site → Fin 8)
    (ht : ∀ j ∈ s, Diagonal (t j)) : Diagonal (∑ j ∈ s, t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using diagonal_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (ht a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))

private theorem eq_of_castSucc_eq_of_sum_eq {t s : Site → Fin 8}
    (h : ∀ i : Fin 5, t i.castSucc = s i.castSucc) (hs : ∑ i, t i = ∑ i, s i) : t = s := by
  simp only [Fin.sum_univ_castSucc, h] at hs
  funext i
  refine Fin.lastCases ?_ h i
  exact add_left_cancel hs

private theorem diagonal_of_even_sum {t : Site → Fin 8}
    (h : ∀ i, parity (t i) = 0) (hs : ∑ i, t i = 0) : Diagonal t := by
  classical
  choose a ha using fun j : Fin 5 ↦ (exists_double_iff (t j.castSucc)).mpr (h j.castSucc)
  let correction (j : Fin 5) : Site → Fin 8 :=
    (a j).val • fun i ↦ if i = j.castSucc then 2 else if i = Fin.last 5 then 6 else 0
  have hcor (j : Fin 5) : Diagonal (correction j) :=
    (show Diagonal (fun i ↦ if i = j.castSucc then 2 else if i = Fin.last 5 then 6 else 0)
      from pair_loop _ _ (Fin.castSucc_ne_last j)).nsmul _
  obtain ⟨w, hw⟩ := diagonal_sum Finset.univ correction (fun j _ ↦ hcor j)
  have hperm : perm w = 1 := Equiv.ext fun i ↦ (hw i).1
  have hcoeff (b : Fin 4) : b.val • (2 : Fin 8) = double b := by
    revert b
    decide +kernel
  have ht : ticks w = t := by
    apply eq_of_castSucc_eq_of_sum_eq
    · intro j
      simp only [(hw _).2, Finset.sum_apply, correction, Pi.smul_apply, Fin.castSucc_inj,
        Fin.castSucc_ne_last, ite_false, smul_ite, smul_zero, hcoeff, ha]
      simp
    · rw [ticks_sum, hperm, hs]
      simp [signTotal]
  exact ⟨w, fun i ↦ ⟨(hw i).1, congrFun ht i⟩⟩

/-- A tick vector occurs exactly when its positions occur and both congruences hold. -/
theorem mem_range_row_iff (p : Equiv.Perm Site) (t : Site → Fin 8) :
    (p, t) ∈ Set.range row ↔ p ∈ positions ∧ Compatible p t := by
  constructor
  · rintro ⟨w, hw⟩
    have hp : perm w = p := congrArg Prod.fst hw
    have ht : ticks w = t := congrArg Prod.snd hw
    rw [← hp, ← ht]
    exact ⟨⟨w, rfl⟩, ticks_compatible w⟩
  · rintro ⟨⟨w, rfl⟩, ht, hs⟩
    let d (i : Site) := t i - ticks w i
    have hd i : parity (d i) = 0 := by
      rw [show d i = t i - ticks w i from rfl, parity_sub, ht, (ticks_compatible w).1, sub_self]
    obtain ⟨v, hv⟩ := diagonal_of_even_sum hd (by
      simp only [d, Finset.sum_sub_distrib, hs, ticks_sum, sub_self])
    refine ⟨v ++ w, Prod.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_)⟩
    · change dest (v ++ w) i = dest w i
      rw [dest_append, (hv i).1]
    · change ticks (v ++ w) i = t i
      rw [ticks_append, (hv i).1, (hv i).2]
      exact sub_add_cancel _ _

/-- The kernel consists of the even vectors whose total is zero modulo eight. -/
theorem mem_kernel_iff (t : Site → Fin 8) :
    (1, t) ∈ Set.range row ↔ (∀ i, parity (t i) = 0) ∧ ∑ i, t i = 0 := by
  have h : (1 : Equiv.Perm Site) ∈ positions := ⟨[], rfl⟩
  rw [mem_range_row_iff, and_iff_right h]
  simp [Compatible, signTotal]

end TDCSG.Smoothing.SquareExtension
