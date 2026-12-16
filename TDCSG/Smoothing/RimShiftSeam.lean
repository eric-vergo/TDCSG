/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimShiftBasic

/-!
# Two candidate cuts of a damaged chain
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift

open Deletion

variable {α : Type} {a b z : α} {R : α → α → Prop} {x y u v : List α} {i j : ℕ}

/-- A double guard preserves fixed endpoints even after an edge loss. -/
def Guard (a b : α) (x : List α) : Prop := ∃ u, x = a :: a :: (u ++ [b, b])

theorem Guard.survives (hg : Guard a b x) (i : ℕ) :
    (x.eraseIdx i).head? = some a ∧ (x.eraseIdx i).getLast? = some b := by
  obtain ⟨l, rfl⟩ := hg
  have h₁ (p : List α) : (a :: (p ++ [b])).getLast? = some b := by
    rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have h₂ (p : List α) : (a :: (p ++ [b, b])).getLast? = some b := by
    rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  rcases i with _ | _ | i
  · simp [h₂]
  · simp [h₂]
  · rw [List.eraseIdx_cons_succ, List.eraseIdx_cons_succ, List.eraseIdx_append]
    split
    · simp [h₂]
    · rcases i - l.length with _ | _ | i <;> simp [h₁, h₂]

private theorem seam (hr : x.IsChain R) (hab : ¬R b a)
    (hu : u.getLast? = some b) (hv : v.head? = some a)
    (hi : i < x.length) (he : x.eraseIdx i = u ++ v) :
    i = u.length ∧ x = u ++ x[i] :: v := by
  obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.mp hu
  obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.mp hv
  have h₀ : (x.eraseIdx i)[p.length]? = some b := by rw [he]; simp
  have h₁ : (x.eraseIdx i)[p.length + 1]? = some a := by rw [he]; simp
  rw [List.getElem?_eraseIdx] at h₀ h₁
  have hlen := congrArg List.length he
  rw [List.length_eraseIdx_of_lt hi] at hlen
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hno (j : ℕ) (hj : j + 1 < x.length)
      (hb : x[j]? = some b) (ha : x[j+1]? = some a) : False := by
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb ha
    exact hab (hb ▸ ha ▸ List.isChain_iff_getElem.mp hr j hj)
  have heq : i = (p ++ [b]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add]
    by_contra h
    split at h₀ <;> split at h₁
    · exact hno _ (by omega) h₀ h₁
    · omega
    · omega
    · exact hno _ (by omega) h₀ h₁
  refine ⟨heq, ?_⟩
  have hh : ∀ (z : α) (l t : List α), (l ++ t).insertIdx l.length z = l ++ z :: t := by
    intro z l t
    induction l <;> simp only [List.nil_append, List.length_nil, List.insertIdx_zero,
      List.cons_append, List.length_cons, List.insertIdx_succ_cons, *]
  conv => lhs; rw [← List.insertIdx_eraseIdx_getElem hi, he]
  generalize x[i] = c
  rw [heq]
  exact hh _ _ _

/-- A rival cut of the survivors forces the lost letters to sit at opposite cuts. -/
theorem cuts (hx : Guard a b x) (hy : Guard a b y) (hr : x.IsChain R)
    (hs : y.IsChain R) (hab : ¬R b a)
    (hi : i < x.length) (hj : j < y.length)
    (he : List.IsRotated (x.eraseIdx i) (y.eraseIdx j)) :
    x.eraseIdx i = y.eraseIdx j ∨
      ∃ u v, u.head? = some a ∧ v.head? = some a ∧ u.getLast? = some b ∧
        v.getLast? = some b ∧ x = u ++ x[i] :: v ∧ y = v ++ y[j] :: u ∧ i = u.length := by
  obtain ⟨k, hk, h⟩ := List.isRotated_iff_mod.mp he
  rw [List.rotate_eq_drop_append_take hk] at h
  set u := (x.eraseIdx i).take k
  set v := (x.eraseIdx i).drop k
  have h' : x.eraseIdx i = u ++ v := (List.take_append_drop _ _).symm
  by_cases hu : u = []
  · left
    exact h'.trans (by simpa [hu] using h)
  by_cases hv : v = []
  · left
    exact h'.trans (by simpa [hv] using h)
  have hx' := hx.survives i
  have hy' := hy.survives j
  rw [h', List.head?_append_of_ne_nil _ hu, List.getLast?_append_of_ne_nil _ hv] at hx'
  rw [← h, List.head?_append_of_ne_nil _ hv, List.getLast?_append_of_ne_nil _ hu] at hy'
  obtain ⟨h₀, h₁⟩ := seam hr hab hy'.2 hy'.1 hi h'
  exact .inr ⟨u, v, hx'.1, hy'.1, hy'.2, hx'.2, h₁, (seam hs hab hx'.2 hx'.1 hj h.symm).2, h₀⟩

end TDCSG.Smoothing.Horseshoe.Rim.RimShift
