/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimDeletion
public import Mathlib.Data.List.Rotate

/-!
# A hidden start among the surviving word times
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift

open Deletion

/-- The two surviving lists agree around a circle, without reflection. -/
def Clash {α : Type} (x y : List α) : Prop :=
  ∃ i < x.length, ∃ j < y.length, List.IsRotated (x.eraseIdx i) (y.eraseIdx j)

/-- Against every pair of losses and every relative cyclic offset, separate somewhere. -/
def Separated (h ε : ℝ) (n m : ℕ) (A : Finset ℂ) : Prop :=
  ↑A ⊆ layer h ∧ (A : Set ℂ).Pairwise fun x y ↦
    ∀ (i j : Fin (m + 1)) (t : ℕ), ∃ k : Fin m, ε <
      dist ((word 1 n h)^[(i.succAbove ⟨(k.val + t) % m, Nat.mod_lt _ k.pos⟩).val] x)
        ((word 1 n h)^[(j.succAbove k).val] y)

/-- The intact record also respects the transition rule across its boundary. -/
def Closed {α : Type} [DecidableEq α] (f : Option Bool → α) (h ε : ℝ)
    (n m : ℕ) (A : Finset ℂ) : Prop :=
  ∃ e : Itinerary ≃ₜ layer h, Calibrated f ε n e ∧
    ∀ x ∈ A, ∃ p, (e p).val = x ∧
      ∀ t, ((record f p (m + 1)).rotate t).IsChain (Next f)

variable {α : Type} {h ε : ℝ} {n m : ℕ} {A : Finset ℂ}
  {f : Option Bool → α} {e : Itinerary ≃ₜ layer h}

theorem ordered (ha : Separated h ε n m A) : Deletion.Separated h ε n m A := by
  refine ⟨ha.1, ?_⟩
  intro x hx y hy hne i j
  obtain ⟨k, hk⟩ := ha.2 hx hy hne i j 0
  exact ⟨k, by simpa [Nat.mod_eq_of_lt k.isLt] using hk⟩

private theorem erase_record (f : Option Bool → α) (p : Itinerary) (i : Fin (m + 1)) :
    (record f p (m + 1)).eraseIdx i.val =
      List.ofFn (fun k : Fin m ↦ letter f p (i.succAbove k).val) := by
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt (by rw [length_record]; exact i.isLt), length_record,
      List.length_ofFn, Nat.succ_sub_one]
  intro k _ hk
  have h : k < m := by simpa using hk
  rw [List.getElem_eraseIdx, List.getElem_ofFn]
  split
  · rename_i hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ (show (⟨k, h⟩ : Fin m).castSucc < i from hlt)]
    simp only [record, List.getElem_ofFn, Fin.val_castSucc]
  · rename_i hge
    rw [Fin.succAbove_of_le_castSucc _ _ (show i ≤ (⟨k, h⟩ : Fin m).castSucc from
      Nat.le_of_not_lt hge)]
    simp only [record, List.getElem_ofFn, Fin.val_succ]

theorem clash_iff (hc : Calibrated f ε n e) (p q : Itinerary) (m : ℕ) :
    Clash (record f p (m + 1)) (record f q (m + 1)) ↔
      ∃ (i j : Fin (m + 1)) (t : ℕ), ∀ k : Fin m,
        dist ((word 1 n h)^[(i.succAbove ⟨(k.val + t) % m, Nat.mod_lt _ k.pos⟩).val] (e p))
          ((word 1 n h)^[(j.succAbove k).val] (e q)) ≤ ε := by
  simp only [Clash, length_record, hc _ _ _ _]
  constructor
  · rintro ⟨i, hi, j, hj, t, ht⟩
    rw [erase_record f p ⟨i, hi⟩, erase_record f q ⟨j, hj⟩] at ht
    refine ⟨⟨i, hi⟩, ⟨j, hj⟩, t, ?_⟩
    intro k
    have he := congrArg (fun l ↦ l[k.val]?) ht
    rw [List.getElem?_eq_getElem (by simp),
      List.getElem?_eq_getElem (by simp), Option.some.injEq] at he
    simpa only [List.getElem_rotate, List.length_ofFn, List.getElem_ofFn] using he
  · rintro ⟨i, j, t, he⟩
    refine ⟨i, i.isLt, j, j.isLt, t, ?_⟩
    rw [erase_record, erase_record]
    apply List.ext_getElem (by simp)
    intro k _ hk
    simpa only [List.getElem_rotate, List.length_ofFn, List.getElem_ofFn] using
      he ⟨k, by simpa using hk⟩

theorem corrects_iff (hc : Calibrated f ε n e) (ha : ↑A ⊆ layer h) (m : ℕ) :
    Separated h ε n m A ↔ ∀ x y : A,
      Clash (record f (e.symm ⟨x.val, ha x.property⟩) (m + 1))
        (record f (e.symm ⟨y.val, ha y.property⟩) (m + 1)) → x = y := by
  constructor
  · rintro ⟨_, hsep⟩ x y hcol
    by_contra hne
    obtain ⟨i, j, t, hk⟩ := (clash_iff hc _ _ m).mp hcol
    obtain ⟨k, hlt⟩ := hsep x.property y.property (fun he ↦ hne (Subtype.ext he)) i j t
    exact hlt.not_ge (by simpa using hk k)
  · intro hcor
    refine ⟨ha, ?_⟩
    intro x hx y hy hne i j t
    by_contra! hno
    exact hne (congrArg Subtype.val (hcor ⟨x, hx⟩ ⟨y, hy⟩
      ((clash_iff hc _ _ m).mpr ⟨i, j, t, fun k ↦ by simpa using hno k⟩)))

end TDCSG.Smoothing.Horseshoe.Rim.RimShift
