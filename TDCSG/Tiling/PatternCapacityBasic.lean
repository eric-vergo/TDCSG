/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PatternSynthesisBasic

/-! # Singleton compressions on the interval table -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tiling.PatternSynthesis

namespace TDCSG.Tiling.PatternCapacity

variable {m : ℕ} {L : Type} {V : L → (Fin m → Bool) → ℂ}

/-- The computational support is contained in the given table.
There is no auxiliary register for the row index. -/
def Supported (V : L → (Fin m → Bool) → ℂ) : Prop :=
  ∀ i w, V i w ≠ 0 → ∃ t, row t = w

/-- Prefix of ones for the false mask, its complement for the true mask.
The endpoint `n = m` repeats the opposite row at zero. -/
def cut (m n : ℕ) (b : Bool) (j : Fin m) : Bool := if j.val < n then !b else b

theorem cut_row (t : Fin m) (b : Bool) :
    cut m t.val b = row (m := m) ⟨t.val + (if b then m else 0), by split <;> omega⟩ := by
  funext j
  rw [Bool.eq_iff_iff, row_true]
  cases b <;> simp [cut] <;> omega

theorem row_cut (i : Fin (2 * m)) :
    ∃ (t : Fin m) (b : Bool), row i = cut m t.val b := by
  by_cases hi : i.val < m
  · exact ⟨⟨i, hi⟩, false, by rw [cut_row]; rfl⟩
  · refine ⟨⟨i.val - m, by omega⟩, true, ?_⟩
    rw [cut_row]
    exact congrArg row (Fin.ext (by simp; omega))

theorem cut_end (m : ℕ) (b : Bool) : cut m m b = cut m 0 (!b) := by
  funext j
  simp [cut, j.isLt]

/-- Adjacent diagonal tests, complemented across the seam. -/
private def prev (t : Fin m) : Fin m := ⟨if t.val = 0 then m - 1 else t.val - 1, by
  split <;> omega⟩

private def prevBit (t : Fin m) : Bool := decide (t.val ≠ 0)

private theorem jump (t : Fin m) (i : Fin (2 * m)) (a : ℂ) :
    (if row i (prev t) = prevBit t then a else 0) - (if row i t then a else 0) =
      (if row i = cut m t.val false then a else 0) -
      (if row i = cut m t.val true then a else 0) := by
  simp only [cut_row, (row_injective m).eq_iff]
  by_cases ht : t.val = 0
  · simp only [prevBit, prev, ht, ne_eq, not_true_eq_false, decide_false, ite_true,
      Bool.false_eq_true, ite_false,
      Nat.zero_add, ← Bool.not_eq_true, row_true, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  · simp only [prevBit, prev, ht, ne_eq, not_false_eq_true, decide_true, ite_false,
      Bool.false_eq_true, ite_true,
      Nat.add_zero, row_true, Fin.ext_iff]
    split_ifs <;> first | omega | ring

/-- Consecutive scalar diagonal compressions isolate a difference of two rank-one forms. -/
theorem Supported.difference [DecidableEq L] (h : Supported V)
    (hd : ∀ t, Detects V {t}) (t : Fin m) :
    Scalar fun i j ↦
      conj (V i (cut m t.val false)) * V j (cut m t.val false) -
      conj (V i (cut m t.val true)) * V j (cut m t.val true) := by
  obtain ⟨a, ha⟩ := (hd (prev t)).cylinder (fun _ ↦ prevBit t)
  obtain ⟨b, hb⟩ := (hd t).cylinder (fun _ ↦ true)
  refine ⟨a - b, fun i j ↦ ?_⟩
  rw [show (if i = j then a - b else 0) =
    (if i = j then a else 0) - (if i = j then b else 0) by split <;> simp, ← ha i j, ← hb i j]
  unfold cylinder
  simp only [Finset.mem_singleton, forall_eq]
  rw [← Finset.sum_sub_distrib]
  let f (w : Fin m → Bool) := conj (V i w) * V j w
  have he (w : Fin m → Bool) :
      (if w (prev t) = prevBit t then f w else 0) - (if w t then f w else 0) =
        (if w = cut m t.val false then f w else 0) -
        (if w = cut m t.val true then f w else 0) := by
    by_cases hw : V j w = 0
    · simp [f, hw]
    obtain ⟨k, rfl⟩ := h j w hw
    exact jump t k _
  simp_rw [← show ∀ w, f w = conj (V i w) * V j w from fun _ ↦ rfl, he]
  rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq']

/-- The only transitions that raise bit `t` without changing another site. -/
theorem raising_pairs (t : Fin m) (i j : Fin (2 * m)) (hi : row i t = false)
    (hj : row j t = true) (he : ∀ k, k ≠ t → row i k = row j k) :
    (row i = cut m t.val false ∧ row j = cut m (t.val + 1) false) ∨
      (row i = cut m (t.val + 1) true ∧ row j = cut m t.val true) := by
  rw [← Bool.not_eq_true, row_true] at hi
  rw [row_true] at hj
  have eq (k : Fin m) : k.val = t.val ∨
      (k.val < i.val ∧ i.val ≤ k.val + m ↔ k.val < j.val ∧ j.val ≤ k.val + m) := by
    by_cases hkt : k = t
    · exact .inl (congrArg Fin.val hkt)
    exact .inr (by rw [← row_true, ← row_true, he k hkt])
  by_cases hp : ∀ k : Fin m, row i k = cut m t.val false k
  · left
    refine ⟨funext hp, ?_⟩
    funext k
    have hk := hp k
    rw [Bool.eq_iff_iff, row_true] at hk ⊢
    simp [cut] at hk ⊢
    specialize eq k
    omega
  push Not at hp
  obtain ⟨a, ha⟩ := hp
  rw [ne_eq, Bool.eq_iff_iff, row_true] at ha
  have hea := eq a
  right
  constructor <;> funext k <;> rw [Bool.eq_iff_iff, row_true] <;>
    simp [cut] at ha ⊢ <;> specialize eq k <;> omega

private abbrev Rest (t : Fin m) := {k : Fin m // k ∉ ({t} : Finset (Fin m))} → Bool

private def keep (t : Fin m) (b : Bool) : Rest t := fun k ↦ cut m t.val b k

private theorem join (t : Fin m) (a b : Bool) :
    (Distance.split {t}).symm (fun _ ↦ a, keep t b) =
      cut m (if b = a then t.val else t.val + 1) b := by
  apply (Distance.split {t}).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext k
    change a = cut m _ _ k.val
    rw [Finset.mem_singleton.mp k.property]
    cases a <;> cases b <;> simp [cut]
  · funext k
    change cut m t.val b k.val = cut m _ _ k.val
    have hkt : k.val ≠ t := by simpa using k.property
    unfold cut
    split_ifs <;> first | rfl | omega

/-- Compression of the off-diagonal matrix unit. The two transitions have opposite
orientations on the two halves of the table. -/
theorem Supported.raising (h : Supported V) (hm : 2 ≤ m) (t : Fin m) (i j : L) :
    unitGram V {t} (fun _ ↦ false) (fun _ ↦ true) i j =
      conj (V i (cut m t.val false)) * V j (cut m (t.val + 1) false) +
      conj (V i (cut m (t.val + 1) true)) * V j (cut m t.val true) := by
  have hne : keep t false ≠ keep t true := by
    obtain ⟨k, hk⟩ := (show ∃ k : Fin m, k ≠ t from
      ⟨⟨if t.val = 0 then 1 else 0, by split <;> omega⟩,
        by rw [ne_eq, Fin.ext_iff]; dsimp; split <;> omega⟩)
    intro he
    have hk' := congrFun he ⟨k, by simpa using hk⟩
    simp [keep, cut] at hk'
  rw [unitGram, overlap, ← Finset.sum_subset
    (Finset.subset_univ {keep t false, keep t true}), Finset.sum_pair hne]
  · simp [branch, join]
  · intro r _ hr
    by_cases hi : branch V {t} i (fun _ ↦ false) r = 0
    · simp [hi]
    by_cases hj : branch V {t} j (fun _ ↦ true) r = 0
    · simp [hj]
    obtain ⟨a, ha⟩ := h i _ hi
    obtain ⟨b, hb⟩ := h j _ hj
    have hs := (Distance.split {t}).eq_symm_apply.mp ha
    have ht := (Distance.split {t}).eq_symm_apply.mp hb
    have hk (k : Fin m) (hne : k ≠ t) : row a k = row b k := by
      let l : {k : Fin m // k ∉ ({t} : Finset (Fin m))} := ⟨k, by simpa using hne⟩
      exact (congrFun (congrArg Prod.snd hs) l).trans (congrFun (congrArg Prod.snd ht) l).symm
    exfalso
    apply hr
    rcases raising_pairs t a b (congrFun (congrArg Prod.fst hs) ⟨t, by simp⟩)
      (congrFun (congrArg Prod.fst ht) ⟨t, by simp⟩) hk with ⟨hp, -⟩ | ⟨-, hp⟩
    · rw [hp] at hs
      exact Finset.mem_insert.mpr (.inl (congrArg Prod.snd hs).symm)
    · rw [hp] at ht
      exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (congrArg Prod.snd ht).symm))

end TDCSG.Tiling.PatternCapacity
