/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RimShiftChecksum
public import Mathlib.Data.Nat.Totient

/-!
# Packing open and closed records
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift

open Deletion

variable {α : Type} {a b : α} {m : ℕ} {x y : List α}

/-- Distinct messages have no common rotated output. -/
def Code (A : Finset (List α)) : Prop :=
  (A : Set (List α)).Pairwise fun x y ↦ ¬Clash x y

theorem Clash.symm (h : Clash x y) : Clash y x := by
  obtain ⟨i, hi, j, hj, he⟩ := h
  exact ⟨j, hj, i, hi, he.symm⟩

private theorem thin (A : Finset (List α)) (N : ℕ)
    (B : List α → Finset (List α))
    (hb : ∀ x ∈ A, (B x).card ≤ N)
    (hc : ∀ x ∈ A, ∀ y ∈ A, Clash x y → y ∈ B x)
    (hr : ∀ x ∈ A, Clash x x) :
    ∃ C ⊆ A, Code C ∧ A.card ≤ C.card * N := by
  classical
  let D := A.powerset.filter Code
  have hd : D.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.empty_subset _), by simp [Code]⟩⟩
  obtain ⟨C, hC, hmax⟩ := D.exists_max_image Finset.card hd
  obtain ⟨hs, hcode⟩ := Finset.mem_filter.mp hC
  replace hs := Finset.mem_powerset.mp hs
  refine ⟨C, hs, hcode, ?_⟩
  have hu : A ⊆ C.biUnion B := by
    intro y hy
    by_contra hno
    have he (x : List α) (hx : x ∈ C) : ¬Clash x y :=
      fun h ↦ hno (Finset.mem_biUnion.mpr ⟨x, hx, hc x (hs hx) y hy h⟩)
    have hn : y ∉ C := fun h ↦ he y h (hr y hy)
    have ht := hmax (insert y C) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset hy hs), by
        intro p hp q hq hpq h
        rcases Finset.mem_insert.mp hp with rfl | hp' <;>
          rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hpq rfl
        · exact he _ hq' h.symm
        · exact he _ hp' h
        · exact hcode hp' hq' hpq h⟩)
    rw [Finset.card_insert_of_notMem hn] at ht
    omega
  exact (Finset.card_le_card hu).trans (Finset.card_biUnion_le.trans
    (by simpa using Finset.sum_le_sum (s := C) (fun x hx ↦ hb x (hs hx))))

private theorem self (hn : x.length = m + 1) : Clash x x :=
  ⟨0, by omega, 0, by omega, .refl _⟩

variable [Fintype α] [Nonempty α]

omit [Nonempty α] in
/-- General rotation and deletion bound. List the lost position, relative offset,
insertion site and lost symbol. -/
theorem greedy (A : Finset (List α)) (hn : ∀ x ∈ A, x.length = m + 1) :
    ∃ C ⊆ A, Code C ∧ A.card ≤ C.card * (Fintype.card α * (m + 1) ^ 3) := by
  classical
  let I := Finset.range (m + 1)
  let S := (Finset.univ : Finset α) ×ˢ I ×ˢ I ×ˢ I
  let B (x : List α) := S.image fun ⟨z, i, t, j⟩ ↦ ((x.eraseIdx i).rotate t).insertIdx j z
  refine thin A _ B (fun x _ ↦ Finset.card_image_le.trans ?_) ?_ (fun x hx ↦ self (hn x hx))
  · simp only [S, I, Finset.card_product, Finset.card_range, Finset.card_univ]
    exact le_of_eq (by ring)
  rintro x hx y hy ⟨i, hi, j, hj, he⟩
  obtain ⟨t, ht, ht'⟩ := List.isRotated_iff_mod.mp he
  rw [List.length_eraseIdx_of_lt hi, hn x hx] at ht
  exact Finset.mem_image.mpr ⟨(y[j], i, t, j), by
    simp [I, S]
    rw [hn x hx] at hi
    rw [hn y hy] at hj
    omega, by simp only [ht', List.insertIdx_eraseIdx_getElem hj]⟩

private def swap (x : List α) (k : ℕ) : List α :=
  x.drop k ++ (x.take k).reverse.take 1 ++ x.take (k - 1)

omit [Fintype α] [Nonempty α] in
private theorem swap_cut (x : List α) (i : ℕ) (hi : i < x.length)
    (u v : List α) (hx : x = u ++ x[i] :: v) (hu : i = u.length) :
    swap x (i+1) = v ++ x[i] :: u := by
  generalize x[i] = z at *
  rw [hx, hu, swap, Nat.add_sub_cancel, List.take_left]
  have hd : u ++ z :: v = (u ++ [z]) ++ v := by simp
  have hl : u.length + 1 = (u ++ [z]).length := by simp
  rw [hd, hl, List.drop_left, List.take_left]
  simp

private theorem one_class (A : Finset (List α)) {R : α → α → Prop}
    (e : α ≃ Fin (Fintype.card α)) (hab : ¬R b a)
    (ha : ∀ x ∈ A, Guard a b x ∧ x.IsChain R ∧ x.length = m + 1)
    (ht : ∀ x ∈ A, ∀ y ∈ A, tag e b m x = tag e b m y) :
    ∃ C ⊆ A, Code C ∧ A.card ≤ C.card * (m + 2 - (m + 2).totient) := by
  classical
  let I := (Finset.range (m + 2)).filter fun i ↦ ¬(m+2).Coprime i
  let B (x : List α) := I.image (swap x)
  refine thin A _ B (fun x _ ↦ Finset.card_image_le.trans ?_) ?_
    (fun x hx ↦ self (ha x hx).2.2)
  · have h := Finset.card_filter_add_card_filter_not (s := Finset.range (m+2))
      (Nat.Coprime (m+2))
    rw [← Nat.totient_eq_card_coprime, Finset.card_range] at h
    unfold I
    omega
  intro x hx y hy h
  by_cases he : x = y
  · subst y
    exact Finset.mem_image.mpr ⟨0, by simp [I], by simp [swap]⟩
  obtain ⟨hg, hr, hn⟩ := ha x hx
  obtain ⟨hg', hr', hn'⟩ := ha y hy
  obtain ⟨i, hi, u, v, h₁, h₂, hi', t, ht₁, ht₂, hd⟩ :=
    exchange e hg hg' hr hr' hab hn hn' (ht x hx y hy) h he
  refine Finset.mem_image.mpr ⟨i+1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ?_⟩, (swap_cut x i hi u v h₁ hi').trans h₂.symm⟩
  exact fun hc ↦ ht₂.not_ge (Nat.le_of_dvd ht₁ (hc.dvd_of_dvd_mul_left hd))

/-- Extra cost bounded by the number of nonunits, including zero for the word itself. -/
theorem guarded (A : Finset (List α)) {R : α → α → Prop} (hab : ¬R b a)
    (ha : ∀ x ∈ A, Guard a b x ∧ x.IsChain R ∧ x.length = m + 1) :
    ∃ C ⊆ A, Code C ∧ A.card ≤ C.card * (Fintype.card α * (m + 2) *
      (m + 2 - (m + 2).totient)) := by
  classical
  let e := Fintype.equivFin α
  let g := tag e b m
  let F := fun c ↦ A.filter fun x ↦ g x = c
  obtain ⟨c, _, hc⟩ := Finset.univ.exists_max_image (fun c ↦ (F c).card) Finset.univ_nonempty
  have hs : F c ⊆ A := Finset.filter_subset _ _
  obtain ⟨C, hC, hcode, hb⟩ := one_class (F c) e hab (fun x hx ↦ ha x (hs hx))
    (fun _ hx _ hy ↦ (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  refine ⟨C, hC.trans hs, hcode, ?_⟩
  calc
    A.card = ∑ t, (F t).card := by
      simpa using (A.sum_fiberwise g (fun _ ↦ (1 : ℕ))).symm
    _ ≤ ∑ _ : Fin (Fintype.card α) × Fin (m+2), (F c).card := Finset.sum_le_sum hc
    _ = (F c).card * (Fintype.card α * (m+2)) := by simp [mul_comm]
    _ ≤ _ := by convert Nat.mul_le_mul_right (Fintype.card α * (m+2)) hb using 1; ring

end TDCSG.Smoothing.Horseshoe.Rim.RimShift
