/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Int.Interval

/-!
# Bounded fibers of iterated difference sets

A bound on the size of a difference set in terms of its number of heights gives a uniform
bound on the fibers of the iterated difference set. A finite approximation hypothesis then
gives finiteness of every bounded-height part of the iterated difference set of an arbitrary set.
-/

@[expose] public section

open scoped Finset Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A bound on `A - A` in terms of the number of heights in `A` bounds every height fiber of
`2 • A - 2 • A`. -/
theorem Finset.card_filter_two_nsmul_sub_two_nsmul_eq_le (h : G →+ ℤ)
    {A : Finset G} {C : ℕ} (hA : #(A - A) ≤ C * #(A.image h)) (k : ℤ) :
    #((2 • A - 2 • A).filter fun x ↦ h x = k) ≤ C ^ 5 := by
  by_cases hne : A.Nonempty
  · let F := (2 • A - 2 • A).filter fun x ↦ h x = k
    have hexists (j : ℤ) : ∃ a, j ∈ A.image h → a ∈ A ∧ h a = j := by
      by_cases hj : j ∈ A.image h
      · obtain ⟨a, ha, haj⟩ := Finset.mem_image.mp hj
        exact ⟨a, fun _ ↦ ⟨ha, haj⟩⟩
      · exact ⟨0, fun hj' ↦ (hj hj').elim⟩
    choose a ha using hexists
    -- Translating by the representative at height `j` sends the fiber to height `k + j`.
    have hprod : #F * #(A.image h) ≤ #(3 • A - 2 • A) := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun p : G × ℤ ↦ p.1 + a p.2) ?_ ?_
      · intro p hp
        obtain ⟨hx, hj⟩ := Finset.mem_product.mp hp
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_sub.mp (Finset.mem_filter.mp hx).1
        refine Finset.mem_sub.mpr ⟨u + a p.2, ?_, v, hv, ?_⟩
        · change _ ∈ (2 + 1 : ℕ) • A
          rw [add_nsmul, one_nsmul]
          exact Finset.add_mem_add hu (ha _ hj).1
        · change u + a p.2 - v = p.1 + a p.2
          rw [← huv, sub_add_eq_add_sub]
      · intro p hp q hq hpq
        obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
        obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
        have hj : p.2 = q.2 := by
          have he := congrArg h hpq
          simp only [map_add, (Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hq₁).2,
            (ha _ hp₂).2, (ha _ hq₂).2] at he
          exact add_left_cancel he
        exact Prod.ext (add_right_cancel (by simpa only [hj] using hpq)) hj
    have hcard_pos : (0 : ℚ≥0) < #A := by exact_mod_cast hne.card_pos
    have hcard_image_le : (#(A.image h) : ℚ≥0) ≤ #A := by
      exact_mod_cast Finset.card_image_le (s := A) (f := h)
    have hcard_sub_le : (#(A - A) : ℚ≥0) ≤ C * #(A.image h) := by exact_mod_cast hA
    have hratio : (#(A - A) / #A : ℚ≥0) ≤ C :=
      (div_le_iff₀ hcard_pos).2 (hcard_sub_le.trans (by gcongr))
    have hbound : (#F * #(A.image h) : ℚ≥0) ≤ (C : ℚ≥0) ^ 5 * #(A.image h) := calc
      (#F * #(A.image h) : ℚ≥0) ≤ #(3 • A - 2 • A) := by exact_mod_cast hprod
      _ ≤ (#(A - A) / #A : ℚ≥0) ^ 5 * #A :=
        Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hne A 3 2
      _ = (#(A - A) / #A : ℚ≥0) ^ 4 * #(A - A) := by
        rw [pow_succ, mul_assoc, div_mul_cancel₀ _ hcard_pos.ne']
      _ ≤ (C : ℚ≥0) ^ 4 * (C * #(A.image h)) := by gcongr
      _ = (C : ℚ≥0) ^ 5 * #(A.image h) := by rw [← mul_assoc, ← pow_succ]
    have himage_pos : 0 < #(A.image h) := (hne.image h).card_pos
    exact Nat.le_of_mul_le_mul_right (by exact_mod_cast hbound) himage_pos
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- The part of `2 • A - 2 • A` at heights between `-L` and `L` has at most
`(2 * L + 1) * C ^ 5` elements. -/
theorem Finset.card_filter_two_nsmul_sub_two_nsmul_abs_le (h : G →+ ℤ)
    {A : Finset G} {C : ℕ} (hA : #(A - A) ≤ C * #(A.image h)) (L : ℕ) :
    #((2 • A - 2 • A).filter fun x ↦ |h x| ≤ (L : ℤ)) ≤ (2 * L + 1) * C ^ 5 := by
  let I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let F (k : ℤ) := (2 • A - 2 • A).filter fun x ↦ h x = k
  have hsub : ((2 • A - 2 • A).filter fun x ↦ |h x| ≤ (L : ℤ)) ⊆ I.biUnion F := by
    intro x hx
    obtain ⟨hx, hL⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨h x, Finset.mem_Icc.mpr (abs_le.mp hL),
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hI : #I = 2 * L + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ #(I.biUnion F) := Finset.card_le_card hsub
    _ ≤ #I * C ^ 5 := Finset.card_biUnion_le_card_mul I F _ fun k _ ↦
      Finset.card_filter_two_nsmul_sub_two_nsmul_eq_le h hA k
    _ = _ := by rw [hI]

/-- If every finite subset of `S` extends to a finset whose difference set is bounded by `C`
times the number of its heights, then `(S + S) - (S + S)` is finite at bounded height. -/
theorem Set.finite_add_add_sub_add_add_of_card_sub_le (h : G →+ ℤ) {S : Set G} {C : ℕ}
    (hS : ∀ T : Finset G, (↑T : Set G) ⊆ S →
      ∃ A : Finset G, T ⊆ A ∧ #(A - A) ≤ C * #(A.image h)) (L : ℕ) :
    {x | x ∈ (S + S) - (S + S) ∧ |h x| ≤ (L : ℤ)}.Finite := by
  by_contra! hinfinite
  obtain ⟨U, hU, hcard⟩ := hinfinite.exists_subset_card_eq ((2 * L + 1) * C ^ 5 + 1)
  have hwitness (u : U) : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      (a + b) - (c + d) = (u : G) := by
    obtain ⟨y, hy, z, hz, heq⟩ := Set.mem_sub.mp (hU u.property).1
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hy
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_add.mp hz
    exact ⟨a, ha, b, hb, c, hc, d, hd, heq⟩
  choose a ha b hb c hc d hd heq using hwitness
  let T := U.attach.biUnion fun u ↦ {a u, b u, c u, d u}
  have hT : (↑T : Set G) ⊆ S := by
    intro t ht
    obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.mp ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ha u
    · exact hb u
    · exact hc u
    · exact hd u
  obtain ⟨A, hTA, hA⟩ := hS T hT
  have hsub : U ⊆ (2 • A - 2 • A).filter fun x ↦ |h x| ≤ (L : ℤ) := by
    intro u hu
    let x : U := ⟨u, hu⟩
    have hmem {t : G} (ht : t ∈ ({a x, b x, c x, d x} : Finset G)) : t ∈ A :=
      hTA (Finset.mem_biUnion.mpr ⟨x, Finset.mem_attach _ _, ht⟩)
    refine Finset.mem_filter.mpr ⟨?_, (hU hu).2⟩
    change (x : G) ∈ 2 • A - 2 • A
    rw [← heq x, two_nsmul]
    exact Finset.sub_mem_sub (Finset.add_mem_add (hmem (by simp)) (hmem (by simp)))
      (Finset.add_mem_add (hmem (by simp)) (hmem (by simp)))
  have hbound := (Finset.card_le_card hsub).trans
    (Finset.card_filter_two_nsmul_sub_two_nsmul_abs_le h hA L)
  omega
