/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenDirections
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis

/-!
# Direction progressions in a proper-height coset cover

A finite coset cover supplies at most one fewer independent representative differences than
its cardinality. Together with the rank bound from the proper integer height, this bounds
the length of a cyclotomic progression of observed directions.
-/

@[expose] public section

open Polynomial Set
open scoped BigOperators

namespace TDCSG.CriticalRadius

/-- In a cover by cosets of a subgroup with a proper integer height, a family of independent
differences of covered points has size at most two more than the number of representatives. -/
theorem card_le_card_add_two_of_independent_differences {α ι : Type*} [Nonempty α] [Fintype ι]
    {a : α → ℂ} {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hcover : ∀ x, ∃ b ∈ A, a x - b ∈ H) {v : ι → ℂ} (hind : LinearIndependent ℤ v)
    (hdiff : ∀ i, ∃ x y : α, a x - a y = v i) :
    Fintype.card ι ≤ A.card + 2 := by
  classical
  choose b hb hsub using hcover
  choose x y hxy using hdiff
  let x₀ : α := Classical.choice ‹Nonempty α›
  let b₀ := b x₀
  let J := ↥(A.erase b₀)
  let u (j : J) := (j : ℂ) - b₀
  let e (x : α) (j : J) : ℤ := if (j : ℂ) = b x then 1 else 0
  have he (x : α) : ∑ j : J, e x j • u j = b x - b₀ := by
    by_cases hx : b x = b₀
    · simp [e, hx, fun j : J ↦ (Finset.mem_erase.1 j.2).1]
    · let j₀ : J := ⟨b x, Finset.mem_erase.2 ⟨hx, hb x⟩⟩
      rw [Fintype.sum_eq_single j₀]
      · simp [e, u, j₀]
      · intro j hj
        have hne : (j : ℂ) ≠ b x := fun h ↦ hj (Subtype.ext h)
        simp [e, hne]
  let m (i : ι) (j : J) := e (x i) j - e (y i) j
  have hm (i : ι) : ∑ j : J, m i j • u j = b (x i) - b (y i) := by
    simp only [m, sub_smul, Finset.sum_sub_distrib, he]
    abel
  have hmem (i : ι) : v i - ∑ j : J, m i j • u j ∈ H := by
    rw [← hxy i, hm]
    convert H.sub_mem (hsub (x i)) (hsub (y i)) using 1
    abel
  let z (i : ι) : H := ⟨v i - ∑ j : J, m i j • u j, hmem i⟩
  have hind' : LinearIndependent ℤ (fun i ↦ (z i : ℂ) + ∑ j, m i j • u j) := by
    simpa [z] using hind
  have hbound := card_le_three_add_card_of_proper_height h hproper u z m hind'
  have hJ : Fintype.card J = A.card - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (hb x₀)]
  have hA : 0 < A.card := Finset.card_pos.2 ⟨b₀, hb x₀⟩
  omega

/-- A coset cover with a proper integer height bounds the rank of any scaled sequence of
consecutive powers of a primitive root observed among differences of covered points. -/
theorem min_length_totient_le_card_add_two_of_direction_progression {α : Type*} [Nonempty α]
    {a : α → ℂ} {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hcover : ∀ x, ∃ b ∈ A, a x - b ∈ H) {m L : ℕ} (hm : 0 < m)
    {B ζ : ℂ} (hB : B ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hdir : ∀ j < L, ∃ x y : α, a x - a y = B * ζ ^ j) :
    min L (Nat.totient m) ≤ A.card + 2 := by
  let d := min L (Nat.totient m)
  have hdeg : (minpoly ℚ ζ).natDegree = Nat.totient m := by
    rw [← cyclotomic_eq_minpoly_rat hζ hm, natDegree_cyclotomic]
  have hbase : LinearIndependent ℚ (fun j : Fin (Nat.totient m) ↦ ζ ^ (j : ℕ)) := by
    rw [← hdeg]
    exact linearIndependent_pow ζ
  let f : Fin d ↪ Fin (Nat.totient m) := Fin.castLEEmb (min_le_right _ _)
  have hind : LinearIndependent ℚ (fun i : Fin d ↦ B * ζ ^ (i : ℕ)) :=
    (hbase.comp f f.injective).map_injOn (LinearMap.mulLeft ℚ B) (mul_right_injective₀ hB).injOn
  have hbound := card_le_card_add_two_of_independent_differences h hproper hcover
    (hind.restrict_scalars' ℤ) (fun i ↦ hdir i (i.isLt.trans_le (min_le_left _ _)))
  simpa only [Fintype.card_fin, d] using hbound

/-- If the observed steps include consecutive directions with exponent increment two or
negative two, counted up to sign, a proper-height coset cover needs at least the associated
cyclotomic rank minus two representatives. -/
theorem min_length_totient_le_card_add_two_of_outer_directions {a : ℕ → ℂ}
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hcover : ∀ x, ∃ b ∈ A, a x - b ∈ H) {n L : ℕ} (hn : 0 < n)
    {q : ℂ} (hq : IsPrimitiveRoot q n) {s ε : ℤ} (hε : ε = 2 ∨ ε = -2)
    (hdir : ∀ j < L, ∃ i, a (i + 1) - a i = 2 * q ^ (s + ε * (j : ℤ)) ∨
      a i - a (i + 1) = 2 * q ^ (s + ε * (j : ℤ))) :
    min L (Nat.totient (n / n.gcd 2)) ≤ A.card + 2 := by
  have hq₀ : q ≠ 0 := hq.ne_zero hn.ne'
  have hgcd : 0 < n.gcd 2 := Nat.gcd_pos_of_pos_left _ hn
  have hm : 0 < n / n.gcd 2 := Nat.div_pos (Nat.gcd_le_left _ hn) hgcd
  have hq₂ : IsPrimitiveRoot (q ^ (2 : ℕ)) (n / n.gcd 2) := hq.pow_div_gcd 2 hgcd.ne'
  have hroot : IsPrimitiveRoot (q ^ ε) (n / n.gcd 2) := by
    have heq : q ^ (2 : ℤ) = q ^ (2 : ℕ) := zpow_natCast q 2
    rcases hε with rfl | rfl
    · simpa only [heq] using hq₂
    · simpa only [zpow_neg, heq] using hq₂.inv
  refine min_length_totient_le_card_add_two_of_direction_progression h hproper hcover hm
    (mul_ne_zero (two_ne_zero' ℂ) (zpow_ne_zero s hq₀)) hroot fun j hj ↦ ?_
  have heq : 2 * q ^ (s + ε * (j : ℤ)) = (2 * q ^ s) * (q ^ ε) ^ j := by
    rw [zpow_add₀ hq₀, zpow_mul, zpow_natCast, mul_assoc]
  obtain ⟨i, hi | hi⟩ := hdir j hj
  · exact ⟨i + 1, i, hi.trans heq⟩
  · exact ⟨i, i + 1, hi.trans heq⟩

end TDCSG.CriticalRadius

end
