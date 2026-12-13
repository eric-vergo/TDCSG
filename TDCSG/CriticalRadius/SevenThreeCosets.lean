/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenMissingDirection
public import TDCSG.CriticalRadius.SplitExamples
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TDCSG.CriticalRadius.SevenChordCopy
import TDCSG.CriticalRadius.SevenDirectionSearch
import TDCSG.CriticalRadius.SevenDirections
import TDCSG.CriticalRadius.SevenLocalCopy

/-!
# The order-seven obstruction to a three-coset cover

An infinite-range switch walk uses all seven directions at radii at most `1.6236`, or at
radii at most `1.7` under a finite dense coset cover with a proper integer height. Three
coset representatives would account for these directions with at most two extra generators,
contradicting rational independence.
-/

@[expose] public section

open Complex Metric Set
open scoped BigOperators Real

namespace TDCSG.Seven

open CriticalRadius

local notation "ζ" => FoldedWalk.zeta 7

/-- Modulo `H`, two vectors cannot span a nonzero integer multiple of every order-seven
switch displacement. -/
def HasSevenDirectionRank (H : AddSubgroup ℂ) : Prop :=
  ∀ {J : Type} [Fintype J], Fintype.card J ≤ 2 → ∀ (x : J → ℂ) {m : ℤ}, m ≠ 0 →
    ∀ e : Fin 7 → J → ℤ, ¬ ∀ d : Fin 7,
      m • (2 * ζ ^ (d : ℕ)) - ∑ j, e d j • x j ∈ H

/-- The first six directions remain rationally independent after a common nonzero integer
scaling of the switch displacement. -/
theorem linearIndependent_seven_direction_multiples {m : ℤ} (hm : m ≠ 0) :
    LinearIndependent ℚ (fun d : Fin 6 ↦ m • (2 * ζ ^ (d : ℕ))) := by
  have hne : (m : ℂ) * 2 ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hm) (two_ne_zero' ℂ)
  have hli :=
    linearIndependent_seven_zeta_pow.map_injOn (LinearMap.mulLeft ℚ ((m : ℂ) * 2))
      (mul_right_injective₀ hne).injOn
  change LinearIndependent ℚ (fun d : Fin 6 ↦ ((m : ℂ) * 2) * ζ ^ (d : ℕ)) at hli
  simpa only [zsmul_eq_mul, mul_assoc] using hli

/-- A proper integer height bounds the subgroup's contribution to the direction rank. -/
theorem hasSevenDirectionRank_of_proper_height {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) :
    HasSevenDirectionRank H := by
  intro J _ hJ x m hm e he
  let z (d : Fin 6) : H :=
    ⟨m • (2 * ζ ^ (d : ℕ)) - ∑ j, e d.castSucc j • x j, he d.castSucc⟩
  have hind : LinearIndependent ℤ (fun d ↦ (z d : ℂ) + ∑ j, e d.castSucc j • x j) :=
    by simpa [z] using (linearIndependent_seven_direction_multiples hm).restrict_scalars' ℤ
  have hbound := card_le_three_add_card_of_proper_height h hproper x z
    (fun d ↦ e d.castSucc) hind
  simp only [Fintype.card_fin] at hbound
  omega

/-- The indicator of a representative evaluates to its difference from the base representative. -/
theorem linearCombination_indicator_rep_difference {A : Finset ℂ} {b : ℂ} (hb : b ∈ A) (b₀ : ℂ) :
    Fintype.linearCombination ℤ (fun j : ↥(A.erase b₀) ↦ (j : ℂ) - b₀)
      (fun j ↦ if (j : ℂ) = b then 1 else 0) = b - b₀ := by
  classical
  rw [Fintype.linearCombination_apply]
  by_cases h : b = b₀
  · simp [h, fun j : ↥(A.erase b₀) ↦ (Finset.mem_erase.1 j.2).1]
  · let j₀ : ↥(A.erase b₀) := ⟨b, Finset.mem_erase.2 ⟨h, hb⟩⟩
    rw [Fintype.sum_eq_single j₀]
    · simp [j₀]
    · intro j hj
      have hne : (j : ℂ) ≠ b := fun he ↦ hj (Subtype.ext he)
      simp [hne]

private theorem center_difference {x y : ℂ}
    (hx : x ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hy : y ∈ ({leftCenter, rightCenter} : Set ℂ)) (hne : y ≠ x) : y - x = 2 ∨ y - x = -2 := by
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | contradiction | norm_num [leftCenter, rightCenter]

/-- An alternating switch walk using all seven directions requires at least four cosets
when the covering subgroup satisfies the direction rank bound. -/
theorem four_le_card_coset_cover_of_all_directions {a c : ℕ → ℂ} {k : ℕ → Fin 7}
    {A : Finset ℂ} {H : AddSubgroup ℂ} (hrank : HasSevenDirectionRank H)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hswitch : ∀ i, c (i + 1) ≠ c i)
    (hdir : ∀ i, a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ))
    (hsurj : Function.Surjective k) : 4 ≤ A.card := by
  classical
  by_contra! hA
  choose i hi using hsurj
  have hdiff (j : Fin 7) : ∃ x y : ℕ, a x - a y = 2 * ζ ^ (j : ℕ) := by
    have h := hdir (i j)
    rw [hi j] at h
    rcases center_difference (hcenter (i j)) (hcenter (i j + 1)) (hswitch (i j)) with hs | hs
    · rw [hs] at h
      exact ⟨i j + 1, i j, h⟩
    · rw [hs] at h
      exact ⟨i j, i j + 1, by linear_combination -h⟩
  choose b hb hoffset using hcoset
  choose x y hxy using hdiff
  let J := ↥(A.erase (b 0))
  let u (j : J) := (j : ℂ) - b 0
  let mark (i : ℕ) (j : J) : ℤ := if (j : ℂ) = b i then 1 else 0
  have hmark (i : ℕ) : Fintype.linearCombination ℤ u (mark i) = b i - b 0 :=
    linearCombination_indicator_rep_difference (hb i) (b 0)
  have hJ : Fintype.card J ≤ 2 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (hb 0)]
    omega
  refine hrank hJ u (m := 1) one_ne_zero (fun d ↦ mark (x d) - mark (y d)) (fun d ↦ ?_)
  rw [one_zsmul, ← Fintype.linearCombination_apply, map_sub, hmark, hmark, ← hxy]
  convert H.sub_mem (hoffset (x d)) (hoffset (y d)) using 1
  abel

/-- An alternating order-seven switch walk that uses all seven directions requires at least
four coset representatives for any covering subgroup with a proper integer height. -/
theorem four_le_card_dense_coset_cover_of_all_directions {a c : ℕ → ℂ} {k : ℕ → Fin 7}
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hswitch : ∀ i, c (i + 1) ≠ c i)
    (hdir : ∀ i, a (i + 1) - a i = (c (i + 1) - c i) * ζ ^ (k i : ℕ))
    (hsurj : Function.Surjective k) : 4 ≤ A.card :=
  four_le_card_coset_cover_of_all_directions (hasSevenDirectionRank_of_proper_height h hproper)
    hcoset hcenter hswitch hdir hsurj

/-- An infinite-range order-seven switch walk admits an injective alternating walk with root
directions and with all spatial positions in the range of the original walk. -/
theorem exists_injective_alternating_switch_walk_in_range {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ (x y : ℕ → ℂ) (k : ℕ → Fin 7), Function.Injective (fun i ↦ (x i, y i)) ∧
      (range x).Infinite ∧ (range x ⊆ range a) ∧
      (∀ i, y i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, y (i + 1) ≠ y i) ∧
      (∀ i, dist p (x i) ≤ r) ∧
      (∀ i, x (i + 1) - x i = (y (i + 1) - y i) * ζ ^ (k i : ℕ)) := by
  classical
  obtain ⟨x, y, hxyinj, hsub, hxy⟩ :=
    exists_injective_switch_walk_in_range (n := 7) (by decide) hinf hcenter hactive hstep
  have hdata (i : ℕ) : ∃ j : ℕ, a j = x i ∧ c j = y i := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    exact ⟨j, Prod.mk.inj hj⟩
  choose j hj using hdata
  have hy (i : ℕ) : y i ∈ ({leftCenter, rightCenter} : Set ℂ) := (hj i).2 ▸ hcenter (j i)
  have hx (i : ℕ) : dist p (x i) ≤ r := (hj i).1 ▸ hactive (j i)
  have hxinf : (range x).Infinite := by
    intro hfin
    refine infinite_range_of_injective hxyinj
      ((hfin.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, hy i⟩
  choose t ht using hxy
  let k (i : ℕ) : Fin 7 := ⟨t i % 7, Nat.mod_lt _ (by decide)⟩
  have hdir (i : ℕ) : x (i + 1) - x i = (y (i + 1) - y i) * ζ ^ (k i : ℕ) := by
    change x (i + 1) - x i = (y (i + 1) - y i) * ζ ^ (t i % 7)
    rw [← pow_eq_pow_mod _ (FoldedWalk.zeta_pow_order (n := 7) (by decide)), ← ht i]
    change x (i + 1) - x i = (Letter.factor 7 .a ^ t i * (x (i + 1) - x i)) * ζ ^ t i
    rw [mul_right_comm, FoldedWalk.factor_pow_mul_zeta_pow, one_mul]
  have hswitch (i : ℕ) : y (i + 1) ≠ y i := by
    intro he
    have hxe : x (i + 1) = x i := by simpa [he, sub_eq_zero] using hdir i
    exact Nat.succ_ne_self i (hxyinj (Prod.ext hxe he))
  refine ⟨x, y, k, hxyinj, hxinf, ?_, hy, hswitch, hx, hdir⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨j i, (hj i).1⟩

/-- At radii at most `1.7`, a finite cover of an infinite-range order-seven switch walk by
translates of a dense subgroup with a proper integer height needs at least four representatives. -/
theorem four_le_card_dense_coset_cover {r : ℝ} {p : ℂ} {a c : ℕ → ℂ} {A : Finset ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ≤ 1.7) (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ A.card := by
  obtain ⟨x, y, k, -, hxinf, hsub, hy, hswitch, hx, hdir⟩ :=
    exists_injective_alternating_switch_walk_in_range hinf hcenter hactive hstep
  have hxcoset (i : ℕ) : ∃ b ∈ A, x i - b ∈ H := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    exact hj ▸ hcoset j
  have hrange := range_eq_univ_of_dense_coset_switch_walk hr h hdense hproper hxinf hxcoset hy
    hswitch hx hdir
  exact four_le_card_dense_coset_cover_of_all_directions h hproper hxcoset hy hswitch hdir
    (range_eq_univ.1 hrange)

/-- A lower bound on the number of representatives in every finite coset cover is also a
lower bound on the cardinality of the walk's image in the quotient. -/
theorem le_encard_of_le_card_coset_covers {m : ℕ} {a : ℕ → ℂ} {H : AddSubgroup ℂ}
    (hcard : ∀ A : Finset ℂ, (∀ i, ∃ b ∈ A, a i - b ∈ H) → m ≤ A.card) :
    (m : ENat) ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  classical
  let Q := range fun i ↦ (a i : ℂ ⧸ H)
  change (m : ENat) ≤ Q.encard
  by_cases hQ : Q.Finite
  · choose b hb using fun q : ℂ ⧸ H ↦ QuotientAddGroup.mk_surjective q
    let A := hQ.toFinset.image b
    have hcoset (i : ℕ) : ∃ z ∈ A, a i - z ∈ H :=
      ⟨b (a i : ℂ ⧸ H), Finset.mem_image.2 ⟨_, hQ.mem_toFinset.2 (mem_range_self i), rfl⟩,
        QuotientAddGroup.eq_iff_sub_mem.1 (hb (a i : ℂ ⧸ H)).symm⟩
    rw [hQ.encard_eq_coe_toFinset_card]
    exact_mod_cast (hcard A hcoset).trans Finset.card_image_le
  · simp [Infinite.encard_eq hQ]

/-- At radii at most `1.7`, an infinite-range order-seven switch walk visits at least four
cosets of every dense subgroup with a proper integer height. -/
theorem four_le_encard_switch_cosets {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ≤ 1.7) (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  exact le_encard_of_le_card_coset_covers (m := 4) fun _ hcoset ↦
    four_le_card_dense_coset_cover h hdense hproper hr hinf hcoset hcenter hactive hstep

/-- At radius at most `1.6236`, a finite cover of an infinite-range order-seven switch walk
by cosets of a subgroup with a proper integer height needs at least four representatives. -/
theorem four_le_card_switch_coset_cover {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ≤ 1.6236) (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ A.card := by
  obtain ⟨x, y, k, -, hxinf, hsub, hy, hswitch, hx, hdir⟩ :=
    exists_injective_alternating_switch_walk_in_range hinf hcenter hactive hstep
  have hxcoset (i : ℕ) : ∃ b ∈ A, x i - b ∈ H := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    exact hj ▸ hcoset j
  have hrange := range_eq_univ_of_infinite_alternating_switch_walk hr hxinf hy hswitch hx hdir
  exact four_le_card_dense_coset_cover_of_all_directions h hproper hxcoset hy hswitch hdir
    (range_eq_univ.1 hrange)

/-- At radius at most `1.6236`, an infinite-range order-seven switch walk visits at least
four cosets of every subgroup with a proper integer height. -/
theorem four_le_encard_switch_cosets_of_radius_le {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r ≤ 1.6236) (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  exact le_encard_of_le_card_coset_covers (m := 4) fun _ hcoset ↦
    four_le_card_switch_coset_cover h hproper hr hinf hcoset hcenter hactive hstep

/-- At the order-seven critical radius, an infinite-range switch walk visits at least four
cosets of every dense subgroup with a proper integer height. -/
theorem four_le_encard_switch_cosets_criticalRadius {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius 7)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  exact four_le_encard_switch_cosets h hdense hproper
    (criticalRadius_le_chordCopy.trans (by norm_num)) hinf hcenter hactive hstep

/-- At the certified radius `1.623576492`, an infinite-range order-seven switch walk visits
at least four cosets of every dense subgroup with a proper integer height. -/
theorem four_le_encard_switch_cosets_closePair {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ 1.623576492)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  exact four_le_encard_switch_cosets h hdense hproper (by norm_num) hinf hcenter hactive hstep

/-- At the original candidate radius, an infinite-range order-seven switch walk visits at least
four cosets of every dense subgroup with a proper integer height. -/
theorem four_le_encard_switch_cosets_candidate {p : ℂ} {a c : ℕ → ℂ}
    {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hinf : (range a).Infinite) (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ candidate)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    4 ≤ (range fun i ↦ (a i : ℂ ⧸ H)).encard := by
  exact four_le_encard_switch_cosets h hdense hproper
    (candidate_bounds.2.le.trans (by norm_num)) hinf hcenter hactive hstep

end TDCSG.Seven

end
