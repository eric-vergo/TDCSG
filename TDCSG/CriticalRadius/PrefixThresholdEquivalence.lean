/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetThreshold
public import TDCSG.CriticalRadius.SmallDifferenceThreshold
import TDCSG.CriticalRadius.LineDegree
import TDCSG.CriticalRadius.TransverseCompression

/-!
# Equivalence of the switch prefix thresholds

Small difference witnesses and bounded coset witnesses characterize the same radii.
Each radius in either set admits an injective switch walk in finitely many cosets of
one subgroup with a proper integer height in the plane.
-/

@[expose] public section

open Complex Set
open scoped Real

namespace TDCSG.CriticalRadius

private theorem not_injOn_switch_prefix_two_of_order_zero {a c : ℕ → ℂ}
    (hcenter : ∀ i ≤ 2, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hstep : ∀ i < 2, ∃ k : ℕ, exp (-(2 * π * I / (0 : ℂ))) ^ k *
      (a (i + 1) - a i) = c (i + 1) - c i) :
    ¬ InjOn (fun i ↦ (a i, c i)) (Iic 2) := by
  classical
  intro hinj
  have hconstant (i : ℕ) (hi : i ≤ 2) : a i - c i = a 0 - c 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨k, hk⟩ := hstep i (by omega)
      simp only [div_zero, neg_zero, exp_zero, one_pow, one_mul] at hk
      rw [← ih (by omega)]
      linear_combination hk
  have hcard : (Finset.range 3).card ≤ ({leftCenter, rightCenter} : Finset ℂ).card := by
    refine Finset.card_le_card_of_injOn c ?_ ?_
    · intro i hi
      simpa using hcenter i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    · intro i hi j hj hc
      have hi' : i ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hj' : j ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have ha := (hconstant i hi').trans (hconstant j hj').symm
      rw [hc] at ha
      exact hinj hi' hj' (Prod.ext (sub_left_injective ha) hc)
  have hlabels := Finset.card_insert_le leftCenter ({rightCenter} : Finset ℂ)
  simp only [Finset.card_singleton, Finset.card_range] at hcard hlabels
  omega

private theorem not_mem_boundedCosetRadii_zero {r : ℝ} : r ∉ boundedCosetRadii 0 := by
  rintro ⟨M, hprefix⟩
  obtain ⟨_, _, _, _, _, _, _, _, hinj, hcenter, _, hstep, _⟩ := hprefix 2
  exact not_injOn_switch_prefix_two_of_order_zero hcenter (by simpa using hstep) hinj

/-- A radius admits bounded coset prefixes of every length exactly when it admits an
injective switch walk in a finite cover by cosets of one subgroup with a proper
integer height. The walk fits at the limiting radius itself. -/
theorem mem_boundedCosetRadii_iff_exists_injective_switch_walk_with_finite_coset_cover
    {n : ℕ} {r : ℝ} :
    r ∈ boundedCosetRadii n ↔
      ∃ (p : ℂ) (a c : ℕ → ℂ) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ),
        (∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
        Function.Injective (fun i ↦ (a i, c i)) ∧ (range a).Infinite ∧
        (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
        (∀ i, dist p (a i) ≤ r) ∧
        (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
        ∀ i, ∃ b ∈ A, a i - b ∈ H := by
  classical
  constructor
  · intro hr
    have hn : n ≠ 0 := by
      rintro rfl
      exact not_mem_boundedCosetRadii_zero hr
    obtain ⟨M, hprefix⟩ := hr
    obtain ⟨p, a, c, l, H, h, b, hproper, hinf, hcenter, hactive, hstep, hcover⟩ :=
      exists_infinite_switch_walk_of_bounded_coset_prefixes hn hprefix
    obtain ⟨a', c', hinj, hsub, hstep'⟩ :=
      exists_injective_switch_walk_in_range hn hinf hcenter hactive hstep
    have hmatch (i : ℕ) : ∃ j, a j = a' i ∧ c j = c' i := by
      obtain ⟨j, hj⟩ := hsub (mem_range_self i)
      exact ⟨j, Prod.mk.inj hj⟩
    have hcenter' (i : ℕ) : c' i ∈ ({leftCenter, rightCenter} : Set ℂ) := by
      obtain ⟨j, _, hj⟩ := hmatch i
      rw [← hj]
      exact hcenter j
    have hinf' : (range a').Infinite := by
      intro hfin
      refine infinite_range_of_injective hinj
        ((hfin.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_)
      rintro _ ⟨i, rfl⟩
      exact ⟨mem_range_self i, hcenter' i⟩
    refine ⟨p, a', c', Finset.univ.image b, H, h, hproper, hinj, hinf', hcenter',
      ?_, hstep', ?_⟩
    · intro i
      obtain ⟨j, hj, _⟩ := hmatch i
      rw [← hj]
      exact hactive j
    · intro i
      obtain ⟨j, hj, _⟩ := hmatch i
      rw [← hj]
      exact ⟨b (l j), Finset.mem_image_of_mem _ (Finset.mem_univ _), hcover j⟩
  · rintro ⟨p, a, c, A, H, h, hproper, hinj, _, hcenter, hactive, hstep, hcover⟩
    exact mem_boundedCosetRadii_of_injective_switch_walk_with_finite_coset_cover
      A H h hproper hinj hcenter hactive hstep hcover

/-- Small difference prefixes and bounded coset prefixes characterize the same radii,
including the zero order, for which both sets are empty. -/
theorem smallDifferenceRadii_eq_boundedCosetRadii (n : ℕ) :
    smallDifferenceRadii n = boundedCosetRadii n := by
  classical
  ext r
  constructor
  · rintro ⟨L, C, hprefix⟩
    have hn : n ≠ 0 := by
      rintro rfl
      obtain ⟨k, _, _, _, _, hk, hinj, hcenter, _, hstep, _, _⟩ := hprefix 2
      refine not_injOn_switch_prefix_two_of_order_zero (fun i hi ↦ hcenter i (hi.trans hk))
        (fun i hi ↦ ?_) (hinj.mono (Iic_subset_Iic.mpr hk))
      simpa using hstep i (hi.trans_le hk)
    obtain ⟨p, a, c, H, h, d, w, B, hproper, hinf, hcenter, hactive, hstep, hcover⟩ :=
      exists_infinite_switch_walk_of_small_difference_prefixes hn hprefix
    obtain ⟨p', a', c', A', H', h', hproper', hinj', _, hcenter', hactive', hstep', _, hcover'⟩ :=
      exists_injective_switch_walk_with_finite_coset_cover_of_bounded_transverse_walk
        hn {a 0} H h w B (fun L R ↦ (hproper L R).subset fun _ hz ↦ ⟨hz.1, hz.2.2⟩)
        hinf (fun i ↦ ⟨a 0, Finset.mem_singleton_self _, hcover i⟩) hcenter hactive hstep
    exact mem_boundedCosetRadii_of_injective_switch_walk_with_finite_coset_cover
      A' H' h' hproper' hinj' hcenter' hactive' hstep' hcover'
  · intro hr
    have hn : n ≠ 0 := by
      rintro rfl
      exact not_mem_boundedCosetRadii_zero hr
    obtain ⟨p, a, c, A, H, h, hproper, _, hinf, hcenter, hactive, hstep, hcover⟩ :=
      mem_boundedCosetRadii_iff_exists_injective_switch_walk_with_finite_coset_cover.mp hr
    exact mem_smallDifferenceRadii_of_infinite_switch_walk_with_finite_coset_cover
      hn A H h hproper hinf hcenter hactive hstep hcover

/-- A radius admits small difference prefixes of every length exactly when it admits an
injective switch walk in a finite cover by cosets of one subgroup with a proper
integer height. The walk fits at the limiting radius itself. -/
theorem mem_smallDifferenceRadii_iff_exists_injective_switch_walk_with_finite_coset_cover
    {n : ℕ} {r : ℝ} :
    r ∈ smallDifferenceRadii n ↔
      ∃ (p : ℂ) (a c : ℕ → ℂ) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ),
        (∀ (L : ℤ) (R : ℝ), {z : H | |h z| ≤ L ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
        Function.Injective (fun i ↦ (a i, c i)) ∧ (range a).Infinite ∧
        (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
        (∀ i, dist p (a i) ≤ r) ∧
        (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
        ∀ i, ∃ b ∈ A, a i - b ∈ H := by
  rw [smallDifferenceRadii_eq_boundedCosetRadii]
  exact mem_boundedCosetRadii_iff_exists_injective_switch_walk_with_finite_coset_cover

/-- At orders greater than two, attaining the bounded coset threshold bounds the
rational degree of the critical radius by twice the degree of the rotation field. -/
theorem natDegree_minpoly_criticalRadius_le_two_mul_finrank_of_mem_boundedCosetRadii
    {n : ℕ} (hn : 2 < n) (h : criticalRadius n ∈ boundedCosetRadii n) :
    (minpoly ℚ (criticalRadius n)).natDegree ≤ 2 * Module.finrank ℚ (cyclotomicField n) := by
  apply natDegree_minpoly_criticalRadius_le_two_mul_finrank_of_mem_smallDifferenceRadii hn
  rwa [smallDifferenceRadii_eq_boundedCosetRadii]

end TDCSG.CriticalRadius
