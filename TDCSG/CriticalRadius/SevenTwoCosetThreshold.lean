/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenLatticeUpper
public import TDCSG.CriticalRadius.SevenTwoCosets

/-!
# The exact order-seven two-coset threshold

Every infinite-range order-seven switch walk covered by at most two translates of
a dense subgroup with a proper integer height reduces to an infinite-range lattice
walk at half the radius. The lattice lens yields the sharp radius `2√2` for such covers.
-/

@[expose] public section

open Complex Set
open scoped ComplexConjugate Real

namespace TDCSG.Seven

open CriticalRadius LatticeWalk

local notation "ζ" => FoldedWalk.zeta 7

/-- An infinite-range order-seven switch walk covered by at most two dense proper-height
cosets gives an infinite-range walk in the four-direction lattice chart at half the radius. -/
theorem exists_lattice_step_walk_of_two_coset_cover {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hA : A.card ≤ 2) (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ v : ℕ → ℂ × Bool, (range fun i ↦ (v i).1).Infinite ∧
      ∀ i, Step (r / 2) (v i) (v (i + 1)) := by
  classical
  obtain ⟨x, y, k, hinj, hy, hx, hk, hyne, hcard, hproj⟩ :=
    exists_nonprojecting_switch_ray h hdense hproper hA hinf hcoset hcenter hactive hstep
  obtain ⟨F, hF⟩ := exists_normalizing_direction_isometry hcard hproj
  have hζ : conj ζ = directionA := by
    rw [← directionB_eq_zeta, directionB_eq_conj]
    simp
  have hdirs (i : ℕ) :
      F (ζ ^ (k i : ℕ)) ∈ ({1, directionA, directionB, directionC} : Set ℂ) := by
    have hi := hF i
    rw [map_pow, hζ, ← directionB_eq_zeta, show directionA ^ 3 = directionC from rfl] at hi
    rw [← directionB_eq_zeta]
    simpa only [Set.insert_comm directionB directionA] using hi
  let transform (z : ℂ) := F ((z - p) / 2)
  let v (i : ℕ) := (transform (x i), decide (y i = rightCenter))
  have hleft (i : ℕ) (hi : y i = leftCenter) : v i = (transform (x i), false) := by
    norm_num [v, hi, leftCenter, rightCenter]
  have hright (i : ℕ) (hi : y i = rightCenter) : v i = (transform (x i), true) := by
    simp [v, hi]
  have hnorm (i : ℕ) : ‖transform (x i)‖ ≤ r / 2 := by
    dsimp only [transform]
    rw [F.norm_map, norm_div, norm_ofNat, ← dist_eq_norm, dist_comm]
    exact div_le_div_of_nonneg_right (hx i).le (by norm_num)
  have hdir {i j l : ℕ} (hij : x j - x i = 2 * ζ ^ (k l : ℕ)) :
      transform (x j) - transform (x i) ∈ ({1, directionA, directionB, directionC} : Set ℂ) := by
    have he : (x j - p) / 2 - (x i - p) / 2 = ζ ^ (k l : ℕ) := by
      linear_combination (1 / 2 : ℂ) * hij
    dsimp only [transform]
    rw [← map_sub, he]
    exact hdirs l
  refine ⟨v, ?_, fun i ↦ ?_⟩
  · have hxinf : (range x).Infinite := by
      intro hfin
      refine infinite_range_of_injective hinj
        ((hfin.prod ((finite_singleton rightCenter).insert leftCenter)).subset ?_)
      rintro _ ⟨i, rfl⟩
      exact ⟨mem_range_self i, hy i⟩
    have htransform : Function.Injective transform := by
      intro z z' he
      exact sub_left_injective ((div_left_inj₀ (by norm_num : (2 : ℂ) ≠ 0)).mp (F.injective he))
    change (range fun i ↦ transform (x i)).Infinite
    rw [range_comp']
    exact hxinf.image htransform.injOn
  · simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy i with hi | hi <;> rcases hy (i + 1) with hj | hj
    · exact (hyne i (hi.trans hj.symm)).elim
    · rw [hleft i hi, hright (i + 1) hj]
      apply Step.forward (hnorm i) (hnorm (i + 1))
      apply hdir (l := i)
      rw [hk i, hi, hj]
      norm_num [leftCenter, rightCenter]
    · rw [hright i hi, hleft (i + 1) hj]
      apply Step.reverse (hnorm (i + 1)) (hnorm i)
      apply hdir (l := i)
      rw [← neg_sub (x (i + 1)) (x i), hk i, hi, hj]
      norm_num [leftCenter, rightCenter]
    · exact (hyne i (hi.trans hj.symm)).elim

private theorem two_mul_sqrt_two_le_of_two_coset_cover {r : ℝ} {p : ℂ} {a c : ℕ → ℂ}
    {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hA : A.card ≤ 2) (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    2 * Real.sqrt 2 ≤ r := by
  obtain ⟨v, hv, hwalk⟩ :=
    exists_lattice_step_walk_of_two_coset_cover h hdense hproper hA hinf hcoset hcenter
      hactive hstep
  linarith only [sqrt_two_le_of_infinite_step_walk v hv hwalk]

/-- Any finite cover below radius `2√2` of an infinite-range order-seven switch walk
by translates of a dense subgroup with a proper integer height has at least three
representatives. -/
theorem three_le_card_dense_coset_cover_of_lt_two_mul_sqrt_two {r : ℝ} {p : ℂ}
    {a c : ℕ → ℂ} {A : Finset ℂ} {H : AddSubgroup ℂ} (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hr : r < 2 * Real.sqrt 2) (hinf : (range a).Infinite)
    (hcoset : ∀ i, ∃ b ∈ A, a i - b ∈ H)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    3 ≤ A.card := by
  by_contra! hA
  exact hr.not_ge (two_mul_sqrt_two_le_of_two_coset_cover h hdense hproper (by omega)
    hinf hcoset hcenter hactive hstep)

/-- An infinite-range normalized order-seven switch walk covered by at most two translates
of a dense subgroup with a proper integer height exists exactly at radii at least `2√2`. -/
theorem exists_two_coset_walk_iff {r : ℝ} :
    (∃ (p : ℂ) (a c : ℕ → ℂ) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ),
      A.card ≤ 2 ∧ Dense (H : Set ℂ) ∧
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      (range a).Infinite ∧
      (∀ i, ∃ b ∈ A, a i - b ∈ H) ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      ∀ i, ∃ k : ℕ, exp (-(2 * π * I / 7)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ↔
      2 * Real.sqrt 2 ≤ r := by
  constructor
  · rintro ⟨p, a, c, A, H, h, hA, hdense, hproper, hinf, hcoset, hcenter, hactive, hstep⟩
    exact two_mul_sqrt_two_le_of_two_coset_cover h hdense hproper hA hinf hcoset hcenter
      hactive hstep
  · intro hr
    classical
    obtain ⟨a, c, H, h, hdense, hproper, -, -, -, hinf, hside, hactive, -, hstep⟩ :=
      exists_two_coset_walk_at_two_mul_sqrt_two
    refine ⟨0, a, c, {0, 2}, H, h, ?_, hdense, hproper, hinf, ?_, ?_,
      fun i ↦ (hactive i).trans hr, hstep⟩
    · exact (Finset.card_insert_le 0 {2}).trans (by simp)
    · intro i
      rcases hside i with ⟨-, hleft⟩ | ⟨-, hright⟩
      · exact ⟨0, by simp, by simpa using hleft⟩
      · exact ⟨2, by simp, hright⟩
    · intro i
      exact (hside i).elim (fun hleft ↦ Or.inl hleft.1) (fun hright ↦ Or.inr hright.1)

end TDCSG.Seven
