/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MultiplicativeSpectrumBasic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# A finite exponential table for squared chord measurements

This observer averages weighted Chebyshev values on genuine pair distances. The two orientations
of each pair assign the two reciprocal frequencies even when the distance is greater than four.
-/

@[expose] public section

namespace TDCSG.Continuation.MultiplicativeSpectrum

open Finset Polynomial Polynomial.Chebyshev

noncomputable section

/-- The complex Chebyshev evaluation at the normalized squared distance `D`. -/
def chordMode (D : ℝ) (n : ℕ) : ℂ := (T ℂ n).eval (1 - (D : ℂ) / 2)

/-- The canonical off-grid extension of the folded even character observer. -/
def chordWeight {N : ℕ} (χ : DirichletCharacter ℂ N) (D : ℝ) : ℂ :=
  2 * ∑ k ∈ range (N / 2), χ ((k + 1 : ℕ) : ZMod N) * chordMode D (k + 1)

/-- The squared distance of an ordered pair of site indices. -/
def pairDistance {N : ℕ} (X : Fin N → ℂ) (ij : Fin N × Fin N) : ℝ :=
  dist (X ij.1) (X ij.2) ^ 2

/-- Weighted Taylor readings of the distance table of a labeled planar configuration. -/
def reading {N : ℕ} (X : Fin N → ℂ) (w : ℝ → ℂ) (n : ℕ) : ℂ :=
  (∑ ij : Fin N × Fin N, w (pairDistance X ij) * chordMode (pairDistance X ij) n) / (N : ℂ) ^ 2

theorem exists_chordRoot (D : ℝ) : ∃ z : ℂ, z ≠ 0 ∧ z + z⁻¹ = 2 - (D : ℂ) := by
  let x : ℂ := 1 - (D : ℂ) / 2
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 2 - 1) (n := 2) (by decide)
  have hmul : (x + y) * (x - y) = 1 := by linear_combination -hy
  refine ⟨x + y, left_ne_zero_of_mul (hmul ▸ one_ne_zero), ?_⟩
  rw [← eq_inv_of_mul_eq_one_right hmul]
  dsimp [x]
  ring

/-- A choice of one reciprocal root for each squared distance. -/
def chordRoot (D : ℝ) : ℂ := (exists_chordRoot D).choose

theorem chordRoot_ne_zero (D : ℝ) : chordRoot D ≠ 0 := (exists_chordRoot D).choose_spec.1

theorem chordRoot_add_inv (D : ℝ) : chordRoot D + (chordRoot D)⁻¹ = 2 - (D : ℂ) :=
  (exists_chordRoot D).choose_spec.2

/-- The reciprocal root formula for the chord modes holds without a diameter restriction. -/
theorem two_mul_chordMode {D : ℝ} {z : ℂ} (hz : z ≠ 0) (hD : z + z⁻¹ = 2 - (D : ℂ))
    (n : ℕ) : 2 * chordMode D n = z ^ n + z⁻¹ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chordMode]; ring
  | one => simpa [chordMode, hD] using (show 2 * (1 - (D : ℂ) / 2) = 2 - (D : ℂ) by ring)
  | more n h₀ h₁ =>
    have hrec : chordMode D (n + 2) = (2 - (D : ℂ)) * chordMode D (n + 1) - chordMode D n := by
      unfold chordMode
      push_cast
      rw [T_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
      ring
    have hprod : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have hinv : z⁻¹ * z = 1 := by rw [mul_comm, hprod]
    have aux (u v : ℂ) (huv : u * v = 1) : u * v ^ (n + 1) = v ^ n := by
      rw [pow_succ', ← mul_assoc, huv, one_mul]
    rw [hrec, mul_sub, mul_left_comm (2 : ℂ), h₀, h₁, ← hD, add_mul, mul_add, mul_add,
      aux z _ hprod, aux _ z hinv, pow_succ' z (n + 1), pow_succ' z⁻¹ (n + 1)]
    ring

private theorem pairDistance_swap {N : ℕ} (X : Fin N → ℂ) (ij : Fin N × Fin N) :
    pairDistance X ij.swap = pairDistance X ij := by simp [pairDistance, dist_comm]

/-- The two orientations of a pair choose the two reciprocal frequencies. -/
def pairFrequency {N : ℕ} (X : Fin N → ℂ) (ij : Fin N × Fin N) : ℂ :=
  if ij.1 < ij.2 then chordRoot (pairDistance X ij) else (chordRoot (pairDistance X ij))⁻¹

private theorem pairFrequency_ne_zero {N : ℕ} (X : Fin N → ℂ) (ij : Fin N × Fin N) :
    pairFrequency X ij ≠ 0 := by
  unfold pairFrequency
  split <;> simp [chordRoot_ne_zero]

theorem pairFrequency_add_inv {N : ℕ} (X : Fin N → ℂ) (ij : Fin N × Fin N) :
    pairFrequency X ij + (pairFrequency X ij)⁻¹ = 2 - (pairDistance X ij : ℂ) := by
  unfold pairFrequency
  split
  · exact chordRoot_add_inv _
  · rw [inv_inv, add_comm, chordRoot_add_inv]

private theorem pairFrequency_swap {N : ℕ} (X : Fin N → ℂ) (ij : Fin N × Fin N)
    (h : ij.1 ≠ ij.2) : pairFrequency X ij.swap = (pairFrequency X ij)⁻¹ := by
  unfold pairFrequency
  rw [pairDistance_swap]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [hlt, hlt.not_gt]
  · simp [hgt, hgt.not_gt]

private theorem reading_eq_sum_pow {N : ℕ} (X : Fin N → ℂ) (w : ℝ → ℂ) (hw : w 0 = 0)
    (n : ℕ) : reading X w n = ∑ ij ∈ (univ : Finset (Fin N)).offDiag,
      (w (pairDistance X ij) / (N : ℂ) ^ 2) * pairFrequency X ij ^ n := by
  classical
  let S := (univ : Finset (Fin N)).offDiag
  let f := fun ij ↦ (w (pairDistance X ij) / (N : ℂ) ^ 2) * pairFrequency X ij ^ n
  have hsub : ∑ ij ∈ S, w (pairDistance X ij) * chordMode (pairDistance X ij) n =
      ∑ ij : Fin N × Fin N, w (pairDistance X ij) * chordMode (pairDistance X ij) n := by
    refine sum_subset (subset_univ _) fun ij _ hij ↦ ?_
    have he : ij.1 = ij.2 := by simpa [S] using hij
    simp [pairDistance, he, hw]
  have hswap : ∑ ij ∈ S, f ij.swap = ∑ ij ∈ S, f ij := by
    refine sum_bij (fun ij _ ↦ ij.swap) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ij hj
      simpa [S, ne_comm] using hj
    · intro i _ j _ he
      exact Prod.swap_injective he
    · exact fun ij hj ↦ ⟨ij.swap, by simpa [S, ne_comm] using hj, Prod.swap_swap _⟩
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [two_mul, two_mul]
  change reading X w n + reading X w n = (∑ ij ∈ S, f ij) + ∑ ij ∈ S, f ij
  conv_rhs => enter [1]; rw [← hswap]
  rw [← sum_add_distrib, ← two_mul]
  unfold reading
  rw [← hsub, sum_div, mul_sum]
  refine sum_congr rfl fun ij hij ↦ ?_
  have hne : ij.1 ≠ ij.2 := by simpa [S] using hij
  simp only [f, pairDistance_swap, pairFrequency_swap X ij hne, ← mul_add, add_comm]
  rw [← two_mul_chordMode (pairFrequency_ne_zero X ij) (pairFrequency_add_inv X ij)]
  ring

/-- The coefficient obtained by grouping all oriented pairs with frequency `z`. -/
def coefficient {N : ℕ} (X : Fin N → ℂ) (w : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∑ ij ∈ (univ : Finset (Fin N)).offDiag with pairFrequency X ij = z,
    w (pairDistance X ij) / (N : ℂ) ^ 2

/-- The nonzero coefficient support of the squared-distance readings. -/
def frequencies {N : ℕ} (X : Fin N → ℂ) (w : ℝ → ℂ) : Finset ℂ :=
  ((univ : Finset (Fin N)).offDiag.image (pairFrequency X)).filter fun z ↦
    coefficient X w z ≠ 0

/-- All members of a frequency fiber have the same distance, so their coefficients add. -/
theorem coefficient_eq_fiber {N : ℕ} (X : Fin N → ℂ) (w : ℝ → ℂ) (ij : Fin N × Fin N) :
    coefficient X w (pairFrequency X ij) =
      (#{kl ∈ (univ : Finset (Fin N)).offDiag | pairFrequency X kl = pairFrequency X ij} : ℂ) *
        (w (pairDistance X ij) / (N : ℂ) ^ 2) := by
  unfold coefficient
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun kl hkl ↦ ?_
  have he := pairFrequency_add_inv X kl
  rw [(mem_filter.mp hkl).2, pairFrequency_add_inv] at he
  have hd : pairDistance X kl = pairDistance X ij := by
    apply Complex.ofReal_injective
    linear_combination he
  rw [hd]

/-- A pair of distinct indices with nonzero weight supplies an occupied frequency. -/
theorem pairFrequency_mem {N : ℕ} (X : Fin N → ℂ) (w : ℝ → ℂ) (ij : Fin N × Fin N)
    (hij : ij.1 ≠ ij.2) (hw : w (pairDistance X ij) ≠ 0) :
    pairFrequency X ij ∈ frequencies X w := by
  have hi : ij ∈ (univ : Finset (Fin N)).offDiag := by simpa using hij
  have hcard : 0 < #{kl ∈ (univ : Finset (Fin N)).offDiag |
      pairFrequency X kl = pairFrequency X ij} := card_pos.mpr ⟨ij, mem_filter.mpr ⟨hi, rfl⟩⟩
  have hN : 0 < N := Fin.pos ij.1
  apply mem_filter.mpr ⟨mem_image_of_mem _ hi, ?_⟩
  rw [coefficient_eq_fiber]
  exact mul_ne_zero (by exact_mod_cast hcard.ne')
    (div_ne_zero hw (pow_ne_zero _ (by exact_mod_cast hN.ne')))

/-- At the full off-diagonal frequency count, every occupied coefficient has a singleton fiber. -/
theorem coefficient_eq_of_card {N : ℕ} (X : Fin N → ℂ) (w : ℝ → ℂ)
    (hcard : (frequencies X w).card = N * (N - 1)) {z : ℂ} (hz : z ∈ frequencies X w) :
    ∃ ij : Fin N × Fin N, pairFrequency X ij = z ∧
      coefficient X w z = w (pairDistance X ij) / (N : ℂ) ^ 2 := by
  let S := (univ : Finset (Fin N)).offDiag
  have hS : S.card = N * (N - 1) := by simp [S, Nat.mul_sub_left_distrib]
  have hi : (S.image (pairFrequency X)).card = S.card := le_antisymm card_image_le <|
    hS.trans hcard.symm ▸ card_le_card
      (filter_subset _ _ : frequencies X w ⊆ S.image (pairFrequency X))
  have hinj := injOn_of_card_image_eq hi
  obtain ⟨ij, hij, rfl⟩ := mem_image.mp (mem_filter.mp hz).1
  have hf : (S.filter fun kl ↦ pairFrequency X kl = pairFrequency X ij) = {ij} := by
    ext kl
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hk, he⟩ ↦ hinj hk hij he, fun h ↦ by subst kl; exact ⟨hij, rfl⟩⟩
  refine ⟨ij, rfl, ?_⟩
  rw [coefficient_eq_fiber, show (univ : Finset (Fin N)).offDiag = S from rfl, hf]
  simp

/-- The exact distance table and its occupied support bound. -/
theorem reading_expansion {N : ℕ} (X : Fin N → ℂ) (w : ℝ → ℂ) (hw : w 0 = 0) :
    0 ∉ frequencies X w ∧ 1 ∉ frequencies X w ∧ (frequencies X w).card ≤ N * (N - 1) ∧
      (∀ z ∈ frequencies X w, coefficient X w z ≠ 0) ∧
      reading X w = moment (frequencies X w) (coefficient X w) := by
  classical
  let S := (univ : Finset (Fin N)).offDiag
  let t := S.image (pairFrequency X)
  let c := coefficient X w
  let s := frequencies X w
  have hs : s ⊆ t := filter_subset _ _
  refine ⟨?_, ?_, ?_, fun z hz ↦ (mem_filter.mp hz).2, funext fun n ↦ ?_⟩
  · intro hz
    obtain ⟨ij, -, he⟩ := mem_image.mp (hs hz)
    exact pairFrequency_ne_zero X ij he
  · intro hz
    have hz' := (mem_filter.mp hz).2
    apply hz'
    refine sum_eq_zero fun ij hij ↦ ?_
    have he := pairFrequency_add_inv X ij
    rw [(mem_filter.mp hij).2, inv_one] at he
    have hd : pairDistance X ij = 0 := by
      apply Complex.ofReal_injective
      push_cast
      linear_combination he
    simp [hd, hw]
  · calc
      s.card ≤ t.card := card_le_card hs
      _ ≤ S.card := card_image_le
      _ = N * (N - 1) := by simp [S, Nat.mul_sub_left_distrib]
  · rw [reading_eq_sum_pow X w hw]
    have hm : moment s c n = moment t c n := by
      refine sum_subset hs fun z hz hzs ↦ ?_
      have he : c z = 0 := by simpa [s, frequencies, t, S, hz] using hzs
      simp [he]
    rw [hm]
    unfold moment
    rw [← sum_fiberwise_of_maps_to (g := pairFrequency X)
      (fun ij hij ↦ mem_image_of_mem _ hij)]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [c, coefficient, sum_mul]
    refine sum_congr rfl fun ij hij ↦ ?_
    rw [(mem_filter.mp hij).2]

/-- The finite multiplication test applies directly to the squared-distance readings. -/
theorem reading_complete_iff {N : ℕ} (X : Fin N → ℂ) (w : ℝ → ℂ) (hw : w 0 = 0) :
    Complete (reading X w) ↔ reading X w 1 = 1 ∧
      ∀ m < 2 * (N * (N - 1)), ∀ n < 2 * (N * (N - 1)),
        reading X w ((m + 1) * (n + 1)) = reading X w (m + 1) * reading X w (n + 1) := by
  obtain ⟨h₀, -, hc, -, he⟩ := reading_expansion X w hw
  rw [he]
  refine ⟨fun ⟨h₁, h⟩ ↦ ⟨h₁, fun m _ n _ ↦ h m n⟩, fun ⟨h₁, h⟩ ↦ ?_⟩
  exact (complete_iff h₀).mpr ⟨h₁, fun m hm n hn ↦
    h m (hm.trans_le (Nat.mul_le_mul_left _ hc)) n (hn.trans_le (Nat.mul_le_mul_left _ hc))⟩

end

end TDCSG.Continuation.MultiplicativeSpectrum
