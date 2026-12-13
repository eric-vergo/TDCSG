/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PenroseCoordinates
public import TDCSG.Walls.PenroseGeneric

/-!
# The five families of grid lines

A cell label records the upper endpoints of the five unit strips.
Its internal projection is controlled by the real coordinates left
between those endpoints and the grid heights.
-/

@[expose] public section

open Complex
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.Label

/-- The level in direction i, including the internal displacement. -/
noncomputable def gridHeight (u x : ℂ) (i : Fin 5) : ℝ :=
  (x * conj (dir i)).re - 2 / 5 * (u * conj (dir (i + i))).re

/-- The open strips specified by a pentagrid label. -/
def GridCell (u x : ℂ) (a : Label) : Prop :=
  ∀ i, a i - (1 : ℝ) < gridHeight u x i ∧ gridHeight u x i < a i

/-- The corresponding closed strips, including grid lines. -/
def GridClosed (u x : ℂ) (a : Label) : Prop :=
  ∀ i, a i - (1 : ℝ) ≤ gridHeight u x i ∧ gridHeight u x i ≤ a i

private theorem sum_dir_pow {k : ℕ} (hk : k.Coprime 5) :
    ∑ i : Fin 5, dir i ^ k = 0 := by
  simp only [dir, pow_right_comm zeta _ k]
  rw [Fin.sum_univ_eq_sum_range]
  exact (isPrimitiveRoot_zeta.pow_of_coprime _ hk).geom_sum_eq_zero (by decide)

private theorem fifth (i : Fin 5) : dir i ^ 5 = 1 := by
  rw [dir, pow_right_comm, isPrimitiveRoot_zeta.pow_eq_one, one_pow]

private theorem height_expansion (u x : ℂ) (i : Fin 5) :
    (gridHeight u x i : ℂ) = x / 2 * dir i ^ 4 + conj x / 2 * dir i -
      (u / 5 * dir i ^ 3 + conj u / 5 * dir i ^ 2) := by
  have h₁ : conj (dir i) = dir i ^ 4 := by
    apply mul_left_cancel₀ (show dir i ≠ 0 from norm_ne_zero_iff.mp (by rw [norm_dir]; norm_num))
    rw [mul_conj', norm_dir, ofReal_one, one_pow, ← pow_succ', fifth]
  have h₂ : conj (dir (i + i)) = dir i ^ 3 := by
    rw [dir_add, map_mul, h₁, ← pow_add, show 4 + 4 = 5 + 3 by rfl, pow_add, fifth, one_mul]
  rw [gridHeight, ofReal_sub, ofReal_mul, ofReal_div, re_eq_add_conj, re_eq_add_conj,
    map_mul, map_mul (starRingEnd ℂ) u, starRingEnd_self_apply, starRingEnd_self_apply,
    h₁, h₂, dir_add, ofReal_ofNat, ofReal_ofNat]
  ring

private theorem sums :
    (∑ i, dir i) = 0 ∧ (∑ i, dir i ^ 2) = 0 ∧ (∑ i, dir i ^ 3) = 0 ∧ (∑ i, dir i ^ 4) = 0 :=
  ⟨by simpa using sum_dir_pow (k := 1) (by decide), sum_dir_pow (by decide),
    sum_dir_pow (by decide), sum_dir_pow (by decide)⟩

/-- The five heights have zero mean. -/
theorem sum_gridHeight (u x : ℂ) : ∑ i, gridHeight u x i = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := sums
  apply ofReal_injective
  simp only [ofReal_sum, height_expansion, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h₁, h₂, h₃, h₄, mul_zero, add_zero, sub_zero, ofReal_zero]

/-- The physical component recovers the point in the grid plane. -/
theorem realProj_gridHeight (u x : ℂ) : realProj (gridHeight u x) = (5 / 2 : ℂ) * x := by
  obtain ⟨-, h₂, h₃, h₄⟩ := sums
  have he (i : Fin 5) : (gridHeight u x i : ℂ) * dir i =
      x / 2 + conj x / 2 * dir i ^ 2 - (u / 5 * dir i ^ 4 + conj u / 5 * dir i ^ 3) := by
    rw [height_expansion]
    linear_combination x / 2 * fifth i
  simp only [realProj, he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    h₂, h₃, h₄, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

/-- The internal component records exactly the negative of the shift. -/
theorem realInternal_gridHeight (u x : ℂ) : realInternal (gridHeight u x) = -u := by
  obtain ⟨h₁, -, h₃, h₄⟩ := sums
  have he (i : Fin 5) : (gridHeight u x i : ℂ) * dir i ^ 2 =
      x / 2 * dir i + conj x / 2 * dir i ^ 3 - (u / 5 + conj u / 5 * dir i ^ 4) := by
    rw [height_expansion]
    linear_combination (x / 2 * dir i - u / 5) * fifth i
  simp only [realInternal, he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    h₁, h₃, h₄, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

private theorem kernel (i : Fin 5) :
    1 + 2 * (dir i).re + 2 * (dir (i + i)).re = if i = 0 then 5 else 0 := by
  have h₁ : (dir 1).re = (φ - 1) / 2 := by rw [show dir 1 = zeta by simp [dir], re_zeta]
  have h₂ : (dir 2).re = -φ / 2 := re_zeta_sq
  have h₃ : (dir 3).re = -φ / 2 := re_zeta_pow_three
  have h₄ : (dir 4).re = (φ - 1) / 2 := re_zeta_pow_four
  fin_cases i <;> norm_num [h₁, h₂, h₃, h₄,
    show (3 + 3 : Fin 5) = 1 by rfl, show (4 + 4 : Fin 5) = 3 by rfl,
    show (1 + 1 : Fin 5) = 2 by rfl, show (2 + 2 : Fin 5) = 4 by rfl] <;> ring

/-- Real Fourier inversion in the physical and internal planes. -/
theorem real_fourier_inversion (t : Fin 5 → ℝ) (i : Fin 5) :
    (∑ j, t j) + 2 * (realProj t * conj (dir i)).re +
      2 * (realInternal t * conj (dir (i + i))).re = 5 * t i := by
  rw [realProj, realInternal, Finset.sum_mul, Finset.sum_mul, re_sum, re_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← show (∑ j : Fin 5, if j = i then 5 * t j else 0) = 5 * t i by simp]
  apply Finset.sum_congr rfl
  intro j _
  rw [sq, ← dir_add, mul_assoc, mul_assoc (t j : ℂ), dir_mul_conj_dir, dir_mul_conj_dir,
    show j + j - (i + i) = j - i + (j - i) by abel]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have h := kernel (j - i)
  simp only [sub_eq_zero] at h
  split_ifs at h ⊢ <;> linear_combination t j * h

private theorem cell_remainder_iff (u : ℂ) (a : Label) (S : Set ℝ) :
    (∃ x : ℂ, ∀ i, (a i : ℝ) - gridHeight u x i ∈ S) ↔
      ∃ t : Fin 5 → ℝ, (∀ i, t i ∈ S) ∧ (∑ j, t j) = (weight a : ℝ) ∧
        realInternal t = internal a + u := by
  have hw (t : Fin 5 → ℝ) : ∑ j, ((a j : ℝ) - t j) = (weight a : ℝ) - ∑ j, t j := by
    rw [Finset.sum_sub_distrib, weight_apply, Int.cast_sum]
  have hi (t : Fin 5 → ℝ) : realInternal (fun j ↦ (a j : ℝ) - t j) =
      internal a - realInternal t := by
    simp only [realInternal, ofReal_sub, ofReal_intCast, sub_mul, Finset.sum_sub_distrib]
    rfl
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨_, hx, ?_, ?_⟩
    · rw [hw, sum_gridHeight, sub_zero]
    · rw [hi, realInternal_gridHeight, sub_neg_eq_add]
  · rintro ⟨t, ht, hsum, hint⟩
    let d (i : Fin 5) := (a i : ℝ) - t i
    let x := (2 / 5 : ℂ) * realProj d
    have hp : realProj (gridHeight u x) = realProj d := by
      rw [realProj_gridHeight]; unfold x; ring
    have hd : ∑ j, d j = 0 := by unfold d; rw [hw, hsum, sub_self]
    have he : realInternal d = -u := by unfold d; rw [hi, hint, sub_add_cancel_left]
    refine ⟨x, fun i ↦ ?_⟩
    have hg := real_fourier_inversion (gridHeight u x) i
    have hf := real_fourier_inversion d i
    rw [sum_gridHeight, realInternal_gridHeight, hp] at hg
    rw [hd, he] at hf
    have hh : gridHeight u x i = d i := by linarith
    rw [hh, show d i = (a i : ℝ) - t i from rfl, sub_sub_cancel]
    exact ht i

/-- Open pentagrid cells correspond to internal projections of open cube slices. -/
theorem exists_gridCell_iff (u : ℂ) (a : Label) :
    (∃ x : ℂ, GridCell u x a) ↔ ∃ t : Fin 5 → ℝ, (∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∑ j, t j) = (weight a : ℝ) ∧ realInternal t = internal a + u := by
  rw [← cell_remainder_iff]
  refine exists_congr fun x ↦ forall_congr' fun i ↦ ?_
  rw [Set.mem_Ioo]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- Closed strips give the analogous correspondence for the closed cube. -/
theorem exists_gridClosed_iff (u : ℂ) (a : Label) :
    (∃ x : ℂ, GridClosed u x a) ↔ ∃ t : Fin 5 → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ j, t j) = (weight a : ℝ) ∧ realInternal t = internal a + u := by
  rw [← cell_remainder_iff]
  refine exists_congr fun x ↦ forall_congr' fun i ↦ ?_
  rw [Set.mem_Icc]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

private theorem component_pair (z : ℂ) (i j k : Fin 5) (c : ℝ) (hc : dir j + dir k = c) :
    (z * conj (dir (i + j))).re + (z * conj (dir (i + k))).re =
      c * (z * conj (dir i)).re := by
  rw [← add_re, ← mul_add, ← map_add, dir_add, dir_add, ← mul_add, hc, map_mul,
    conj_ofReal, ← mul_assoc, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, mul_comm]

private theorem pair_one (z : ℂ) (i : Fin 5) :
    (z * conj (dir (i + 1))).re + (z * conj (dir (i + 4))).re =
      (φ - 1) * (z * conj (dir i)).re := by
  apply component_pair
  rw [ofReal_sub, ofReal_one, show dir 1 = zeta by simp [dir]]
  exact zeta_add_zeta_pow_four

private theorem pair_two (z : ℂ) (i : Fin 5) :
    (z * conj (dir (i + 2))).re + (z * conj (dir (i + 3))).re =
      -φ * (z * conj (dir i)).re := by
  apply component_pair
  rw [ofReal_neg]
  exact zeta_sq_add_zeta_cube

private theorem gridHeight_triples (u x : ℂ) (i : Fin 5) :
    let A := gridHeight u x i
    let B := gridHeight u x (i + 1) + gridHeight u x (i + 4)
    let C := gridHeight u x (i + 2) + gridHeight u x (i + 3)
    let D := 2 * (u * conj (dir (i + i))).re
    D = -B - 3 * A + (2 * B + A) * φ ∧ D = C - 2 * A - (2 * C + A) * φ := by
  have h₁ := pair_two u (i + i)
  have h₂ := pair_one u (i + i)
  have h (j : Fin 5) : i + j + (i + j) = i + i + (j + j) := by abel
  have hb : gridHeight u x (i + 1) + gridHeight u x (i + 4) =
      (φ - 1) * (x * conj (dir i)).re + 2 / 5 * φ * (u * conj (dir (i + i))).re := by
    unfold gridHeight
    rw [h 1, h 4, show (1 + 1 : Fin 5) = 2 by rfl, show (4 + 4 : Fin 5) = 3 by rfl]
    linear_combination pair_one x i - 2 / 5 * h₁
  have hc : gridHeight u x (i + 2) + gridHeight u x (i + 3) =
      -φ * (x * conj (dir i)).re - 2 / 5 * (φ - 1) * (u * conj (dir (i + i))).re := by
    unfold gridHeight
    rw [h 2, h 3, show (2 + 2 : Fin 5) = 4 by rfl, show (3 + 3 : Fin 5) = 1 by rfl]
    linear_combination pair_two x i - 2 / 5 * h₂
  dsimp only
  rw [hb, hc, gridHeight]
  constructor <;> linear_combination
    -(2 * (x * conj (dir i)).re + 4 / 5 * (u * conj (dir (i + i))).re) * Real.goldenRatio_sq

/-- At a generic shift no point lies on lines from three different families. -/
theorem GenericShift.no_three_gridLines {u : ℂ} (hu : GenericShift u) (x : ℂ)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ∃ m : ℤ, gridHeight u x i = m) (hj : ∃ m : ℤ, gridHeight u x j = m)
    (hk : ∃ m : ℤ, gridHeight u x k = m) : False := by
  have hc : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      ∃ l : Fin 5, l ∈ ({i, j, k} : Finset _) ∧
        ((l + 1 ∈ ({i, j, k} : Finset _) ∧ l + 4 ∈ ({i, j, k} : Finset _)) ∨
         (l + 2 ∈ ({i, j, k} : Finset _) ∧ l + 3 ∈ ({i, j, k} : Finset _))) := by decide
  obtain ⟨l, hl, hs⟩ := hc i j k hij hik hjk
  have ht {m : Fin 5} (hm : m ∈ ({i, j, k} : Finset _)) :
      ∃ n : ℤ, gridHeight u x m = n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> assumption
  have hn (p q : ℤ) : 2 * (u * conj (dir (l + l))).re ≠ p + q * φ := by
    simpa [internal, Lattice.mode] using hu 0 (l + l) p q
  obtain ⟨a, ha⟩ := ht hl
  obtain ⟨h₁, h₂⟩ := gridHeight_triples u x l
  rcases hs with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · obtain ⟨b, hb⟩ := ht hb
    obtain ⟨c, hc⟩ := ht hc
    apply hn (-(b + c) - 3 * a) (2 * (b + c) + a)
    rw [ha, hb, hc] at h₁
    push_cast
    exact h₁
  · obtain ⟨b, hb⟩ := ht hb
    obtain ⟨c, hc⟩ := ht hc
    apply hn (b + c - 2 * a) (-(2 * (b + c) + a))
    rw [ha, hb, hc] at h₂
    push_cast
    linear_combination h₂

end TDCSG.Five.Label

end
