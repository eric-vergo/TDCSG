/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SwitchCodeBasic

/-! # Counting rank-one forms using diagonal relations -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

variable {R : Type} [Fintype R]

/-- A diagonal weight in the kernel of compression by a family of rows. -/
def Relation (A : R → Fin k → ℂ) (d : R → ℂ) : Prop :=
  ∀ i j, ∑ r, conj (A r i) * d r * A r j = 0

private theorem simultaneous (A : R → Fin k → ℂ) (s : Finset R)
    (hs : ∀ r ∈ s, ∃ d, Relation A d ∧ d r ≠ 0) :
    ∃ d, Relation A d ∧ ∀ r ∈ s, d r ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp [Relation], by simp⟩
  | @insert r s _ ih =>
    obtain ⟨u, hu, hu'⟩ := hs r (by simp)
    obtain ⟨v, hv, hv'⟩ := ih fun l hl ↦ hs _ (Finset.mem_insert_of_mem hl)
    obtain ⟨a, ha⟩ := ((insert r s).image (fun l ↦ -v l / u l)).exists_notMem
    refine ⟨fun l ↦ v l + a * u l, ?_, ?_⟩
    · intro i j
      have hw (l : R) : conj (A l i) * (v l + a * u l) * A l j =
          conj (A l i) * v l * A l j + a * (conj (A l i) * u l * A l j) := by ring
      simp_rw [hw, Finset.sum_add_distrib, ← Finset.mul_sum, hu i j, hv i j]
      simp
    · intro l hl he
      by_cases hn : u l = 0
      · have hls : l ∈ s := (Finset.mem_insert.mp hl).resolve_left (by rintro rfl; contradiction)
        exact hv' l hls (by simpa [hn] using he)
      apply ha
      exact Finset.mem_image.mpr ⟨l, hl,
        ((eq_div_iff hn).mpr (eq_neg_of_add_eq_zero_right he)).symm⟩

/-- Every row costs at least two. Rows costing less than four must participate
in some linear relation among the forms. The total cost bounds four times the
dimension. -/
theorem rank_budget (A : R → Fin k → ℂ) (p : R → ℂ) (q : R → ℕ)
    (hp : ∀ i j, ∑ r, conj (A r i) * p r * A r j = if i = j then 1 else 0)
    (hq : ∀ r, 2 ≤ q r)
    (hr : ∀ r, q r < 4 → ∃ d, Relation A d ∧ d r ≠ 0) :
    4 * k ≤ ∑ r, q r := by
  classical
  obtain ⟨d, hd, hh⟩ := simultaneous A (Finset.univ.filter fun r ↦ q r < 4)
    (fun r h ↦ hr r (Finset.mem_filter.mp h).2)
  let M : Matrix R (Fin k) ℂ := Matrix.of A
  have hM : M.conjTranspose * Matrix.diagonal p * M = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simpa only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, M,
      Matrix.of_apply, Matrix.one_apply, starRingEnd_apply] using hp i j
  have hD : M.conjTranspose * Matrix.diagonal d * M = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    simpa only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, M,
      Matrix.of_apply, Matrix.zero_apply, starRingEnd_apply] using hd i j
  have hm := Matrix.rank_mul_le_right (M.conjTranspose * Matrix.diagonal p) M
  rw [hM, Matrix.rank_one, Fintype.card_fin] at hm
  have hn := (Matrix.rank_mul_le_left (M.conjTranspose * Matrix.diagonal p) M).trans
    (Matrix.rank_mul_le_left _ _)
  rw [hM, Matrix.rank_one, Fintype.card_fin] at hn
  have hl := Matrix.rank_mul_ge M.conjTranspose (Matrix.diagonal d)
  rw [Matrix.rank_diagonal, Fintype.card_subtype,
    Finset.card_filter] at hl
  have hu := Matrix.rank_add_rank_le_card_of_mul_eq_zero hD
  have hb (r : R) : 4 ≤ q r + 2 * (if d r ≠ 0 then 1 else 0) := by
    split
    · have := hq r
      omega
    · by_contra! h
      exact (hh r (by simp; omega)) (by exact not_not.mp ‹¬d r ≠ 0›)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun r _ ↦ hb r
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hs
  omega

end TDCSG.Tiling.SwitchCode
