/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.FixedEdgeCertificate

/-!
# Exact signed gaps for every repeated edge

Only the six relabellings of the original colouring contribute to the
doubling graph. The extra factor pairs its weight with the weight of
the sixfold colour. Summing over all six permutations distinguishes
squares from products of distinct weights.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.FixedEdge

open Fintype TorsionGraph TorsionSigned Tetrahedron.Colour DoublingTensor
open Tetrahedron (Colour projection)

variable (H : Type*) [Fintype H] [Nonempty H]

theorem original_coeff : coeff wiring H original = 42 := by
  change TorsionGraph.contraction (edge (doubling 2)) (projection (ZMod 7 × ZMod 7) H) -
    TorsionGraph.contraction (edge (doubling 2)) (projection (ZMod 49) H) = _
  rw [(sharp H).2.1, (sharp H).2.2]
  norm_num

open Classical in
/-- Exactly the permutations of the doubling colouring have a gap. -/
theorem coeff_eq (t : Edge 2 → Colour) :
    coeff wiring H t = if ∃ σ : Equiv.Perm Colour, t = σ ∘ original then 42 else 0 := by
  split
  · next h =>
      obtain ⟨σ, rfl⟩ := h
      rw [coeff_perm, original_coeff]
  next h => exact Classical.byContradiction fun hn => h (rigidity hn)

/-- Sum over the six contributing colourings using the local permutation index. -/
theorem sum_coeff (f : (Edge 2 → Colour) → ℚ) :
    ∑ t, f t * coeff wiring H t = (∑ i, f (perm i ∘ original)) * 42 := by
  let p (i : Fin 6) := perm i ∘ original
  have hp : Function.Injective p := by
    intro i j h
    apply perm_bijective.injective
    apply Equiv.ext
    intro k
    cases k
    · exact congrFun h (.inr (0, 0))
    · exact congrFun h (.inr (1, 0))
    exact congrFun h (.inr (3, 0))
  rw [Finset.sum_mul]
  symm
  apply Fintype.sum_of_injective p hp
  · intro t ht
    apply mul_eq_zero_of_right
    by_contra hn
    obtain ⟨σ, rfl⟩ := rigidity hn
    obtain ⟨i, rfl⟩ := perm_surjective σ
    exact ht ⟨i, rfl⟩
  intro i
  unfold p
  rw [coeff_perm, original_coeff]

/-- The all-ones coefficient sums six gaps of 42 each. -/
theorem ones : gap wiring H 1 = 252 := by
  rw [all_ones]
  have h := sum_coeff H (fun _ => 1)
  norm_num at h
  exact h

/-- The six column edges and the other two classes of five edges. -/
theorem original_count (k : Colour) : count original k = if k = column then 6 else 5 := by
  revert k
  decide +kernel

/-- Exact signed excess at every position, independent of the replica count. -/
theorem excess_eq (j : Edge 2) :
    excess wiring H j = if original j = column then 504 else -252 := by
  have he (i : Fin 6) : count (perm i ∘ original) ((perm i ∘ original) j) =
      count original (original j) := by simp [count]
  rw [excess, sum_coeff]
  simp_rw [he, original_count]
  split <;> norm_num

variable (w : Colour → ℚ)

/-- Exact sixteen-entry polynomial for arbitrary signed weights. -/
theorem gap_eq : gap wiring H w = 84 * triple w ^ 5 * total w := by
  rw [factor _ _ _ (sharp H).1, ones]
  ring

private theorem product (σ : Equiv.Perm Colour) :
    ∏ e, w ((σ ∘ original) e) = triple w ^ 5 * w (σ column) := by
  have hu : (Finset.univ : Finset Colour) = {row, column, difference} := rfl
  have hw : ∏ k, w k = triple w := by simp [hu, triple, mul_assoc]
  have he (k : Colour) : (∏ e with original e = k, w ((σ ∘ original) e)) =
      w (σ k) ^ count original k := by
    unfold count
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun _ hh => congrArg (w ∘ σ) (Finset.mem_filter.mp hh).2
  rw [← Finset.prod_fiberwise Finset.univ original, ← hw, ← Equiv.prod_comp σ w]
  simp_rw [he, original_count]
  simp [hu]
  ring

/-- The elementary symmetric polynomial of degree two in the weights. -/
def pairs := w row * w column + w column * w difference + w difference * w row

private theorem pair_sum (k : Colour) :
    ∑ i, w (perm i column) * w (perm i k) =
      2 * if k = column then energy w else pairs w := by
  have hs : Equiv.swap row column difference = difference := rfl
  cases k <;> simp [Fin.sum_univ_succ, perm, swap, turn, energy, pairs, hs] <;> ring

/-- Repeating a column edge gives the sum of squares. Repeating any other
edge gives the sum of the three pairwise products. -/
theorem double_eq (j : Edge 2) :
    gap (double wiring j) H w =
      4116 * triple w ^ 5 * (if original j = column then energy w else pairs w) := by
  rw [double_gap _ _ _ _ (sharp H).1, marked, sum_coeff]
  simp_rw [product, Function.comp_apply, mul_assoc, ← Finset.mul_sum, pair_sum]
  ring

/-- At zero total the two factors have opposite signs and ratio two. -/
theorem double_zero (j : Edge 2) (hz : total w = 0) :
    gap (double wiring j) H w =
      (if original j = column then 4116 else -2058) * triple w ^ 5 * energy w := by
  rw [fixed_factor _ _ _ (sharp H).1 hz, excess_eq]
  split <;> ring

private theorem energy_ne (hw : triple w ≠ 0) : energy w ≠ 0 := by
  have hr : w row ≠ 0 := fun h => hw (by simp [triple, h])
  unfold energy
  positivity

/-- Any repeated edge attains the seventeen-factor minimum at zero total. -/
theorem any_edge (j : Edge 2) (hz : total w = 0) :
    gap (double wiring j) H w ≠ 0 ↔ triple w ≠ 0 := by
  rw [double_zero H w j hz]
  have h : (if original j = column then (4116 : ℚ) else -2058) ≠ 0 := by split <;> norm_num
  exact ⟨fun hn he => hn (by simp [he]), fun hw =>
    mul_ne_zero (mul_ne_zero h (pow_ne_zero _ hw)) (energy_ne w hw)⟩

/-- A single choice of column edge detects every nonzero-product triple
with no test on its total. -/
theorem column_edge {j : Edge 2} (hj : original j = column) :
    gap (double wiring j) H w ≠ 0 ↔ triple w ≠ 0 := by
  rw [double_eq, ite_eq_left hj]
  exact ⟨fun hn he => hn (by simp [he]), fun hw =>
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hw)) (energy_ne w hw)⟩

/-- At a noncolumn edge the pairwise products must also have nonzero sum. -/
theorem noncolumn_edge {j : Edge 2} (hj : original j ≠ column) :
    gap (double wiring j) H w ≠ 0 ↔ triple w ≠ 0 ∧ pairs w ≠ 0 := by
  rw [double_eq, ite_eq_right hj]
  simp

/-- The six column edges are exactly the universal choices. The other ten
all fail on the same nonzero-product triple (2,2,−1). -/
theorem universal_iff (j : Edge 2) :
    (∀ z, triple z ≠ 0 → gap (double wiring j) H z ≠ 0) ↔ original j = column := by
  refine ⟨fun h => ?_, fun hj z => (column_edge H z hj).mpr⟩
  by_contra hj
  let z : Colour → ℚ := fun k => if k = difference then -1 else 2
  have hp := ((noncolumn_edge H z hj).mp (h z (by norm_num [triple, z]))).2
  exact hp (by norm_num [pairs, z])

end TDCSG.Physics.FixedEdge
