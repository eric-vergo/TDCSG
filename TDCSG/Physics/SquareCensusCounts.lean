/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadout
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Ordered strings and exact occupancy counts

The coefficient of a monomial in the power of a sum counts the strings
with that occupancy. Keeping an arbitrary weight allows tests on the
support as well as the residues.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift Finset

namespace TDCSG.Physics.ActionReadout.Square.Census

abbrev Counts := Site → ℕ

variable {k : ℕ}

/-- Number of slots occupied by each site. -/
def occ (y : Slots k) (s : Site) := #{i | y i = s}

theorem sum_occ (y : Slots k) : ∑ s, occ y s = k := by
  simpa [occ] using sum_card_fiberwise_eq_card_filter univ univ y

theorem occ_ne_zero (y : Slots k) (s : Site) : occ y s ≠ 0 ↔ ∃ i, y i = s := by
  simp [occ]

/-- Freeness for the literal square action, including empty and short strings. -/
theorem free_iff (y : Slots k) : Free y ↔ 3 ≤ #{s | occ y s ≠ 0} := by
  let S : Finset Site := {s | occ y s ≠ 0}
  have hs (s : Site) : s ∈ S ↔ ∃ i, y i = s := by simp [S, occ_ne_zero]
  constructor
  · intro h
    have hi : Function.Injective (fun (p : Planar) (s : S) ↦ perm (lift p) s.val) := by
      intro p q he
      exact h (funext fun i ↦ congrFun he ⟨y i, (hs _).mpr ⟨i, rfl⟩⟩)
    have hc := Fintype.card_le_of_injective _ hi
    rw [card_planar, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hc
    by_contra! he
    exact absurd (hc.trans (Nat.pow_le_pow_right (by decide : 0 < 6)
      (show S.card ≤ 2 from Nat.le_of_lt_succ he))) (by decide)
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 3) ≤ Fintype.card S by simpa only [Fintype.card_fin,
        Fintype.card_coe] using h)
    choose j hj using fun i ↦ (hs _).mp (e i).property
    apply free_of_three j
    intro i l he
    exact e.injective (Subtype.ext ((hj i).symm.trans (he.trans (hj l))))

private def unit (s : Site) : Counts := fun t ↦ if s = t then 1 else 0

/-- Each specified occupancy of total size k occurs with its multinomial multiplicity. -/
theorem card_occ (n : Counts) (hn : ∑ s, n s = k) :
    #{y : Slots k | occ y = n} = Nat.multinomial univ n := by
  let X := AddMonoidAlgebra.of ℕ Counts
  let f := fun s ↦ X (Multiplicative.ofAdd (unit s))
  have h (y : Slots k) : (∏ i, f (y i)) = X (Multiplicative.ofAdd (occ y)) := by
    unfold f
    rw [← map_prod]
    apply congrArg X
    apply Multiplicative.toAdd.injective
    ext s
    simp [unit, occ]
  have g (p : Counts) : (∏ s, f s ^ p s) = X (Multiplicative.ofAdd p) := by
    simp only [f, ← map_pow, ← map_prod]
    apply congrArg X
    apply Multiplicative.toAdd.injective
    ext s
    simp [unit]
  have he : (∑ y : Slots k, ∏ i, f (y i)) =
      ∑ p ∈ piAntidiag univ k, (Nat.multinomial univ p : AddMonoidAlgebra ℕ Counts) *
        (∏ s, f s ^ p s) := by
    rw [← sum_pow_eq_sum_piAntidiag]
    simpa using (Fintype.prod_sum fun (_ : Fin k) s ↦ f s).symm
  have he' := congrArg (fun z ↦ z.coeff n) he
  have hm : n ∈ piAntidiag univ k := mem_piAntidiag.mpr ⟨hn, fun _ _ ↦ mem_univ _⟩
  simp only [h, g, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_natCast_mul, X, AddMonoidAlgebra.of_apply,
    AddMonoidAlgebra.coeff_single, toAdd_ofAdd, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq', hm, ite_true, Nat.cast_id] at he'
  rw [card_filter]
  exact he'

/-- Sum any occupancy statistic over all ordered strings. -/
theorem sum_occ_eq (k : ℕ) (w : Counts → ℕ) :
    ∑ y : Slots k, w (occ y) =
      ∑ p ∈ piAntidiag univ k, Nat.multinomial univ p * w p := by
  have hm (y : Slots k) (_ : y ∈ univ) : occ y ∈ piAntidiag univ k :=
    mem_piAntidiag.mpr ⟨sum_occ y, fun _ _ ↦ mem_univ _⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [sum_eq_card_nsmul (b := w p) (fun _ hy ↦ congrArg w (mem_filter.mp hy).2),
    card_occ _ (mem_piAntidiag.mp hp).1, smul_eq_mul]

end TDCSG.Physics.ActionReadout.Square.Census
