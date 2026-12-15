/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PairedLossExamples
public import TDCSG.Physics.SingleSwapRecovery
import Mathlib.Tactic

/-! # Undoing only the final swap in the 27-row model -/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.SingleSwap

open PairedLoss

/-- Retain the reflection on every row except the final pair. -/
def unswap (x : Fin 27) : Fin 27 :=
  if 25 ≤ x.val then x else Examples.reflect x

/-- Pack the unswapped index on the true route. The false route keeps its index. -/
def kept (r : Bool) (x : Fin 27) : Fin 27 :=
  if r then unswap x else x

/-- The packing change is one transposition of receiver labels on the true route. -/
theorem kept_eq_swap (r : Bool) (x : Fin 27) :
    kept r x = if r then Equiv.swap (25 : Fin 27) 26 (Examples.kept r x)
      else Examples.kept r x :=
  (by decide : ∀ b i, kept b i =
    if b then Equiv.swap (25 : Fin 27) 26 (Examples.kept b i) else Examples.kept b i) r x

theorem unswap_involutive : Function.Involutive unswap := by
  intro x
  exact (by decide : ∀ i : Fin 27, unswap (unswap i) = i) x

private theorem transpose (x : Fin 27) : Examples.lost true (unswap x) = Examples.lost false x :=
  (by decide : ∀ i : Fin 27, Examples.lost true (unswap i) = Examples.lost false i) x

private def owner (x : Fin 27) : Option (Fin 10) :=
  if h : 9 ≤ x.val ∧ x.val < 17 then some ⟨x.val - 9, by omega⟩
  else if h : 17 ≤ x.val ∧ x.val < 25 then some ⟨x.val - 17, by omega⟩
  else if x.val = 0 ∨ x.val = 8 ∨ x.val = 25 then some 8
  else if x.val = 1 ∨ x.val = 7 ∨ x.val = 26 then some 9 else none

private def quarters (x : Fin 27) : ℕ :=
  if x.val < 9 then 1 else 2

/-- Eight off-diagonal pairs and two weighted three-row columns attain ten
with the original first-cell reflection intact. -/
theorem exact_ten (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) :
    ∃ A : Matrix (Fin 27) (Fin 10) ℂ, Aᴴ * A = 1 ∧
      ∃ decode : Bool ⊕ Fin 27 → Matrix (Fin 10) (Fin 27) ℂ,
        (∑ d, (decode d)ᴴ * decode d = 1) ∧
          CrossCell.Exact Examples.lost kept a (fun _ : Unit ↦ A) decode := by
  apply exact_of_rational_mass_rows Examples.lost kept (Function.Embedding.refl _) Examples.lost
    (Function.Embedding.refl _) (fun _ _ ↦ rfl) unswap unswap_involutive transpose
    unswap_involutive Function.injective_id owner (by decide) (fun x ↦ quarters x / (4 : ℚ))
    (fun x ↦ by positivity) _ _ a ha
  · intro x
    rw [(by decide : ∀ y : Fin 27, quarters (unswap y) = quarters y) x]
  · intro b i
    have h := (by decide : ∀ (c : Bool) (j : Fin 10),
      (∑ x ∈ Finset.univ.filter (fun x ↦ Examples.lost false x = c ∧ owner x = some j),
        quarters x) = 2) b i
    rw [← Finset.sum_div, ← Nat.cast_sum, h]
    norm_num

variable {I P D : Type*} [Fintype I] [Fintype P] [Fintype D] [DecidableEq I]

/-- No exact circuit on the control exceeds dimension ten. -/
theorem card_le_ten (a : Bool → ℂ) (ha : ∀ b, a b ≠ 0)
    (encode : P → Matrix (Fin 27) I ℂ) (decode : D → Matrix I (Fin 27) ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1)
    (exact : CrossCell.Exact Examples.lost kept a encode decode) : Fintype.card I ≤ 10 := by
  by_contra! hK
  have hsplit (r : Bool) : Function.Injective fun x ↦ (Examples.lost r x, kept r x) := by
    intro x y h
    have hkeep := congrArg Prod.snd h
    cases r
    · exact hkeep
    · exact unswap_involutive.injective hkeep
  have hcore : core Examples.lost 10 2 = ∅ := by decide
  have hs := supported_core Examples.lost kept a ha hsplit encode decode complete exact hK 2
  have h := card_le_of_supported Examples.lost kept a encode decode exact _ hs
  simp [hcore] at h
  omega

/-- Logical dimensions obtained with an isometry and a complete decoder
for the fixed loss table and the given hidden-route packing. -/
def recoverableDimensions (pack : Bool → Fin 27 → Fin 27) (a : Bool → ℂ) : Set ℕ :=
  {k | ∃ A : Matrix (Fin 27) (Fin k) ℂ, Aᴴ * A = 1 ∧
    ∃ decode : Bool ⊕ Fin 27 → Matrix (Fin k) (Fin 27) ℂ,
      (∑ d, (decode d)ᴴ * decode d = 1) ∧
        CrossCell.Exact Examples.lost pack a (fun _ : Unit ↦ A) decode}

/-- Exchanging just the final pair lowers the maximum exact logical
dimension from ten to nine for every normalized, nonzero route pair. -/
theorem sharp_dimensions (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (nonzero : ∀ r, a r ≠ 0) :
    IsGreatest (recoverableDimensions kept a) 10 ∧
      IsGreatest (recoverableDimensions Examples.kept a) 9 := by
  constructor
  · refine ⟨exact_ten a ha, ?_⟩
    rintro k ⟨A, _, decode, complete, exact⟩
    simpa using card_le_ten a nonzero (fun _ : Unit ↦ A) decode complete exact
  · refine ⟨Examples.exact_nine a ha, ?_⟩
    rintro k ⟨A, _, decode, complete, exact⟩
    simpa using Examples.card_le_nine a nonzero (fun _ : Unit ↦ A) decode complete exact

end TDCSG.Physics.SingleSwap
