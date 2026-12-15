/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionGraphSupport

/-!
# From a distinguishing graph to a nonlifting support

The original components, restricted to the nonzero coefficients,
satisfy the hypotheses of the paired-minor bounds.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TorsionGraph

open Fintype Tetrahedron Tetrahedron.Colour DoublingMinor

universe u

variable {V : Type u} {E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (g : E → Colour × V × V) (H : Type*) [Fintype H] [Nonempty H] {p : ℕ}

open Classical in
/-- A distinguishing contraction gives a nonempty supported obstruction
on the actual components, with total forest cost at most the entry count. -/
theorem support [NeZero p]
    (h : contraction g (projection (ZMod (p ^ 2)) H) ≠
      contraction g (projection (ZMod p × ZMod p) H)) :
    ∃ (s : Finset V) (y : s → ℤ), Nonempty s ∧ (∀ i, ¬(p : ℤ) ∣ y i) ∧
      Obstruction (restrict s (part g row)) (restrict s (part g column))
        (restrict s (part g difference)) p y ∧
      3 * s.card ≤ card E + Nat.card (Active s (part g row)) +
        Nat.card (Active s (part g column)) + Nat.card (Active s (part g difference)) := by
  classical
  obtain ⟨z, hz⟩ := obstruction _ _ _ p (mt (contraction_iff g H p).mpr h)
  let s := Finset.univ.filter fun i => ¬(p : ℤ) ∣ z i
  have hs (i) : i ∈ s ↔ ¬(p : ℤ) ∣ z i := by simp [s]
  refine ⟨s, fun i => z i.val, ?_, fun i => (hs _).mp i.property,
    restrict_obstruction s _ _ _ hs hz, budget s g⟩
  by_contra he
  refine hz.noLift ⟨0, fun i => ?_, ?_, ?_, ?_⟩
  all_goals try (funext j; simp [block])
  simpa using not_not.mp (fun hi => he ⟨⟨i, (hs i).mpr hi⟩⟩ : ¬¬(p : ℤ) ∣ z i)

/-- Apply any bound for nonlifting supports with the largest partition last. -/
theorem transfer [NeZero p] {P : Prop}
    (h : contraction g (projection (ZMod (p ^ 2)) H) ≠
      contraction g (projection (ZMod p × ZMod p) H))
    (bound : ∀ {ι α β γ : Type u} [Fintype ι] [Nonempty ι] [Fintype α] [Fintype β] [Fintype γ]
      [DecidableEq α] [DecidableEq β] [DecidableEq γ] (a : ι → α) (b : ι → β) (c : ι → γ)
      (y : ι → ℤ), Obstruction a b c p y → (∀ i, ¬(p : ℤ) ∣ y i) →
      Function.Surjective a → Function.Surjective b → Function.Surjective c →
      card α ≤ card γ → card β ≤ card γ → card ι ≤ card V →
      3 * card ι ≤ card E + card α + card β + card γ → P) : P := by
  classical
  obtain ⟨s, y, hs, hy, ho, he⟩ := support g H h
  have ha := onto s (part g row)
  have hb := onto s (part g column)
  have hc := onto s (part g difference)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_coe] at he
  have hs' : card s ≤ card V := by rw [Fintype.card_coe]; exact Finset.card_le_univ _
  by_cases h₁ : card (Active s (part g row)) ≤ card (Active s (part g difference))
  · by_cases h₂ : card (Active s (part g column)) ≤ card (Active s (part g difference))
    · exact bound _ _ _ y ho hy ha hb hc h₁ h₂ hs' he
    refine bound _ _ _ y ?_ hy ha hc hb (by omega) (by omega) hs' (by omega)
    refine ⟨ho.first, ho.third, ho.second, ?_⟩
    rintro ⟨z, hz, h₁, h₂, h₃⟩
    exact ho.noLift ⟨z, hz, h₁, h₃, h₂⟩
  by_cases h₂ : card (Active s (part g column)) ≤ card (Active s (part g row))
  · refine bound _ _ _ y ?_ hy hc hb ha (by omega) h₂ hs' (by omega)
    refine ⟨ho.third, ho.second, ho.first, ?_⟩
    rintro ⟨z, hz, h₁, h₂, h₃⟩
    exact ho.noLift ⟨z, hz, h₃, h₂, h₁⟩
  refine bound _ _ _ y ?_ hy ha hc hb (by omega) (by omega) hs' (by omega)
  refine ⟨ho.first, ho.third, ho.second, ?_⟩
  rintro ⟨z, hz, h₁, h₂, h₃⟩
  exact ho.noLift ⟨z, hz, h₁, h₃, h₂⟩

/-- Any distinguishing graph requires a sufficiently large mixed minor. -/
theorem cost [NeZero p] (hp : p.Prime)
    (h : contraction g (projection (ZMod (p ^ 2)) H) ≠
      contraction g (projection (ZMod p × ZMod p) H)) :
    ∃ r, p ≤ Nat.choose r (r / 2) ∧ 3 * r ≤ card E ∧ 3 * r + 2 ≤ 2 * card V := by
  apply transfer g H h
  intro ι α β γ _ _ _ _ _ _ _ _ a b c y ho _ _ _ hc h₁ h₂ hs he
  obtain ⟨r, hr, he', hv⟩ := DoublingMinor.cost a b c ho hp hc h₁ h₂
  exact ⟨r, hr, by omega, by omega⟩

/-- A logarithmic lower bound in the prime. -/
theorem cost_pow [NeZero p] (hp : p.Prime)
    (h : contraction g (projection (ZMod (p ^ 2)) H) ≠
      contraction g (projection (ZMod p × ZMod p) H)) : p ≤ 2 ^ (card E / 3) := by
  obtain ⟨r, hr, he, _⟩ := cost g H hp h
  exact hr.trans ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- At order forty-nine the graph lower bound is sixteen. -/
theorem sixteen (h : contraction g (projection (ZMod 49) H) ≠
    contraction g (projection (ZMod 7 × ZMod 7) H)) : 16 ≤ card E := by
  apply transfer g H (p := 7) h
  intro ι α β γ _ _ _ _ _ _ _ _ a b c y ho hy ha hb hc h₁ h₂ hs' he
  have := DoublingMinor.sixteen a b c ho hy ha hb hc h₁ h₂
  omega

/-- Three doublings attain the lower bound. -/
theorem sharp :
    card (DoublingTensor.Edge 2) = 16 ∧
    contraction (DoublingTensor.edge (DoublingTensor.doubling 2)) (projection (ZMod 49) H) = 7 ∧
    contraction (DoublingTensor.edge (DoublingTensor.doubling 2))
      (projection (ZMod 7 × ZMod 7) H) = 49 := by
  rw [chain, chain, DoublingTensor.seven_eq, DoublingTensor.seven_eq]
  exact ⟨(DoublingTensor.sizes 2).2, TorsionCost.seven_separation H⟩

end TDCSG.Physics.TorsionGraph
