/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.FixedEdgeSupport
public import TDCSG.Physics.FixedEdgeColour
import Mathlib.Tactic.FinCases

/-!
# The local colourings of the doubling graph

Each output and each noncentral anchor has degree three. Its incident
colours determine the nearby stars and the entries to the next diagonal.
Normalize the first triangle, leaving two independent permutations.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.FixedEdge

open TorsionGraph TorsionSigned Tetrahedron.Colour DoublingTensor
open Tetrahedron (Colour)

/-- Assign a permutation to each of the three doubling steps. -/
def frame (b c : Fin 6) : Fin 3 → Equiv.Perm Colour
  | 0 => Equiv.refl _
  | 1 => perm b
  | 2 => perm c

/-- The triangle that determines an edge colour. -/
def step : Edge 2 → Fin 3
  | .inl (0, i) => i.succ
  | .inl (1, 0) => 0
  | .inl (1, 1) => 2
  | .inr (_, i) => i

/-- The 36 candidates with the first triangle fixed. -/
def pattern (b c : Fin 6) (e : Edge 2) : Colour := frame b c (step e) (original e)

theorem pattern_zero : pattern 0 0 = original := by
  funext e
  unfold pattern
  generalize step e = i
  fin_cases i <;> rfl

private abbrev X (i : Fin 3) : Edge 2 := .inr (0, i)
private abbrev Y (i : Fin 3) : Edge 2 := .inr (1, i)
private abbrev W (i : Fin 3) : Edge 2 := .inr (2, i)
private abbrev Z (i : Fin 3) : Edge 2 := .inr (3, i)

private theorem third (x y z w : Colour)
    (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) (h₄ : x ≠ w) (h₅ : w ≠ z) : w = y := by
  revert x y z w
  decide

private theorem all_three (x y z : Colour) (h : ∀ k, x = k ∨ y = k ∨ z = k) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  revert x y z
  decide

variable {H : Type*} [Fintype H] [Nonempty H] {t : Edge 2 → Colour}
  (ht : coeff wiring H t ≠ 0)

include ht

private theorem degree_three (v : Vertex 2) (x y z : Edge 2)
    (hv : ∀ e, (wiring e).1 = v ∨ (wiring e).2 = v → e = x ∨ e = y ∨ e = z) :
    t x ≠ t y ∧ t x ≠ t z ∧ t y ≠ t z := by
  apply all_three
  intro k
  obtain ⟨e, he, rfl⟩ := incident (sizes 2).1 ht v k
  rcases hv e he with rfl | rfl | rfl <;> simp

private theorem local_colours (i : Fin 3) :
    t (X i) ≠ t (Y i) ∧ t (X i) ≠ t (Z i) ∧ t (Y i) ≠ t (Z i) ∧ t (W i) = t (Y i) := by
  have hd := degree_three ht (2, i) (X i) (W i) (Z i) (by revert i; decide)
  have hr := triangle (sizes 2).1 ht (i := (0, i)) (j := (1, i)) (k := (2, i))
    (x := X i) (y := Y i) (z := Z i) (by simp) (by simp) rfl (.inl rfl) rfl hd.2.1
  exact ⟨hr.1, hd.2.1, hr.2, third _ _ _ _ hr.1 hd.2.1 hr.2 hd.1 hd.2.2⟩

private theorem anchors (i : Fin 2) : t (.inl (0, i)) = t (X i.succ) := by
  have hd := degree_three ht (1, i.succ) (Y i.succ) (.inl (0, i)) (Z i.succ)
    (by revert i; decide)
  obtain ⟨h₁, h₂, h₃, _⟩ := local_colours ht i.succ
  exact third _ _ _ _ h₁.symm h₃ h₂ hd.1 hd.2.2

private theorem diagonals :
    t (.inl (1, 0)) = t (Z 0) ∧ t (.inl (1, 1)) = t (Z 2) := by
  have aux (i : Fin 3) (e : Edge 2)
      (he : wiring e = ((0, i), (0, DoublingTensor.next i)) ∨
        wiring e = ((0, DoublingTensor.next i), (0, i))) : t e = t (Z i) := by
    obtain ⟨h₁, h₂, h₃, hw⟩ := local_colours ht i
    have hr := triangle (sizes 2).1 ht (i := (0, i)) (j := (0, DoublingTensor.next i))
      (k := (2, i)) (x := X i) (y := e) (z := W i) (by simp) (by simp)
      rfl he rfl (by rw [hw]; exact h₁)
    rw [hw] at hr
    exact third _ _ _ _ h₂ h₁ h₃.symm hr.1 hr.2
  exact ⟨aux 0 _ (.inl rfl), aux 2 _ (.inr rfl)⟩

private theorem normalized (h₁ : t (X 0) = row) (h₂ : t (Y 0) = column)
    (h₃ : t (Z 0) = difference) : ∃ b c, t = pattern b c := by
  have aux (i : Fin 3) : ∃ b, perm b row = t (X i) ∧ perm b column = t (Y i) ∧
      perm b difference = t (Z i) := by
    obtain ⟨hx, hy, hz, _⟩ := local_colours ht i
    exact perm_complete _ _ _ hx hy hz
  obtain ⟨b, hb⟩ := aux 1
  obtain ⟨c, hc⟩ := aux 2
  have h (i : Fin 3) : frame b c i row = t (X i) ∧ frame b c i column = t (Y i) ∧
      frame b c i difference = t (Z i) := by
    fin_cases i
    · exact ⟨h₁.symm, h₂.symm, h₃.symm⟩
    · exact hb
    exact hc
  refine ⟨b, c, funext fun e => ?_⟩
  match e with
  | .inl (0, i) => exact (anchors ht i).trans (h _).1.symm
  | .inl (1, 0) => exact (diagonals ht).1.trans (h 0).2.2.symm
  | .inl (1, 1) => exact (diagonals ht).2.trans (h 2).2.2.symm
  | .inr (0, i) => exact (h i).1.symm
  | .inr (1, i) => exact (h i).2.1.symm
  | .inr (2, i) => exact (local_colours ht i).2.2.2.trans (h i).2.1.symm
  | .inr (3, i) => exact (h i).2.2.symm

/-- A nonzero coefficient leaves only 36 possibilities up to permutation. -/
theorem candidates : ∃ (σ : Equiv.Perm Colour) (b c : Fin 6), t = σ ∘ pattern b c := by
  obtain ⟨h₁, h₂, h₃, _⟩ := local_colours ht 0
  obtain ⟨a, ha, hb, hc⟩ := perm_complete _ _ _ h₁ h₂ h₃
  have hn : coeff wiring H ((perm a).symm ∘ t) ≠ 0 := by rw [coeff_perm]; exact ht
  obtain ⟨b, c, he⟩ := normalized hn (by simp [← ha]) (by simp [← hb]) (by simp [← hc])
  exact ⟨perm a, b, c, by rw [← he]; ext; simp⟩

end TDCSG.Physics.FixedEdge
