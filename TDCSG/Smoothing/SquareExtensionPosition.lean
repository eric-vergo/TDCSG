/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.SquareExtensionBasic
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The positional group of the two squares

A projective cross-ratio certifies uniqueness of the transporter for an ordered triple.
-/

public section

namespace TDCSG.Smoothing.SquareExtension

open SquareLift

private def projectivePoint : Site → Fin 5 × Fin 5 :=
  ![(1, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 0)]

private def bracket (x y : Site) : Fin 5 :=
  (projectivePoint x).1 * (projectivePoint y).2 - (projectivePoint x).2 * (projectivePoint y).1

-- On distinct sites the denominator is nonzero and its inverse is its cube in F₅.
private def crossRatio (a b c d : Site) : Fin 5 :=
  bracket a c * bracket b d * ((bracket a d * bracket b c) ^ 3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
-- Check invariance on all four signed generators and all quadruples of sites.
private theorem crossRatio_move (l : Letter) (a b c d : Site) :
    crossRatio (move l a) (move l b) (move l c) (move l d) = crossRatio a b c d := by
  revert l a b c d
  decide +kernel

private theorem crossRatio_dest (w : Word) (a b c d : Site) :
    crossRatio (dest w a) (dest w b) (dest w c) (dest w d) = crossRatio a b c d := by
  induction w generalizing a b c d with
  | nil => rfl
  | cons l w ih => simp only [dest, ih, crossRatio_move]

private def anchor : Fin 3 ↪ Site :=
  ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩

private theorem anchor_spec (a b : Site) :
    (∀ j, a ≠ anchor j) → (∀ j, b ≠ anchor j) →
    crossRatio (anchor 0) (anchor 1) (anchor 2) a =
      crossRatio (anchor 0) (anchor 1) (anchor 2) b → a = b := by
  revert a b
  decide +kernel

/-- A word fixing the three anchor sites fixes the entire square chart. -/
private theorem perm_eq_one_of_fixes_anchor (w : Word)
    (h : ∀ j : Fin 3, perm w (anchor j) = anchor j) : perm w = 1 := by
  apply Equiv.ext
  intro i
  change perm w i = i
  by_cases hi : ∃ j, i = anchor j
  · obtain ⟨j, rfl⟩ := hi
    exact h j
  · push Not at hi
    refine anchor_spec _ _ (fun j he ↦ hi j ((perm w).injective (he.trans (h j).symm))) hi ?_
    simpa only [show ∀ x, dest w x = perm w x from fun _ ↦ rfl, h] using
      crossRatio_dest w (anchor 0) (anchor 1) (anchor 2) i

private def tripleImages (p : positions) : Fin 3 ↪ Site := anchor.trans p.val.toEmbedding

private theorem tripleImages_bijective : Function.Bijective tripleImages := by
  constructor
  · rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ h
    have hfix (j : Fin 3) : perm (u ++ undo v) (anchor j) = anchor j := by
      change dest (u ++ undo v) (anchor j) = anchor j
      rw [dest_append, show dest u (anchor j) = dest v (anchor j) from DFunLike.congr_fun h j,
        dest_undo]
    have hone := perm_eq_one_of_fixes_anchor _ hfix
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply (perm (undo v)).injective
    have hi : dest (u ++ undo v) i = i := congrArg (fun p : Equiv.Perm Site ↦ p i) hone
    rw [dest_append] at hi
    exact hi.trans (dest_undo v i).symm
  · intro g
    obtain ⟨w, hw⟩ := three_transitive anchor g anchor.injective g.injective
    exact ⟨⟨perm w, w, rfl⟩, DFunLike.ext' (funext hw)⟩

/-- Evaluation on the first three sites identifies the positional group with ordered triples. -/
noncomputable def positionsEquivTriples : positions ≃ (Fin 3 ↪ Site) :=
  Equiv.ofBijective tripleImages tripleImages_bijective

/-- There are exactly 120 positional permutations. -/
theorem card_positions : Nat.card positions = 120 := by
  classical
  rw [Nat.card_congr positionsEquivTriples, Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  decide

end TDCSG.Smoothing.SquareExtension
