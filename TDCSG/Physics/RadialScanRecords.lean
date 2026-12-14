/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.RadialScan
public import Mathlib.Data.Fintype.BigOperators

/-!
# Marked winding and side records

A path contains one choice of source side per half-step. The closing
edge contributes a side just like each of the other edges.
-/

@[expose] public section

namespace TDCSG.Physics.RadialScan

/-- Length-indexed paths through the saturated winding bins, decorated by source sides.
Side zero means upper and side one means lower. A length-zero path is available
exactly when the two endpoint bins coincide. -/
def SidePath (n : ℕ) : ℕ → Fin (n + 1) → Fin (n + 1) → Type
  | 0, i, j => Subtype (fun _ : Unit ↦ i = j)
  | p + 1, i, j => Σ k : Fin (n + 1), Fin (edge ℕ n i k) × SidePath n p k j

instance instFintypeSidePath {n : ℕ} (p : ℕ) (i j : Fin (n + 1)) :
    Fintype (SidePath n p i j) := by
  induction p generalizing i with
  | zero => unfold SidePath; infer_instance
  | succ p ih =>
    letI (k : Fin (n + 1)) : Fintype (SidePath n p k j) := ih k
    unfold SidePath
    infer_instance

private theorem natCast_edge (R : Type*) [Semiring R] {n : ℕ} (i j : Fin (n + 1)) :
    (↑(edge ℕ n i j) : R) = edge R n i j := by
  simp only [edge]
  split_ifs <;> simp

/-- The length-$p$ matrix entry counts paths with a specified start and end. -/
theorem card_sidePath (R : Type*) [Semiring R] {n : ℕ} (p : ℕ) (i j : Fin (n + 1)) :
    (↑(Fintype.card (SidePath n p i j)) : R) = (edge R n ^ p) i j := by
  induction p generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      have hcard : Fintype.card (SidePath n 0 i i) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨(), rfl⟩, fun a ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      simp [hcard]
    · have : IsEmpty (SidePath n 0 i j) := ⟨fun a ↦ hij a.property⟩
      simp [hij]
  | succ p ih =>
    change (↑(Fintype.card (Σ k : Fin (n + 1), Fin (edge ℕ n i k) × SidePath n p k j)) : R) = _
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Nat.cast_sum,
      Nat.cast_mul, natCast_edge, ih, pow_succ', Matrix.mul_apply]

/-- The weighted return count obtained by summing over decorated records
with start bin zero and length $2(p+1)$. The second bin carries the weight. -/
def markedCount {R : Type*} [CommSemiring R] {n : ℕ} (w : Fin (n + 1) → R) (p : ℕ) : R :=
  ∑ i, ∑ _ : Fin (edge ℕ n 0 i) × SidePath n (2 * p + 1) i 0, w i

/-- The matrix observation is the literal sum over marked winding and side records. -/
theorem markedCount_eq_anchored {R : Type*} [CommSemiring R] {n : ℕ}
    (w : Fin (n + 1) → R) (p : ℕ) : markedCount w p = anchored w p := by
  unfold markedCount anchored
  congr 1
  funext i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, natCast_edge, card_sidePath]
  ac_rfl

/-- The first $n+1$ even return counts of the decorated records determine the profile. -/
theorem markedCount_injective {R : Type*} [CommRing R] {n : ℕ} (h₂ : IsUnit (2 : R)) :
    Function.Injective (fun (w : Fin (n + 1) → R) (p : Fin (n + 1)) ↦ markedCount w p.val) := by
  simpa only [markedCount_eq_anchored] using anchored_injective (n := n) h₂

end TDCSG.Physics.RadialScan
