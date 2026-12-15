/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.TorsionSigned

/-!
# Identification of vertices in matrix products

Group assignments by their exact equality relation. Each class contributes
an injective sum on the quotient, with the same edge set and edge matrices.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.AnonymousGraph

open Fintype

universe v

variable {V : Type v} {X Y E : Type*}

/-- Redirect both endpoints to their classes, retaining loops and parallel edges. -/
def identify (d : E → V × V) (r : Setoid V) (e : E) : Quotient r × Quotient r :=
  (Quotient.mk r (d e).1, Quotient.mk r (d e).2)

private def fibre (X : Type*) (r : Setoid V) :
    {f : V → X // Setoid.ker f = r} ≃ (Quotient r ↪ X) where
  toFun f := ⟨Quotient.lift f.val (show r ≤ Setoid.ker f.val from f.property.ge), by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro h
        exact Quotient.sound (show r a b from (show Setoid.ker f.val ≤ r from f.property.le) h)⟩
  invFun q := ⟨fun a => q (Quotient.mk r a), by
    apply Setoid.ext
    intro a b
    exact Setoid.ker_def.trans (q.injective.eq_iff.trans ⟨Quotient.exact, Quotient.sound⟩)⟩
  left_inv _ := rfl
  right_inv q := by
    ext a
    exact Quotient.inductionOn a fun _ => rfl

private def discrete (V X : Type*) :
    {f : V → X // Setoid.ker f = ⊥} ≃ (V ↪ X) where
  toFun f := ⟨f.val, Setoid.ker_eq_bot_iff.mp f.property⟩
  invFun q := ⟨q, Setoid.ker_eq_bot_iff.mpr q.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype V]

open Classical in
/-- Enumerate partitions by their Boolean relations. -/
scoped instance : Fintype (Setoid V) :=
  letI := Finite.of_injective (fun r : Setoid V => r.r) (by
    intro r s h
    exact Setoid.ext fun x y => iff_of_eq (congrFun (congrFun h x) y))
  Fintype.ofFinite _

variable [DecidableEq V] [Fintype E] [Fintype X] [Fintype Y]

/-- The unnormalized sum over all vertex assignments. -/
def ordinary (d : E → V × V) (Q : E → Matrix X X ℚ) : ℚ :=
  ∑ q : V → X, ∏ e, Q e (q (d e).1) (q (d e).2)

/-- Require distinct full states, including any replica coordinate. -/
def distinct (d : E → V × V) (Q : E → Matrix X X ℚ) : ℚ :=
  ∑ q : V ↪ X, ∏ e, Q e (q (d e).1) (q (d e).2)

open Classical in
/-- Each proper identification contributes exactly once. -/
theorem partition (d : E → V × V) (Q : E → Matrix X X ℚ) :
    ordinary d Q = distinct d Q +
      ∑ r ∈ Finset.univ.erase (⊥ : Setoid V), distinct (identify d r) Q := by
  unfold ordinary
  rw [← Fintype.sum_fiberwise Setoid.ker, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⊥)]
  congr 1
  · exact Fintype.sum_equiv (discrete V X) _ _ fun _ => rfl
  · apply Finset.sum_congr rfl
    intro r _
    exact Fintype.sum_equiv (fibre X r) _ _ fun _ => rfl

open Classical in
omit [DecidableEq V] in
private theorem smaller (r : Setoid V) (hr : r ≠ ⊥) :
    card (Quotient r) < card V := by
  apply Fintype.card_lt_of_surjective_not_injective (Quotient.mk r) Quotient.mk_surjective
  intro h
  exact hr ((Setoid.ker_mk_eq r).symm.trans (Setoid.ker_eq_bot_iff.mpr h))

/-- The two experiments have identical separating power with the same
edge matrices and any upper bound on the number of vertices. -/
theorem ordinary_iff (Q : E → Matrix X X ℚ) (P : E → Matrix Y Y ℚ) (n : ℕ) :
    (∀ (W : Type v) [Fintype W] [DecidableEq W], card W ≤ n →
      ∀ d : E → W × W, ordinary d Q = ordinary d P) ↔
    (∀ (W : Type v) [Fintype W] [DecidableEq W], card W ≤ n →
      ∀ d : E → W × W, distinct d Q = distinct d P) := by
  classical
  constructor
  · intro h W _ _ hw d
    induction hm : card W using Nat.strong_induction_on generalizing W with
    | ind m ih =>
      have he := h W hw d
      rw [partition, partition d P] at he
      apply add_right_cancel (b := ∑ r ∈ Finset.univ.erase (⊥ : Setoid W),
        distinct (identify d r) Q)
      refine he.trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_))
      intro r hr
      have lt := smaller r (Finset.mem_erase.mp hr).1
      exact (ih _ (lt.trans_eq hm) _ (lt.le.trans hw) (identify d r) rfl).symm
  · intro h W _ _ hw d
    rw [partition, partition d P, h W hw d]
    congr 1
    exact Finset.sum_congr rfl fun r hr =>
      h _ ((smaller r (Finset.mem_erase.mp hr).1).le.trans hw) _

/-- At the first possible vertex count, discarding all collisions preserves
the exact unnormalized difference on the original graph. -/
theorem gap_eq_distinct (d : E → V × V) (Q : E → Matrix X X ℚ) (P : E → Matrix Y Y ℚ)
    (h : ∀ (W : Type v) [Fintype W] [DecidableEq W], card W < card V →
      ∀ g : E → W × W, ordinary g Q = ordinary g P) :
    ordinary d Q - ordinary d P = distinct d Q - distinct d P := by
  classical
  have hs : ∑ r ∈ Finset.univ.erase (⊥ : Setoid V), distinct (identify d r) Q =
      ∑ r ∈ Finset.univ.erase (⊥ : Setoid V), distinct (identify d r) P := by
    apply Finset.sum_congr rfl
    intro r hr
    have lt := smaller r (Finset.mem_erase.mp hr).1
    exact (ordinary_iff Q P (card (Quotient r))).mp
      (fun W _ _ hw => h W (hw.trans_lt lt)) _ le_rfl _
  rw [partition, partition d P, hs, add_sub_add_right_eq_sub]

/-- One simultaneous relabelling on every matrix and on both axes. -/
theorem ordinary_submatrix (d : E → V × V) (P : E → Matrix Y Y ℚ) (e : X ≃ Y) :
    ordinary d (fun k => (P k).submatrix e e) = ordinary d P :=
  Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun _ => rfl

omit [DecidableEq V] in
/-- The injective reading also ignores a common change of labels. -/
theorem distinct_submatrix (d : E → V × V) (P : E → Matrix Y Y ℚ) (e : X ≃ Y) :
    distinct d (fun k => (P k).submatrix e e) = distinct d P :=
  Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl V) e) _ _ fun _ => rfl

/-- Including every unused address as an isolated vertex gives the sum over
all possible simultaneous permutations, with no divisibility assumption. -/
theorem permutation_sum [DecidableEq X] (d : E → X × X) (Q : E → Matrix X X ℚ) :
    (∑ σ : Equiv.Perm X, ∏ k, Q k (σ (d k).1) (σ (d k).2)) = distinct d Q :=
  Fintype.sum_equiv (Equiv.embeddingEquivOfFinite X).symm _ _ fun _ => rfl

end TDCSG.Physics.AnonymousGraph
