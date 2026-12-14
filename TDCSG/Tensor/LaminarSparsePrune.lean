/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarSparseEvents

/-!
# Pruning competing triangles and surviving errors
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Sparse

open Finset

noncomputable section

variable {n : ℕ} {J : Type*} [Fintype J]

/-- Healthy centres are precisely the triangles with small enough entry error. -/
def healthy (E : Addr n → ℂ) : Finset (Triple n) :=
  {d | ‖E (triangle d)‖ < 1}

open Classical in
/-- Only nonzero errors outside the target support count here. -/
def outside (E : Addr n → ℂ) : Finset (Addr n) :=
  {a | a ∉ Set.range triangle ∧ E a ≠ 0}

private theorem sdiff_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    #A ≤ #(A \ B) + #B := by
  have h : A ⊆ (A \ B) ∪ B := by intro a; simp; tauto
  exact (card_le_card h).trans (card_union_le ..)

open Classical in
/-- Isolate a collection, then delete one centre per surviving outside error. -/
theorem prune (T : J → Addr n → ℂ) (b : ℕ) (E : Addr n → ℂ)
    (he : ∀ a, ∃ z : ℤ, (target (n := n) - (∑ j, T j) - E) a = 2 * (z : ℂ))
    (hg : ∀ a, ∃ z : ℤ, (2 : ℂ) ^ b * E a = z)
    (c : J → Fin 3) (w : Sample (Wire n) (Pair n)) :
    (#{d ∈ healthy E | Kept w (request (triangle d))} : ℝ) ≤
        (∑ j, ((flatten (T j) {c j}).rank : ℝ)) +
        (#{x ∈ rivals (healthy E) | Kept w (joint x)} : ℝ) +
        (#{a ∈ outside E | Kept w (request a)} : ℝ) := by
  let A := {d ∈ healthy E | Kept w (request (triangle d))}
  let B := {x ∈ rivals (healthy E) | Kept w (joint x)}
  let C := {a ∈ outside E | Kept w (request a)}
  let I := A \ B.image Prod.fst
  have hi (d) (hd : d ∈ I) (e) (he : Kept w (request (triangle e)))
      (i : Fin 3) (h : triangle d i = triangle e i) : d = e := by
    obtain ⟨ha, hb⟩ := mem_sdiff.mp hd
    obtain ⟨hh, hk⟩ := mem_filter.mp ha
    by_contra hn
    exact hb (mem_image.mpr ⟨(d, i, e), mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hh, hn, h⟩, kept_joint hk he i⟩, rfl⟩)
  have hk (d) (hd : d ∈ I) : Kept w (request (triangle d)) :=
    (mem_filter.mp (mem_sdiff.mp hd).1).2
  let bad := C.image fun a ↦ a 0
  let L := {d ∈ I | triangle d 0 ∈ bad}
  have hl : #L ≤ #C := by
    refine le_trans (b := #bad) ?_ card_image_le
    refine card_le_card_of_injOn (fun d ↦ triangle d 0) (fun _ hd ↦ (mem_filter.mp hd).2) ?_
    intro d hd e he h
    exact hi d (mem_filter.mp hd).1 e (hk e (mem_filter.mp he).1) 0 h
  let D := I \ L
  have hd (d) (h : d ∈ D) : ‖E (triangle d)‖ < 1 :=
    (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1).1).2
  have ho (x : Fin 3 → D) (hx : ¬∀ i, x 0 = x i) :
      let a := fun i ↦ triangle (x i).val i
      a ∉ Set.range triangle ∧ E a = 0 := by
    let a := fun i ↦ triangle (x i).val i
    have hI (i) : (x i).val ∈ I := (mem_sdiff.mp (x i).property).1
    have ha : Kept w (request a) :=
      kept_mix (fun i ↦ (x i).val) (fun i ↦ hk _ (hI i))
    have hout : a ∉ Set.range triangle := by
      rintro ⟨e, he'⟩
      rw [← he'] at ha
      have heq (i) := hi _ (hI i) e ha i (congrFun he'.symm i)
      exact hx fun i ↦ Subtype.ext ((heq 0).trans (heq i).symm)
    refine ⟨hout, ?_⟩
    by_contra hn
    have hc : a ∈ C := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hout, hn⟩, ha⟩
    exact (mem_sdiff.mp (x 0).property).2
      (mem_filter.mpr ⟨hI 0, mem_image.mpr ⟨a, hc, rfl⟩⟩)
  have hA : #A ≤ #I + #B := (sdiff_le A (B.image Prod.fst)).trans
    (Nat.add_le_add_left card_image_le _)
  have hI : #I ≤ #D + #C := (sdiff_le I L).trans (Nat.add_le_add_left hl _)
  have h : (#A : ℝ) ≤ #D + (#B : ℝ) + #C := by
    exact_mod_cast (show #A ≤ #D + #B + #C by omega)
  exact h.trans (by gcongr; exact clean_bound T b E he hg D hd ho c)

end

end TDCSG.Tensor.Laminar.Sparse
