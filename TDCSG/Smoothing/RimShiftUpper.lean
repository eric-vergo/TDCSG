/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.RimShiftUpperAsymptotics
public import TDCSG.Smoothing.RimShiftUpperCount

/-!
# A closed-record packing bound at the two rim scales
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift

open Deletion

variable {α : Type} [DecidableEq α] [Fintype α] {f : Option Bool → α} {m r k s : ℕ}

omit [DecidableEq α] [Fintype α] in
private theorem even_rotations_correct (B : Finset (List (Deletion.Letter α)))
    (hl : ∀ z ∈ B, z.length = m + 1) (htyp : ∀ z ∈ B, ¬Repeated z)
    (hd : ∀ x ∈ B, ∀ y ∈ B, Clash x y → x = y) :
    Corrects (fun z : B × Fin ((m + 1) / 2) ↦ z.1.val.rotate (2 * z.2.val)) := by
  rintro ⟨x, t⟩ ⟨y, u⟩ hab
  have he : x = y := Subtype.ext
    (hd _ x.property _ y.property (clash_of_collision_rotate hab))
  subst y
  have ht : t.val < x.val.length / 2 := by rw [hl _ x.property]; exact t.isLt
  have hu : u.val < x.val.length / 2 := by rw [hl _ x.property]; exact u.isLt
  have h := eq_of_collision_even_rotate (htyp _ x.property)
    (t := ⟨t.val, ht⟩) (u := ⟨u.val, hu⟩) hab
  have htu : t.val = u.val := congrArg (fun j : Fin (x.val.length / 2) ↦ j.val) h
  exact Prod.ext rfl (Fin.ext htu)

private theorem regular_weighted_card_le (hch : Choices (Next f) r k s)
    (B : Finset (List (Deletion.Letter α))) (hl : ∀ z ∈ B, z.length = m + 1)
    (htyp : ∀ z ∈ B, ¬Repeated z) (hc : ∀ z ∈ B, ∀ t, (z.rotate t).IsChain (Next f))
    (hd : ∀ x ∈ B, ∀ y ∈ B, Clash x y → x = y) :
    B.card * (((m + 1) / 2) * (r + (m * k + s))) ≤
      Fintype.card (Deletion.Letter α) * (links f false).card ^ (m + 1) := by
  let g (z : B × Fin ((m + 1) / 2)) := z.1.val.rotate (2 * z.2.val)
  obtain ⟨C, hC, hchain⟩ := packing (Next f) hch g (even_rotations_correct B hl htyp hd)
    (fun z ↦ (List.length_rotate _ _).trans (hl _ z.1.property))
    (fun z ↦ hc _ z.1.property _)
  have hgood := hC.trans (chain_bound f (m := m + 1) C hchain)
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_assoc] using hgood

/-- For cyclically admissible records, take half the possible starts of each record
with distinct short substrings. Pack their constrained insertion families together. -/
theorem closed_code_card_le (hch : Choices (Next f) r k s) (hm : 0 < m)
    (hb : 0 < r + (m * k + s)) (B : Finset (List (Deletion.Letter α)))
    (hl : ∀ z ∈ B, z.length = m + 1)
    (hc : ∀ z ∈ B, ∀ t, (z.rotate t).IsChain (Next f))
    (hd : ∀ x ∈ B, ∀ y ∈ B, Clash x y → x = y) :
    B.card ≤ Fintype.card (Deletion.Letter α) * (links f false).card ^ (m + 1) /
        (((m + 1) / 2) * (r + (m * k + s))) +
      (m + 1) ^ 2 * Fintype.card (Deletion.Letter α) ^ (m + 1 - (m + 1) / 3) := by
  classical
  let G := B.filter fun z ↦ ¬Repeated z
  let E := B.filter Repeated
  have hG (z) (hz : z ∈ G) : z ∈ B ∧ ¬Repeated z := Finset.mem_filter.mp hz
  have hgood := regular_weighted_card_le hch G (fun z hz ↦ hl z (hG z hz).1)
    (fun z hz ↦ (hG z hz).2) (fun z hz ↦ hc z (hG z hz).1)
    (fun x hx y hy ↦ hd x (hG x hx).1 y (hG y hy).1)
  have hbad := repeated_card_le E fun z hz ↦
    ⟨hl z (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
  have hpos : 0 < ((m + 1) / 2) * (r + (m * k + s)) := Nat.mul_pos (by omega) hb
  have hsum : E.card + G.card = B.card :=
    Finset.card_filter_add_card_filter_not (s := B) Repeated
  rw [← hsum, add_comm]
  exact Nat.add_le_add ((Nat.le_div_iff_mul_le hpos).2 hgood) hbad

variable {h ε : ℝ} {n : ℕ} {A : Finset ℂ}

/-- The constrained closed-code bound transfers to calibrated physical records. -/
theorem closed_card_le (hch : Choices (Next f) r k s) (hm : 0 < m)
    (hb : 0 < r + (m * k + s)) (hclosed : Closed f h ε n m A)
    (hsep : Separated h ε n m A) :
    A.card ≤ Fintype.card (Deletion.Letter α) * (links f false).card ^ (m + 1) /
        (((m + 1) / 2) * (r + (m * k + s))) +
      (m + 1) ^ 2 * Fintype.card (Deletion.Letter α) ^ (m + 1 - (m + 1) / 3) := by
  classical
  obtain ⟨e, he, hcl⟩ := hclosed
  let g (x : A) := record f (e.symm ⟨x.val, hsep.1 x.property⟩) (m + 1)
  have hcorrect : ∀ x y : A, Clash (g x) (g y) → x = y :=
    (corrects_iff he hsep.1 m).mp hsep
  have hg (x : A) : (g x).length = m + 1 := length_record _ _ _
  have hinj : Function.Injective g := by
    intro x y hxy
    apply hcorrect x y
    rw [hxy]
    exact ⟨0, by rw [hg]; omega, 0, by rw [hg]; omega, List.IsRotated.refl _⟩
  let B := Finset.univ.image g
  have hcard : B.card = A.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  rw [← hcard]
  apply closed_code_card_le hch hm hb B
  · intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact hg x
  · intro z hz t
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨p, hp, hpr⟩ := hcl _ x.property
    have hx : (⟨x.val, hsep.1 x.property⟩ : layer h) = e p := Subtype.ext hp.symm
    simpa only [g, hx, Homeomorph.symm_apply_apply] using hpr t
  · intro x hx y hy hxy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg g (hcorrect p q hxy)

omit [DecidableEq α] [Fintype α] in
/-- At the intermediate resolution the observation alphabet has eight symbols
and each interior boundary has seven link labels. -/
theorem closed_intermediate_card_le (hm : 0 < m) (hclosed : Closed largeStay h ε n m A)
    (hsep : Separated h ε n m A) :
    A.card ≤ 8 * 7 ^ (m + 1) / (((m + 1) / 2) * (4 * m + 11)) +
      (m + 1) ^ 2 * 8 ^ (m + 1 - (m + 1) / 3) := by
  simpa only [show Fintype.card (Deletion.Letter Bool) = 8 by decide,
    show (links largeStay false).card = 7 by decide,
    show 5 + (m * 4 + 6) = 4 * m + 11 by omega] using
    closed_card_le choices_middle hm (by omega) hclosed hsep

omit [DecidableEq α] [Fintype α] in
/-- At the fine resolution the observation alphabet has eighteen symbols
and each interior boundary has nine link labels. -/
theorem closed_fine_card_le (hm : 0 < m) (hclosed : Closed id h ε n m A)
    (hsep : Separated h ε n m A) :
    A.card ≤ 18 * 9 ^ (m + 1) / (((m + 1) / 2) * (4 * m + 17)) +
      (m + 1) ^ 2 * 18 ^ (m + 1 - (m + 1) / 3) := by
  simpa only [show Fintype.card (Deletion.Letter (Option Bool)) = 18 by decide,
    show (links id false).card = 9 by decide,
    show 8 + (m * 4 + 9) = 4 * m + 17 by omega] using
    closed_card_le choices_fine hm (by omega) hclosed hsep

end TDCSG.Smoothing.Horseshoe.Rim.RimShift
