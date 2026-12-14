/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ActionReadoutBounds
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Signed combinations in the distinguished nine-slot sector

Use the preimage of the distinguished letter to separate six blocks.
Dividing by the phase arriving at the constant string removes dependence
on the chosen lift. Every short string is fixed by an odd conjugate of
the left turn acting with unit amplitude.
-/

@[expose] public noncomputable section

open TDCSG.Smoothing.SquareLift
open scoped ComplexConjugate

namespace TDCSG.Physics.ActionReadout.Square.Nine

abbrev X := Slots 9

/-- The nine copies of the distinguished letter. -/
def origin : X := fun _ ↦ 0

/-- Sector of the distinguished string. -/
def Occupied (y : X) : Prop := ∀ d : diagonal, character y d = character origin d

theorem perm_append (u v : Word) : perm (u ++ v) = perm v * perm u :=
  Equiv.ext fun i ↦ dest_append u v i

theorem perm_undo (u : Word) : perm (undo u) = (perm u)⁻¹ :=
  Equiv.ext fun _ ↦ rfl

theorem gain_append (u v : Word) (x : X) :
    gain (u ++ v) x = gain u x * gain v (perm u ∘ x) := by
  simp only [gain, ticks_append, root_add, Finset.prod_mul_distrib]
  rfl

theorem occupied_move {y : X} (hy : Occupied y) (w : Word) (hw : perm w 0 = 0) :
    Occupied (perm w ∘ y) := by
  intro d
  have he : perm w ∘ origin = origin := funext fun _ ↦ hw
  have h : character (perm w ∘ y) d = character (perm w ∘ origin) d :=
    hy ⟨_, diagonal_normal w d.val d.property⟩
  rw [he] at h
  exact h

/-- Input letter which is sent to the distinguished site. -/
def source (u : Word) : Site := (perm u).symm 0

theorem source_append (u w : Word) (hw : perm w 0 = 0) : source (u ++ w) = source u := by
  have h : (perm w)⁻¹ 0 = 0 := (perm w).symm_apply_eq.mpr hw.symm
  simp only [source, perm_append, ← Equiv.Perm.inv_def, mul_inv_rev,
    Equiv.Perm.mul_apply, h]

/-- Signed phase normalization at the constant output. -/
def weight (u : Word) : ℂ :=
  ((Equiv.Perm.sign (perm u)).val : ℂ) / gain u (fun _ : Fin 9 ↦ source u)

theorem weight_ne (u : Word) : weight u ≠ 0 :=
  div_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _))
    (norm_ne_zero_iff.mp (by simp))

theorem weight_append (u w : Word) (hw : perm w 0 = 0) :
    weight (u ++ w) = weight w * weight u := by
  have he : perm u ∘ (fun _ : Fin 9 ↦ source u) = origin :=
    funext fun _ ↦ (perm u).apply_symm_apply 0
  have hs : source w = 0 := (perm w).symm_apply_eq.mpr hw.symm
  unfold weight
  rw [source_append _ _ hw, gain_append, he, hs,
    perm_append, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, div_mul_div_comm,
    mul_comm (gain u _)]
  rfl

private theorem comparison {u v : Word} (h : perm u = perm v) :
    ∃ d : diagonal, ∀ x : X, gain v x = gain u x * character (perm u ∘ x) d := by
  let w := undo u ++ v
  have hp : perm w = 1 := by rw [show w = _ by rfl, perm_append, perm_undo, h, mul_inv_cancel]
  let d : diagonal := ⟨ticks w, w, fun i ↦ DFunLike.congr_fun hp i, rfl⟩
  refine ⟨d, fun x ↦ ?_⟩
  have he : ticks (u ++ w) = ticks v := by
    funext i
    dsimp [w]
    rw [ticks_append, ticks_append, dest_undo, ← add_assoc, ticks_undo, zero_add]
  change _ = gain u x * gain w (perm u ∘ x)
  rw [← gain_append]
  simp only [gain, he]

theorem weight_action {u v : Word} (h : perm u = perm v) {y : X} (hy : Occupied y)
    (a : Space X) : weight u * act 9 u a y = weight v * act 9 v a y := by
  obtain ⟨d, hd⟩ := comparison h
  let x := (perm u).symm ∘ y
  have hx : perm u ∘ x = y := by funext i; simp [x]
  have hv : perm v ∘ x = y := by rw [← h, hx]
  have he : perm u ∘ (fun _ : Fin 9 ↦ source u) = origin :=
    funext fun _ ↦ (perm u).apply_symm_apply 0
  have hs : source v = source u := by rw [source, source, h]
  have ht : act 9 v a y = act 9 u a y * character origin d := by
    have e := act_at v a x
    rw [hv, hd, hx, hy d, ← mul_assoc, ← act_at, hx] at e
    exact e
  have hn : character origin d ≠ 0 := norm_ne_zero_iff.mp (by simp)
  rw [ht, weight, weight, hs, hd, he, h]
  field_simp

/-- Right multiplication in chronological order permutes the 120 labels. -/
def transport (w : Word) : Equiv.Perm Planar :=
  Equiv.ofBijective (fun p ↦ label (lift p ++ w)) (Finite.injective_iff_bijective.mp (by
    intro p q h
    apply lift_injective
    rw [label_eq_iff, perm_append, perm_append] at h
    exact mul_left_cancel h))

theorem transport_perm (w : Word) (p : Planar) :
    perm (lift (transport w p)) = perm (lift p ++ w) :=
  (label_eq_iff _ _).mp (label_lift _)

theorem transport_source (w : Word) (hw : perm w 0 = 0) (p : Planar) :
    source (lift (transport w p)) = source (lift p) := by
  unfold source
  rw [transport_perm]
  exact source_append _ _ hw

theorem transport_value (w : Word) (hw : perm w 0 = 0) (p : Planar)
    {y : X} (hy : Occupied y) (a : Space X) :
    weight (lift (transport w p)) * act 9 (lift (transport w p)) a (perm w ∘ y) =
      (weight w * gain w y) * (weight (lift p) * act 9 (lift p) a y) := by
  rw [weight_action (transport_perm w p) (occupied_move hy w hw),
    act_append, act_at, weight_append _ _ hw]
  ac_rfl

private theorem conjugator (t : Site) (ht : t ≠ 0) :
    ∃ u, perm u 0 = 4 ∧ perm u t = 5 := by
  have hex : ∀ t : Site, t ≠ 0 → ∃ r : Site,
      Function.Injective (![0, t, r] : Fin 3 → Site) := by
    unfold Function.Injective
    decide +kernel
  obtain ⟨r, hr⟩ := hex t ht
  obtain ⟨u, hu⟩ := three_transitive ![0, t, r] ![4, 5, 1] hr
    (by unfold Function.Injective; decide +kernel)
  exact ⟨u, hu 0, hu 1⟩

theorem source_surjective (s : Site) : ∃ p, source (lift p) = s := by
  suffices ∃ w, perm w s = 0 by
    obtain ⟨w, hw⟩ := this
    refine ⟨label w, ?_⟩
    rw [source, (label_eq_iff _ _).mp (label_lift _)]
    exact (perm w).symm_apply_eq.mpr hw.symm
  by_cases he : s = 0
  · exact ⟨[], he⟩
  obtain ⟨u, _, hu⟩ := conjugator s he
  obtain ⟨v, hv, _⟩ := conjugator 5 (by decide)
  refine ⟨u ++ undo (v ++ [B]), ?_⟩
  rw [perm_append, perm_undo, Equiv.Perm.mul_apply, hu]
  apply (perm (v ++ [B])).symm_apply_eq.mpr
  rw [perm_append, Equiv.Perm.mul_apply, hv]
  rfl

/-- A conjugated quarter turn has odd sign and acts with amplitude one
on both specified sites, including the phases of the two approach paths. -/
theorem cancel_short (t : Site) (ht : t ≠ 0) (y : X)
    (hy : ∀ i, y i = 0 ∨ y i = t) :
    ∃ w, perm w 0 = 0 ∧ perm w ∘ y = y ∧ weight w * gain w y = -1 := by
  obtain ⟨u, hu, ht'⟩ := conjugator t ht
  let w := u ++ [A] ++ undo u
  have he (i : Site) (hi : i = 0 ∨ i = t) : perm w i = i ∧ ticks w i = 0 := by
    have hm : dest [A] (dest u i) = dest u i ∧ ticks [A] (dest u i) = 0 := by
      change dest [A] (perm u i) = perm u i ∧ ticks [A] (perm u i) = 0
      rcases hi with rfl | rfl
      · rw [hu]; exact ⟨rfl, rfl⟩
      · rw [ht']; exact ⟨rfl, rfl⟩
    change dest w i = i ∧ ticks w i = 0
    unfold w
    rw [dest_append, dest_append, hm.1, dest_undo, ticks_append, dest_append,
      hm.1, ticks_append, hm.2, add_zero, ticks_undo]
    exact ⟨rfl, rfl⟩
  have h₀ := he 0 (Or.inl rfl)
  have hs : source w = 0 := (perm w).symm_apply_eq.mpr h₀.1.symm
  have hsign : Equiv.Perm.sign (perm w) = -1 := by
    rw [show w = u ++ [A] ++ undo u by rfl, perm_append, perm_append, perm_undo,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, sign_letter]
    simp
  refine ⟨w, h₀.1, funext fun i ↦ (he _ (hy i)).1, ?_⟩
  simp [weight, gain, hs, hsign, h₀.2, fun i ↦ (he _ (hy i)).2]

end TDCSG.Physics.ActionReadout.Square.Nine
