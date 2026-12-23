/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Independent controls for symmetric spin sections and sigmoid sweeps -/

open Equiv TDCSG.Physics.SpinSection TDCSG.Smoothing Complex Filter Set
open scoped Real Topology

namespace SpinSweepReview

noncomputable section

private def halfTurn {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Turn (Fin n) where
  p := swap i j
  cycle := Perm.isCycle_swap hij
  z := Units.mk0 I I_ne_zero
  lap := by
    rw [Perm.support_swap hij, Finset.card_pair hij]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one, I_sq]

private def pairTurns : Set (Turn (Fin 3)) :=
  {halfTurn 0 1 (by decide), halfTurn 1 2 (by decide)}

private theorem pairTurns_top : position pairTurns = ⊤ := by
  have h01 : swap (0 : Fin 3) 1 ∈ position pairTurns := mem_position (a :=
    halfTurn 0 1 (by decide)) (.inl rfl)
  have h12 : swap (1 : Fin 3) 2 ∈ position pairTurns := mem_position (a :=
    halfTurn 1 2 (by decide)) (.inr rfl)
  have hrot : swap (0 : Fin 3) 1 * swap 1 2 = finRotate 3 := by
    apply Equiv.ext
    intro i
    fin_cases i <;> decide
  rw [eq_top_iff, ← Perm.closure_cycle_adjacent_swap
    (isCycle_finRotate_of_le (n := 3) (by decide)) (support_finRotate_of_le (by decide)) 0,
    Subgroup.closure_le]
  rintro p (rfl | rfl)
  · exact hrot ▸ (position pairTurns).mul_mem h01 h12
  · exact h01

private theorem pairTurns_even : ¬ oddTurn pairTurns := by
  rintro ⟨a, ha, hodd⟩
  rcases ha with rfl | rfl <;> exact (by decide : ¬ Odd 2) hodd

/-- Two half-turns on three sites split and have exactly the even sign masks over the identity. -/
theorem three_site_even_turns :
    Splits pairTurns ∧ ∀ (s : Fin 3 → ℂˣ), (∀ i, s i ^ 2 = 1) →
      (Reach pairTurns 1 s ↔ ∏ i, s i = 1) := by
  let a : Turn (Fin 3) := halfTurn 0 1 (by decide)
  have ha : a ∈ pairTurns := .inl rfl
  have he : Even a.p.support.card := by decide
  have hproper : a.p.support ≠ Finset.univ := by decide
  refine ⟨(splits_iff_of_position_eq_top (by decide) pairTurns_top).mpr
    ⟨⟨a, ha, he, hproper⟩, .inr (by decide)⟩, fun s hs ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · simpa only [map_one] using h.product pairTurns_even
  · exact reach_sign_row pairTurns_top ha hproper hs (.inr h)

private def doubleAntipodes : Fin 4 → ℂ := ![I, -I, 2, -2]
private def signedSpeeds : Fin 4 → ℝ := ![-1, -1, 1, 1]

private theorem doubleAntipodes_injective : Function.Injective doubleAntipodes := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [doubleAntipodes, Complex.ext_iff] at hij

private theorem doubleAntipodes_active (i : Fin 4) :
    doubleAntipodes i ≠ 0 ∧ signedSpeeds i ≠ 0 := by
  fin_cases i <;> norm_num [doubleAntipodes, signedSpeeds, Complex.ext_iff]

private theorem doubleAntipodes_same_speed (i j : Fin 4)
    (h : ‖doubleAntipodes i‖ = ‖doubleAntipodes j‖) : signedSpeeds i = signedSpeeds j := by
  fin_cases i <;> fin_cases j <;> simp [doubleAntipodes, signedSpeeds] at h ⊢

private theorem opposite_at_negative_cut : SigmoidSweep.centeredOpposite
    (-√2) doubleAntipodes 0 1 := by
  norm_num [SigmoidSweep.centeredOpposite, doubleAntipodes, Real.sq_sqrt]

/-- At a negative cut and width, antipodes away from the cut contribute no relation,
even when their speeds have the same magnitude as the centered pair's. -/
theorem double_antipodes_local_relation {a : Fin 4 → ℝ} {b x : ℝ} :
    (∀ᶠ t in 𝓝 x, ∑ j, a j * logisticTurns (· ^ 2) (-3) 7 (-√2) (-2)
      ‖SigmoidSweep.sweep doubleAntipodes signedSpeeds t j - 1‖ = b) ↔
    a 0 = a 1 ∧ a 2 = 0 ∧ a 3 = 0 ∧ b = a 0 * (-3 / 7) := by
  let G := logisticTurns (· ^ 2) (-3) 7 (-√2) (-2)
  let S : Finset (Fin 4) := Finset.univ
  have hd : InjOn doubleAntipodes S := doubleAntipodes_injective.injOn
  have hv (i) (_ : i ∈ S) := doubleAntipodes_active i
  have hr (i) (_ : i ∈ S) (j) (_ : j ∈ S) := doubleAntipodes_same_speed i j
  have hnone (i : Fin 4) (hi : ‖doubleAntipodes i‖ = 2) (j : Fin 4) :
      ¬ SigmoidSweep.centeredOpposite (-√2) doubleAntipodes i j := by
    intro he
    have hnorm := he.2
    rw [hi] at hnorm
    norm_num [Real.sq_sqrt] at hnorm
  have hsum (t : ℝ) :
      G ‖SigmoidSweep.sweep doubleAntipodes signedSpeeds t 0 - 1‖ +
        G ‖SigmoidSweep.sweep doubleAntipodes signedSpeeds t 1 - 1‖ = -3 / 7 := by
    have hop : SigmoidSweep.sweep doubleAntipodes signedSpeeds t 1 =
        -SigmoidSweep.sweep doubleAntipodes signedSpeeds t 0 := by
      simp [SigmoidSweep.sweep, doubleAntipodes, signedSpeeds]
    rw [hop]
    simpa only [G, Nat.cast_ofNat] using SigmoidPoles.antipodal_sum (-3) (-2) 7
      (by simpa only [SigmoidSweep.norm_sweep] using opposite_at_negative_cut.2)
  have heval (h01 : a 0 = a 1) (h2 : a 2 = 0) (h3 : a 3 = 0) (t : ℝ) :
      ∑ j, a j * G ‖SigmoidSweep.sweep doubleAntipodes signedSpeeds t j - 1‖ =
        a 0 * (-3 / 7) := by
    simp only [Fin.sum_univ_four, ← h01, h2, h3, zero_mul, add_zero, ← mul_add, hsum]
  constructor
  · intro he
    have h01 := SigmoidSweep.antipodal_coeff (by norm_num) (by decide) (by norm_num)
      hd hv hr he (i := 0) (j := 1) (by simp [S]) (by simp [S]) opposite_at_negative_cut
    have h2 := SigmoidSweep.coeff_eq_zero (by norm_num) (by decide) (by norm_num)
      hd hv hr he (k := 2) (by simp [S]) (fun j _ ↦ hnone 2 (by simp [doubleAntipodes]) j)
    have h3 := SigmoidSweep.coeff_eq_zero (by norm_num) (by decide) (by norm_num)
      hd hv hr he (k := 3) (by simp [S]) (fun j _ ↦ hnone 3 (by simp [doubleAntipodes]) j)
    exact ⟨h01, h2, h3, he.self_of_nhds.symm.trans (heval h01 h2 h3 x)⟩
  · rintro ⟨h01, h2, h3, rfl⟩
    exact Eventually.of_forall (heval h01 h2 h3)

/-- Continuous injective profiles with nonzero logistic parameters can still lack
irrational access because the left center is a common fixed point. -/
theorem center_obstructs_irrational_access :
    ¬ IrrationalAccess id (logisticTurns (· ^ 2) 2 1 1 1) ∧
    ¬ DenseRange (fun l ↦ forwardWord id (logisticTurns (· ^ 2) 2 1 1 1) l 0) := by
  let G := logisticTurns (· ^ 2) 2 1 1 1
  have hG : G ‖(0 : ℂ) - 1‖ = 1 := by norm_num [G, logisticTurns]
  have hright : twist 1 G 0 = 0 := by
    rw [twist, hG, phase_eq_one_iff.mpr ⟨1, by norm_num⟩]
    simp
  have hfix (l : List Bool) : forwardWord id G l 0 = 0 := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      cases b
      · simpa only [forwardWord, twist, sub_self, mul_zero, zero_add] using ih
      · simpa only [forwardWord, hright] using ih
  constructor
  · intro ha
    obtain ⟨l, hl⟩ := ha 0
    change let q := forwardWord id G l 0
      (q ≠ 0 ∧ Irrational (id ‖q‖)) ∨ (q ≠ 1 ∧ Irrational (G ‖q - 1‖)) at hl
    dsimp only at hl
    rw [hfix l, hG] at hl
    exact hl.elim (fun h ↦ h.1 rfl) (fun h ↦ h.2 ⟨1, by norm_num⟩)
  · intro hd
    have hsub : range (fun l ↦ forwardWord id G l 0) ⊆ ({0} : Set ℂ) := by
      rintro _ ⟨l, rfl⟩
      simp [hfix l]
    exact one_ne_zero (closure_minimal hsub isClosed_singleton (hd 1))

/-- The left center enters a free coordinate plane through an irrational right turn.
Common words keep the two coordinates distinct, even though their closure contains a collision. -/
theorem right_only_center_fibre :
    let z : Bool → ℂ := fun j ↦ if j then 1 else 0
    let f : ℝ → ℝ := fun r ↦ √2 * r
    let g := logisticTurns (· ^ 2) (2 * √2) 1 1 (-2)
    let K := closure (range (fun l j ↦ forwardWord f g l (z j)))
    (∃ y : Bool → ℂ, Function.Injective y ∧ ∀ p : ℂ, Function.update y false p ∈ K) ∧
    ∀ l, Function.Injective (fun j ↦ forwardWord f g l (z j)) := by
  let z : Bool → ℂ := fun j ↦ if j then 1 else 0
  let f : ℝ → ℝ := fun r ↦ √2 * r
  let g := logisticTurns (· ^ 2) (2 * √2) 1 1 (-2)
  let K : Set (Bool → ℂ) := closure (range (fun l j ↦ forwardWord f g l (z j)))
  have hd : Function.Injective z := by
    intro i j hij
    cases i <;> cases j <;> first | rfl | simp [z] at hij
  have hcf : Continuous f := continuous_const.mul continuous_id
  have hcg : Continuous g := continuous_logisticTurns (continuous_id.pow 2) (by decide) _ _ _
  have hif : InjOn f (Ioi 0) := fun _ _ _ _ h ↦
    mul_left_cancel₀ (by positivity : (√2 : ℝ) ≠ 0) h
  have hclosed : IsClosed K := isClosed_closure
  have hL : MapsTo (fun y j ↦ twist 0 f (y j)) K K := by
    refine MapsTo.closure ?_
      (continuous_pi fun j ↦ (continuous_twist hcf 0).comp (continuous_apply j))
    rintro _ ⟨l, rfl⟩
    exact ⟨l ++ [false], funext fun j ↦ forwardWord_append f g l [false] (z j)⟩
  have hT : MapsTo (fun y j ↦ twist 1 g (y j)) K K := by
    refine MapsTo.closure ?_
      (continuous_pi fun j ↦ (continuous_twist hcg 1).comp (continuous_apply j))
    rintro _ ⟨l, rfl⟩
    exact ⟨l ++ [true], funext fun j ↦ forwardWord_append f g l [true] (z j)⟩
  have hirr : Irrational (g ‖z false - 1‖) := by
    have he : g ‖z false - 1‖ = √2 := by
      norm_num [g, z, logisticTurns]
    simpa only [he] using irrational_sqrt_two
  obtain ⟨y, hy, hdy, hy₀, hyirr⟩ := SigmoidSweep.exists_left_irrational_of_right hclosed hT
    hcf hif (z := z) (subset_closure ⟨[], rfl⟩) hd (i := false) (by simp [z]) hirr
  exact ⟨SigmoidSweep.exists_fibre_of_left_irrational hclosed hL hT hcf hif
    (by positivity) (by decide) (by norm_num) hy hdy hy₀ hyirr,
    fun l ↦ (forwardWord_injective f g l).comp hd⟩

#print axioms three_site_even_turns
#print axioms double_antipodes_local_relation
#print axioms center_obstructs_irrational_access
#print axioms right_only_center_fibre

end

end SpinSweepReview
