/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarPowerMass
public import TDCSG.Tensor.LaminarShared
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith

/-!
# Uniform control of joint loss for a shared target
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Power

open Finset

noncomputable section

open WithLp Module

/-- Cost at one cut in terms of its crossing rank `D`. -/
theorem cost_le {h l r D t : ℕ} (hh : 0 < h) (ht : t = 4 * h * l)
    (hd : D ^ 2 ≤ l) (hr : 2 ^ (16 * h) * r ≤ D) :
    (2 ^ t) ^ 2 * cost t l r D ≤ D ^ t := by
  have hl : l ≤ t := by
    rw [ht]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hl' : 2 * l ≤ t := by
    rw [ht]
    exact Nat.mul_le_mul_right _ (by omega)
  have hrd : r ≤ D := (Nat.le_mul_of_pos_left r (by positivity)).trans hr
  have hchoose : (r * D + l - 1).choose l ≤ 2 ^ t := by
    have hrl : r * D ≤ l := (Nat.mul_le_mul_right _ hrd).trans (by simpa [sq] using hd)
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ (2 ^ t) ^ 2 * (2 ^ t * (r ^ l * (D ^ (t - l) * 2 ^ t))) := by
      unfold cost
      gcongr
    _ = (2 ^ (16 * h) * r) ^ l * D ^ (t - l) := by
      rw [mul_pow, ← pow_mul 2 (16 * h) l,
        show 16 * h * l = 4 * t by rw [ht]; ring, mul_comm 4 t, pow_mul]
      ring
    _ ≤ D ^ l * D ^ (t - l) := by gcongr
    _ = D ^ t := by rw [← pow_add, Nat.add_sub_of_le hl]

variable {I F C : Type*} [Fintype I] [DecidableEq I] [Fintype F]
  {D : F → Type*} [∀ i, Fintype (D i)] {S : C → Set F}

open Classical in
theorem joint_loss (hs : Compatible S) (l : ℕ) (r : C → ℕ)
    (Y : (I → ∀ i, D i) → ℂ) (s : Finset C) :
    size (Y - joint D hs l r s Y) ≤ ∑ c ∈ s, size (Y - localTest D (S c) l (r c) Y) := by
  induction s using Finset.induction_on with
  | empty => simp [joint, size]
  | @insert c s hc ih =>
    rw [joint, noncommProd_insert_of_notMem' _ _ _ _ hc, mul_apply_eq_comp, sum_insert hc]
    let P := joint (I := I) D hs l r s
    let Q := localTest (I := I) D (S c) l (r c)
    have he : Y - P (Q Y) = P (Y - Q Y) + (Y - P Y) := by rw [map_sub]; abel
    change size (Y - P (Q Y)) ≤ _
    rw [he, size, toLp_add]
    exact (norm_add_le _ _).trans (add_le_add (joint_norm hs l r s (Y - Q Y)) ih)

variable {J : Type*} [Fintype J] (p : F → J) (L : J → Type*)
  [∀ j, Fintype (L j)] [∀ j, Nonempty (L j)]

open Classical in
/-- Number of independent crossing assignments. -/
abbrev width (U : Set F) := Fintype.card (Crossing p L U)

open Classical in
theorem width_eq_rank (U : Set F) :
    width p L U = (flatten (shared ℂ p L) U).rank :=
  (shared_blocks ℂ p L U).rank.symm

open Classical in
theorem size_shared_sq (U : Set F) : size (shared ℂ p L) ^ 2 =
    (Fintype.card (Internal p L U) : ℝ) * Fintype.card (Internal p L Uᶜ) * width p L U := by
  rw [← mass_shared p L U, size, PiLp.norm_sq_eq_of_L2]
  rfl

open Classical in
theorem local_loss_le (U : Set F) {h l r : ℕ}
    (hh : 0 < h) (ht : Fintype.card I = 4 * h * l) (hd : width p L U ^ 2 ≤ l)
    (hr : 2 ^ (16 * h) * r ≤ width p L U) :
    (2 : ℝ) ^ Fintype.card I *
      size (copies I (shared ℂ p L) - localTest _ U l r (copies I (shared ℂ p L))) ≤
      size (shared ℂ p L) ^ Fintype.card I := by
  apply le_of_sq_le_sq _ (pow_nonneg (size_nonneg _) _)
  rw [mul_pow, loss (shared_blocks ℂ p L U), Fintype.card_fun, Fintype.card_prod,
    ← pow_mul (size (shared ℂ p L)), mul_comm (Fintype.card I),
    pow_mul (size (shared ℂ p L)), size_shared_sq p L U, mul_pow (_ * _ : ℝ)]
  push_cast
  have h := Nat.mul_le_mul_left ((2 ^ Fintype.card I) ^ 2)
    (dimension I (Crossing p L U) l r)
  have h' : ((2 : ℝ) ^ Fintype.card I) ^ 2 *
      (finrank ℂ (bad (colors I l r) (words I (Crossing p L U))) : ℝ) ≤
      (width p L U : ℝ) ^ Fintype.card I := by
    exact_mod_cast h.trans (cost_le hh ht hd hr)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h' (by positivity)

open Classical in
/-- Three quarters of the original length suffice for the joint test. -/
theorem retained_length [Fintype C] [Nonempty C] (hs : Compatible S) {l : ℕ} (r : C → ℕ)
    (hl : 0 < l) (ht : Fintype.card I = 4 * Fintype.card C * l)
    (hd : ∀ c, width p L (S c) ^ 2 ≤ l)
    (hr : ∀ c, 2 ^ (16 * Fintype.card C) * r c ≤ width p L (S c)) :
    3 * size (shared ℂ p L) ^ Fintype.card I ≤
      4 * size (joint _ hs l r univ (copies I (shared ℂ p L))) := by
  let Y := shared ℂ p L
  let X := copies I Y
  let P := joint (I := I) (fun i ↦ L (p i)) hs l r univ
  let t := Fintype.card I
  have hpow : 4 * Fintype.card C ≤ (2 : ℝ) ^ t := by
    have ht' : 4 * Fintype.card C ≤ Fintype.card I := by
      rw [ht]
      exact Nat.le_mul_of_pos_right _ hl
    exact_mod_cast ht'.trans (Nat.lt_two_pow_self).le
  have hdiff : (4 * Fintype.card C : ℝ) * size (X - P X) ≤
      Fintype.card C * size Y ^ t := by
    refine (mul_le_mul_of_nonneg_right hpow (size_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (joint_loss hs l r X univ) (by positivity :
      0 ≤ (2 : ℝ) ^ t)).trans ?_
    rw [mul_sum]
    have h := sum_le_sum (s := univ) fun c _ ↦
      local_loss_le p L (S c) Fintype.card_pos ht (hd c) (hr c)
    rwa [sum_const, card_univ, nsmul_eq_mul] at h
  rw [mul_comm 4 _, mul_assoc] at hdiff
  have hle := le_of_mul_le_mul_left hdiff (by positivity : (0 : ℝ) < Fintype.card C)
  have he : size X = size Y ^ t := by
    refine (size_product (fun _ : I ↦ Y)).trans ?_
    simp [t]
  have htri : size X ≤ size (X - P X) + size (P X) := by
    rw [size, size, size, toLp_sub]
    exact norm_le_norm_sub_add _ _
  change 3 * size Y ^ t ≤ 4 * size (P X)
  linarith

end

end TDCSG.Tensor.Laminar.Power
