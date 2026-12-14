/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination

/-!
# Stable images of strides in a finite commutative ring

One exponent works for the whole ring. A unit lift is obtained by using the
identity on the discarded summand. The surviving characters are exactly those
constant on the fibres of restriction to the stable image.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.StableStride

variable {R : Type*} [CommRing R] [Finite R]

theorem exists_exponent (R : Type*) [CommRing R] [Finite R] :
    ∃ k : ℕ, 0 < k ∧ ∀ n : R, n ^ k * n ^ k = n ^ k := by
  obtain ⟨i, j, hij, hd⟩ : ∃ i j : ℕ, i < j ∧ ∀ n : R, n ^ i = n ^ j := by
    obtain ⟨i, j, h, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ ↦ fun n : R ↦ n ^ i)
    rcases h.lt_or_gt with h | h
    · exact ⟨i, j, h, congrFun e⟩
    · exact ⟨j, i, h, congrFun e.symm⟩
  let d := j - i
  have h : 0 < d := Nat.sub_pos_of_lt hij
  let k := (i + 1) * d
  refine ⟨k, Nat.mul_pos (by omega) h, fun n ↦ ?_⟩
  have hk : i ≤ k := le_trans (Nat.le_succ i) (Nat.le_mul_of_pos_right _ h)
  have he : n ^ k * n ^ d = n ^ k := by
    rw [show k = k - i + i by omega, pow_add, mul_assoc, ← pow_add n i d,
      Nat.add_sub_of_le hij.le, ← hd]
  have hp (m : ℕ) : n ^ k * (n ^ d) ^ m = n ^ k := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, he]
  simpa only [← pow_mul'] using hp (i + 1)

/-- A common positive exponent giving an idempotent power for each stride. -/
def depth (R : Type*) [CommRing R] [Finite R] := (exists_exponent R).choose

theorem depth_pos (R : Type*) [CommRing R] [Finite R] : 0 < depth R :=
  (exists_exponent R).choose_spec.1

/-- The idempotent acting as the identity on the stable image. -/
def stable (n : R) : R := n ^ depth R

theorem stable_sq (n : R) : stable n * stable n = stable n :=
  (exists_exponent R).choose_spec.2 n

theorem stable_mul (n m : R) : stable (n * m) = stable n * stable m := mul_pow ..

theorem stable_unit (u : Rˣ) : stable (u : R) = 1 := by
  have h : IsUnit (stable (u : R)) := u.isUnit.pow _
  exact h.mul_left_cancel ((stable_sq _).trans (mul_one _).symm)

theorem stable_stable (n : R) : stable (stable n) = stable n :=
  IsIdempotentElem.pow_eq (stable_sq n) (depth_pos R).ne'

/-- The entire eventual image, viewed as a set of ring elements. -/
def image (n : R) : Set R := Set.range (fun x ↦ stable n * x)

theorem unit_part (n : R) : IsUnit (n * stable n + (1 - stable n)) := by
  apply IsUnit.of_mul_eq_one (n ^ (depth R - 1) * stable n + (1 - stable n))
  have h : n * n ^ (depth R - 1) = stable n := by
    rw [← pow_succ', Nat.sub_add_cancel (depth_pos R)]
    rfl
  linear_combination
    (stable n * stable n) * h +
    (stable n + 2 - n - n ^ (depth R - 1)) * stable_sq n

/-- A unit acting by the stride on its stable image and by one on the complement. -/
def lift (n : R) : Rˣ := (unit_part n).unit

theorem lift_spec (n : R) : ↑(lift n) * stable n = n * stable n := by
  change (n * stable n + (1 - stable n)) * stable n = _
  linear_combination (n - 1) * stable_sq n

theorem image_eq (n : R) {k : ℕ} (hk : depth R ≤ k) :
    image n = Set.range (fun x ↦ n ^ k * x) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => rfl
  | succ j ih =>
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := Set.mem_range.mp (ih ▸
        (show stable n * ((↑(lift n)⁻¹ : R) * x) ∈ image n from ⟨_, rfl⟩) :
          stable n * ((↑(lift n)⁻¹ : R) * x) ∈ Set.range (fun t ↦ n ^ (depth R + j) * t))
      refine ⟨z, ?_⟩
      change n ^ (depth R + j) * z = _ at hz
      dsimp only
      rw [← Nat.add_assoc, pow_succ', mul_assoc, hz, ← mul_assoc, ← lift_spec]
      rw [mul_comm (↑(lift n) : R), mul_assoc, ← mul_assoc (↑(lift n) : R), Units.mul_inv, one_mul]
    · rintro ⟨x, rfl⟩
      rw [ih]
      exact ⟨n * x, by dsimp only; rw [← Nat.add_assoc, pow_succ, mul_assoc]⟩

/-- Unit strides indistinguishable from the identity on the stable image. -/
def hidden (n : R) : Subgroup Rˣ where
  carrier := {u | ↑u * stable n = stable n}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change ↑a * stable n = stable n at ha
    change ↑b * stable n = stable n at hb
    change ↑(a * b) * stable n = stable n
    rw [Units.val_mul, mul_assoc, hb, ha]
  inv_mem' := by
    intro a ha
    change ↑a * stable n = stable n at ha
    change ↑a⁻¹ * stable n = stable n
    conv_lhs => rw [← ha, ← mul_assoc, Units.inv_mul, one_mul]

theorem mem_hidden (n : R) (u : Rˣ) : u ∈ hidden n ↔ ↑u * stable n = stable n := Iff.rfl

theorem hidden_le (n m : R) : hidden n ≤ hidden (n * m) := by
  intro u hu
  rw [mem_hidden, stable_mul, ← mul_assoc, (mem_hidden _ _).mp hu]

theorem patch_unit (n : R) (u : Rˣ) :
    IsUnit (↑u * stable n + (1 - stable n)) := by
  apply IsUnit.of_mul_eq_one (↑u⁻¹ * stable n + (1 - stable n))
  linear_combination
    (stable n * stable n) * u.val_inv + (2 - (↑u : R) - ↑u⁻¹) * stable_sq n

/-- Retain the action of a unit only on the surviving summand. -/
def patch (n : R) (u : Rˣ) : Rˣ := (patch_unit n u).unit

theorem patch_spec (n : R) (u : Rˣ) : ↑(patch n u) * stable n = ↑u * stable n := by
  change (↑u * stable n + (1 - stable n)) * stable n = _
  linear_combination ((↑u : R) - 1) * stable_sq n

theorem hidden_div (n : R) (u v : Rˣ) :
    u / v ∈ hidden n ↔ ↑u * stable n = ↑v * stable n := by
  rw [mem_hidden, ← v.isUnit.mul_right_inj, ← mul_assoc, ← Units.val_mul, mul_div_cancel]

/-- A character survives when the unobserved units act trivially. -/
def Survives (χ : MulChar R ℂ) (n : R) : Prop := ∀ u ∈ hidden n, χ ↑u = 1

theorem Survives.eq {χ : MulChar R ℂ} {n : R} (h : Survives χ n) (u v : Rˣ)
    (hu : ↑u * stable n = ↑v * stable n) : χ ↑u = χ ↑v := by
  have he := h _ ((hidden_div _ _ _).mpr hu)
  rw [← div_mul_cancel u v, Units.val_mul, map_mul, he, one_mul]

theorem survives_mul (χ : MulChar R ℂ) (n m : R) :
    Survives χ (n * m) ↔ Survives χ n ∧ Survives χ m := by
  constructor
  · intro h
    exact ⟨fun u hu ↦ h u (hidden_le n m hu),
      fun u hu ↦ h u (mul_comm m n ▸ hidden_le m n hu : u ∈ hidden (n * m))⟩
  rintro ⟨hn, hm⟩ u hu
  rw [hn.eq u (patch n u) (patch_spec n u).symm]
  apply hm
  rw [mem_hidden, stable_mul, ← mul_assoc] at hu
  rw [mem_hidden]
  change (↑u * stable n + (1 - stable n)) * stable m = _
  linear_combination hu

end TDCSG.Continuation.StableStride
