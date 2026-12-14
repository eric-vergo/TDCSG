/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalCoverSupport

/-!
# Primitive conductors and the minimum loop-only degree
-/

@[expose] public section

open Filter Topology Finset ZMod Metric
open scoped Real

namespace TDCSG.Continuation.ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N] {x : ℂ}

variable {χ : DirichletCharacter ℂ N}

/-- Translation on the residue list, with the sign fixed by a positive loop. -/
theorem residue_twist (c : ZMod N → ℂ) (d j : ZMod N) :
    residue (twist c d) j = residue c (j + d) := by
  simp only [residue, invDFT_apply, twist, mul_add, AddChar.map_add_eq_mul,
    smul_eq_mul, mul_assoc]

theorem residue_primitive (hχ : χ.IsPrimitive) (j : ZMod N) :
    residue χ j = χ⁻¹ j * residue χ 1 := by
  simp only [residue, invDFT_apply', hχ.fourierTransform_eq_inv_mul_gaussSum, neg_neg,
    map_one, one_mul, smul_eq_mul]
  ring

theorem residue_one_ne (hχ : χ.IsPrimitive) : residue χ 1 ≠ 0 := by
  intro h
  have he := residue_inversion χ 1
  have hz (j : ZMod N) : residue χ j = 0 := by rw [residue_primitive hχ, h, mul_zero]
  simp [hz] at he

/-- Exactly the unit translates acquire poles. No Gauss norm evaluation is needed. -/
theorem primitive_support (hχ : χ.IsPrimitive) (j : ZMod N) :
    j ∈ support χ ↔ IsUnit j := by
  rw [mem_support, residue_primitive hχ, mul_ne_zero_iff, MulChar.apply_ne_zero_iff]
  exact and_iff_left (residue_one_ne hχ)

theorem primitive_count (hχ : χ.IsPrimitive) : (support χ).card = N.totient := by
  let e : (ZMod N)ˣ ≃ ↥(support χ) :=
    { toFun := fun a ↦ ⟨a, (primitive_support hχ _).mpr a.isUnit⟩
      invFun := fun a ↦ ((primitive_support hχ _).mp a.property).unit
      left_inv := fun _ ↦ Units.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, card_units_eq_totient]

/-- All multipliers obtained from unshifted logistic branches by negating their signs. -/
def purePhases (D : ℕ) [NeZero D] : Set ℂ :=
  Set.range fun j : ZMod D ↦ -stdAddChar j

theorem pure_norm {D : ℕ} [NeZero D] : ∀ a ∈ purePhases D, ‖a‖ = 1 := by
  rintro _ ⟨j, rfl⟩
  rw [norm_neg, norm_phase]

theorem mem_pure {D : ℕ} [NeZero D] {a : ℂ} : a ∈ purePhases D ↔ (-a) ^ D = 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [neg_neg, phase_pow_order]
  · intro h
    obtain ⟨i, _, hi⟩ :=
      (Complex.isPrimitiveRoot_exp D (NeZero.ne D)).eq_pow_of_pow_eq_one h
    refine ⟨(i : ZMod D), ?_⟩
    rw [← Complex.exp_nat_mul] at hi
    change -stdAddChar (i : ZMod D) = a
    rw [stdAddChar_apply, toCircle_natCast]
    rw [show 2 * (π : ℂ) * Complex.I * i / D = (i : ℂ) * (2 * (π : ℂ) * Complex.I / D) by ring,
      hi, neg_neg]

theorem pure_iff (c : ZMod N → ℂ) (hx : ‖x‖ < 1) (D : ℕ) [NeZero D] :
    Reads c x (purePhases D) ↔
      ∀ j ∈ support c, stdAddChar ((D : ZMod N) * j) = (-1 : ℂ) ^ D := by
  rw [reads_iff c hx pure_norm]
  refine forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_
  rw [mem_pure, ← neg_one_mul, mul_pow, phase_pow, mul_neg, AddChar.map_neg_eq_inv,
    ← div_eq_mul_inv, div_eq_one_iff_eq (norm_ne_zero_iff.mp
      ((norm_phase ((D : ZMod N) * j)).symm ▸ one_ne_zero)), eq_comm]

private theorem primitive_even (hχ : χ.IsPrimitive) {D : ℕ}
    (h : ∀ j ∈ support χ, stdAddChar ((D : ZMod N) * j) = (-1 : ℂ) ^ D) :
    Even D := by
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  have hp (j : ZMod N) (hj : IsUnit j) : stdAddChar ((D : ZMod N) * j) = -1 :=
    (h j ((primitive_support hχ j).mpr hj)).trans ho.neg_one_pow
  have hd : stdAddChar (D : ZMod N) = -1 := by simpa using hp 1 isUnit_one
  have ht : twist χ D = -(χ : ZMod N → ℂ) := by
    funext n
    rw [twist, Pi.neg_apply, mul_comm n]
    by_cases hn : IsUnit n
    · rw [hp n hn, neg_one_mul]
    · simp [MulChar.map_nonunit χ hn]
  have hu : IsUnit (1 + (D : ZMod N)) := by
    rw [← primitive_support hχ, mem_support, ← residue_twist, ht, residue, map_neg,
      Pi.neg_apply, neg_ne_zero]
    exact residue_one_ne hχ
  have hz : (D : ZMod N) * (1 + (D : ZMod N)) = 0 := by
    apply injective_stdAddChar
    rw [mul_add, mul_one, AddChar.map_add_eq_mul, hd, ← phase_pow, hd,
      ho.neg_one_pow, AddChar.map_zero_eq_one]
    norm_num
  rw [hu.mul_left_eq_zero.mp hz, AddChar.map_zero_eq_one] at hd
  norm_num at hd

/-- The minimum pure-loop degree, even for polynomial observations. -/
theorem pure_primitive (hχ : χ.IsPrimitive) (hx : ‖x‖ < 1) (D : ℕ) [NeZero D] :
    Reads χ x (purePhases D) ↔ N.lcm 2 ∣ D := by
  rw [pure_iff _ hx, Nat.lcm_dvd_iff]
  constructor
  · intro h
    have he := primitive_even hχ h
    have h₁ := h 1 ((primitive_support hχ _).mpr isUnit_one)
    rw [mul_one, he.neg_one_pow, ← AddChar.map_zero_eq_one (stdAddChar (N := N)),
      injective_stdAddChar.eq_iff, natCast_eq_zero_iff] at h₁
    exact ⟨h₁, even_iff_two_dvd.mp he⟩
  · rintro ⟨hn, hd⟩ j _
    rw [(natCast_eq_zero_iff D N).mpr hn, zero_mul, AddChar.map_zero_eq_one,
      (even_iff_two_dvd.mpr hd).neg_one_pow]

end

end TDCSG.Continuation.ThermalCover
