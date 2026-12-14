/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StableStrideRank
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The surviving period and primitive coefficient

The additive order of the stable idempotent supplies the remaining period
directly from the cycle. The kernel criterion for the conductor therefore
identifies the coefficient without decomposing the ring into local factors.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace TDCSG.Continuation.StableStride

variable {N : ℕ} [NeZero N]

/-- The period of the additive generator of the stable image. -/
def period (n : ZMod N) := addOrderOf (stable n)

theorem period_dvd (n : ZMod N) : period n ∣ N := by
  simpa only [period, ZMod.card] using addOrderOf_dvd_card (x := stable n)

theorem card_image (n : ZMod N) : Nat.card (image n) = period n := by
  have he : image n = (AddSubgroup.zmultiples (stable n) : Set (ZMod N)) := by
    ext y
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      exact ⟨k, by simp [zsmul_eq_mul, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by simp [zsmul_eq_mul, mul_comm]⟩
  rw [he]
  exact Nat.card_zmultiples (stable n)

theorem restrict_eq (n x y : ZMod N) :
    x * stable n = y * stable n ↔
      ZMod.castHom (period_dvd n) (ZMod (period n)) x =
        ZMod.castHom (period_dvd n) (ZMod (period n)) y := by
  rw [← sub_eq_zero, ← sub_mul, ← sub_eq_zero (a := ZMod.castHom _ _ x), ← map_sub]
  generalize x - y = t
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff, period,
    addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem hidden_eq_ker (n : ZMod N) : hidden n = (ZMod.unitsMap (period_dvd n)).ker := by
  ext u
  rw [mem_hidden, MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, Units.val_one]
  simpa only [one_mul, map_one, ZMod.castHom_apply] using restrict_eq n ↑u 1

/-- The maximal rank at a measured stride is the totient of its eventual image size. -/
theorem cycle_rank (n : ZMod N) :
    finrank ℂ (range (action (ZMod N) n)) = (Nat.card (image n)).totient := by
  have : NeZero (period n) := ⟨(addOrderOf_pos (stable n)).ne'⟩
  rw [action_rank, hidden_eq_ker, card_image,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
      (ZMod.unitsMap_surjective (period_dvd n))).toEquiv, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient]

theorem survives_iff (χ : DirichletCharacter ℂ N) (n : ZMod N) :
    Survives χ n ↔ χ.conductor ∣ period n := by
  rw [← χ.mem_conductorSet_iff_conductor_dvd (period_dvd n), χ.mem_conductorSet_iff,
    DirichletCharacter.factorsThrough_iff_ker_unitsMap (period_dvd n), Survives, hidden_eq_ker]
  simp only [IsConcreteLE.le_iff, MonoidHom.mem_ker, ← Units.val_eq_one, MulChar.coe_toUnitHom]

theorem unit_of_period (n : ZMod N) {d : ℕ} (hd : d ∣ N) :
    IsUnit (ZMod.castHom hd (ZMod d) n) ↔ d ∣ period n := by
  let r := ZMod.castHom hd (ZMod d)
  constructor
  · intro hu
    have he : r (stable n) = 1 := by
      have hs : IsUnit (r (stable n)) := by rw [stable, map_pow]; exact hu.pow _
      exact hs.mul_left_cancel (by rw [← map_mul, stable_sq, mul_one])
    have hz : (period n : ℕ) • stable n = 0 := addOrderOf_nsmul_eq_zero _
    have hv := congrArg r hz
    rwa [map_nsmul, he, map_zero, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hv
  · intro h
    have he := (restrict_eq n (stable n) 1).mp (by rw [stable_sq, one_mul])
    have hv := congrArg (ZMod.castHom h (ZMod d)) he
    rw [map_one, map_one, ← RingHom.comp_apply, ZMod.castHom_comp, stable, map_pow] at hv
    exact IsUnit.of_pow_eq_one hv (depth_pos _).ne'

/-- The coefficient on each line belongs to the inducing primitive character. -/
theorem coefficient_primitive (χ : DirichletCharacter ℂ N) (n : ZMod N) :
    coefficient χ n = χ.primitiveCharacter (ZMod.castHom χ.conductor_dvd_level
      (ZMod χ.conductor) n) := by
  by_cases h : χ.conductor ∣ period n
  · rw [coefficient_of_lift χ ((survives_iff χ n).mpr h) _ (lift_spec n)]
    have he := congrArg (ZMod.castHom h (ZMod χ.conductor))
      ((restrict_eq n ↑(lift n) n).mp (lift_spec n))
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, ZMod.castHom_comp] at he
    rw [← he, ZMod.castHom_apply, ← DirichletCharacter.changeLevel_eq_cast_of_dvd
      χ.primitiveCharacter χ.conductor_dvd_level, χ.changeLevel_primitiveCharacter]
  rw [coefficient, ite_eq_right (mt (survives_iff χ n).mp h),
    MulChar.map_nonunit _ (mt (unit_of_period n χ.conductor_dvd_level).mp h)]

/-- Evaluation at any natural stride, including zero and nonunits. -/
theorem primitive_wave (χ : DirichletCharacter ℂ N) (n : ℕ) :
    action (ZMod N) n (wave χ) = χ.primitiveCharacter n • wave χ := by
  rw [action_wave, coefficient_primitive, map_natCast]

end TDCSG.Continuation.StableStride
