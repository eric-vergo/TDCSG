/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, Claude
-/
module

public import TDCSG.CriticalRadius.Eight
public import TDCSG.CriticalRadius.Ten
public import TDCSG.CriticalRadius.Twelve
public import TDCSG.InfiniteOrder.Certificate

/-!
# Exact arithmetic for the orders 5, 8, 10 and 12

The models of `TDCSG.InfiniteOrder.Model` for the rotations of order `5` and `10`, on the ring
`ℤ[ζ₅]` with real numbers in `ℤ[φ]`, and for the orders `8` and `12`, on `ℤ[ζₙ]` with real numbers
in `ℤ[√2]` and `ℤ[√3]`.

## Main definitions

* `TDCSG.InfiniteOrder.modelFive`, `TDCSG.InfiniteOrder.modelTen`: the models on
  `TDCSG.Five.Cyc`.
* `TDCSG.InfiniteOrder.modelEight`, `TDCSG.InfiniteOrder.modelTwelve`: the models on
  `TDCSG.CycQ 2` and `TDCSG.CycQ 3`.
-/

@[expose] public section

open Complex
open scoped Real goldenRatio

namespace TDCSG.InfiniteOrder

/-! ### The ring `ℤ[ζ₅]` -/

/-- The model of the rotations of order `n` on `ℤ[ζ₅]`, given the rotation. -/
noncomputable def Model.golden {n : ℕ} (rot : Five.Cyc → Five.Cyc)
    (h : ∀ v, Five.Cyc.embed (rot v) = exp (-(2 * π * I / n)) * Five.Cyc.embed v) :
    Model n Five.Cyc where
  θ := φ
  embed := Five.Cyc.embed
  int k := ⟨k, 0, 0, 0⟩
  smul k v := k • v
  rot := rot
  lin V p := Five.Cyc.linePt V p.1 p.2
  nsq v :=
    let y := Five.Cyc.mul v (Five.Cyc.conj v)
    (y.c0, -y.c2)
  nonneg p := Five.nonnegCheck p.1 p.2
  irrational := Real.goldenRatio_irrational
  embed_add := Five.Cyc.embed_add
  embed_sub := Five.Cyc.embed_sub
  embed_int k := by simp [Five.Cyc.embed]
  embed_smul := Five.Cyc.embed_smul
  embed_rot := h
  embed_lin V p := Five.Cyc.embed_linePt V p.1 p.2
  val_nsq v := by
    rw [Five.Cyc.norm_embed_sq]
    · push_cast; ring
    · simp only [Five.Cyc.mul, Five.Cyc.conj, Five.Cyc.mulZeta, Five.Cyc.add_def,
        Five.Cyc.smul_def]
      ring
    · simp only [Five.Cyc.mul, Five.Cyc.conj, Five.Cyc.mulZeta, Five.Cyc.add_def,
        Five.Cyc.smul_def]
      ring
  nonneg_sound _ := Five.nonneg_of_nonnegCheck

/-- The model of the rotations of order `5`. -/
noncomputable def modelFive : Model 5 Five.Cyc :=
  .golden Five.Cyc.mulZetaInv Five.Cyc.pentagon_isSound.embed_rot

/-- The model of the rotations of order `10`. -/
noncomputable def modelTen : Model 10 Five.Cyc := .golden Ten.rot Ten.model_isSound.embed_rot

/-! ### The rings `ℤ[ζ₈]` and `ℤ[ζ₁₂]` -/

/-- The model of the rotations of order `n` on `ℤ[ζₙ]`, for `n = 8, 12` and `m = 2, 3`. -/
noncomputable def Model.quadratic {n m : ℕ} {ζ : ℂ} (hζ : CycQ.IsRoot n m ζ)
    (hm : Irrational √(m : ℝ)) : Model n (CycQ m) where
  θ := √(m : ℝ)
  embed := CycQ.embed ζ
  int := CycQ.ofInt
  smul := CycQ.smul
  rot := CycQ.mulZetaInv
  lin V p := CycQ.ofQuad ⟨p.1, p.2⟩ * V
  nsq v :=
    let y := v * CycQ.conj v
    (y.c0, -y.c3)
  nonneg p := Quad.nonneg (⟨p.1, p.2⟩ : Quad m)
  irrational := hm
  embed_add := CycQ.embed_add
  embed_sub := CycQ.embed_sub
  embed_int := CycQ.embed_ofInt
  embed_smul := CycQ.embed_smul
  embed_rot v := by
    have h : exp (-(2 * π * I / n)) * ζ = 1 := by
      rw [← hζ.exp_eq, ← exp_add, neg_add_cancel, exp_zero]
    have h' : exp (-(2 * π * I / n)) = CycQ.zetaInv m ζ := by
      linear_combination CycQ.zetaInv m ζ * h - exp (-(2 * π * I / n)) * hζ.mul_zetaInv
    rw [CycQ.embed_mulZetaInv hζ, h']
  embed_lin V p := by
    rw [CycQ.embed_mul hζ, CycQ.embed_ofQuad hζ, Quad.toReal]
  val_nsq v := by
    have hq : (v * CycQ.conj v).toQuad? =
        some ⟨(v * CycQ.conj v).c0, -(v * CycQ.conj v).c3⟩ := by
      rw [CycQ.toQuad?, ite_eq_left]
      simp only [CycQ.conj, CycQ.mulZeta, CycQ.mulZetaInv, CycQ.smul, CycQ.ofInt, HMul.hMul,
        HAdd.hAdd, Mul.mul, Add.add]
      constructor <;> simp only [Int.add_def, Int.mul_def] <;> ring
    have h := CycQ.embed_of_toQuad? hζ hq
    rw [CycQ.embed_mul hζ, CycQ.embed_conj hζ, mul_conj', Quad.toReal] at h
    exact_mod_cast h.symm
  nonneg_sound _ h := Quad.nonneg_toReal h

/-- The model of the rotations of order `8`. -/
noncomputable def modelEight : Model 8 (CycQ 2) :=
  .quadratic Eight.isRoot_zeta (by exact_mod_cast irrational_sqrt_two)

/-- The model of the rotations of order `12`. -/
noncomputable def modelTwelve : Model 12 (CycQ 3) :=
  .quadratic Twelve.isRoot_zeta (Nat.Prime.irrational_sqrt (by norm_num))

end TDCSG.InfiniteOrder

end
