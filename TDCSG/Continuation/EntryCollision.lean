/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.EntryCollisionShift
public import TDCSG.Continuation.EntryCollisionNorm

/-!
# Two distinct stochastic stride laws can agree at a fixed calibrated entry

The reader knows the modulus, the two unit labels, the prescribed unit translations
and the rational weight. Even so the normalized ordinary entry can agree while
both its coefficient sequence and the full unordered spectrum differ.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TDCSG.Continuation.EntryCollision

open StableStride

/-- An ordinary reading collision with fixed calibration and different spectra. -/
def Collision (N w : ℕ) [NeZero N] (q : ℚ) : Prop :=
  ∃ x : (ZMod N)ˣ, ↑x = (w : ZMod N) ∧
  ∃ B C : Strides N, Extends B ∧ Extends C ∧ Stochastic B ∧ Stochastic C ∧
    (∃ j, B j (Pi.single x 1) 1 ≠ C j (Pi.single x 1) 1) ∧
    weighted B q (Pi.single x 1) 1 = weighted C q (Pi.single x 1) 1 ∧
    spectrum ℂ (weighted B q) ≠ spectrum ℂ (weighted C q)

variable {N d p r w k : ℕ} [NeZero N] [NeZero d] [NeZero p] [NeZero r]

theorem weighted_single (B : Law (ZMod N) (ZMod N)ˣ) (q : ℚ) (u : (ZMod N)ˣ) :
    weighted B.op q (Pi.single u 1) 1 =
    (1 - (q : ℂ) ^ N)⁻¹ * ∑ i ∈ range N, (q : ℂ) ^ (i + 1) * B.mass (↑(i + 1 : ℕ)) 1 u := by
  simp only [weighted, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Law.op_single]

/-- Cancellation at a rational argument with a prescribed ratio of the two unit counts. -/
theorem collision_of_shift (e : Split N d p r) (hp : p.Prime) (hr : r.Prime)
    (hpN : p ∣ N) (hrN : r ∣ N) (hw : w.Coprime N)
    (hd : d ∣ k) (hk : k < r) (hpk : p ∣ w + k) (hrk : w ≡ k [MOD r])
    (q : ℚ) (hq : 0 < q) (hq' : q < 1) (hscale : q ^ k * r.totient = p.totient)
    (j : ℕ) (h₁ : part d p r w j = 0) (h₂ : part d r p w j ≠ 0) :
    Collision N w q := by
  let u := ZMod.unitOfCoprime w hw
  have hu : ↑u = (w : ZMod N) := ZMod.coe_unitOfCoprime w hw
  have hwp := hw.of_dvd_right hpN
  have hwr := hw.of_dvd_right hrN
  let B := e.law e.right
  let C := e.law e.mid
  have hdiff (n : ℕ) : B.mass n 1 u - C.mass n 1 u =
      part d p r w n / p.totient - part d r p w n / r.totient :=
    difference e hp hr hwp hwr u hu n
  have hne : B.op j (Pi.single u 1) 1 ≠ C.op j (Pi.single u 1) 1 := by
    rw [Law.op_single, Law.op_single, Ne, Rat.cast_inj, ← sub_eq_zero, hdiff,
      h₁, zero_div, zero_sub, neg_eq_zero]
    exact div_ne_zero h₂ (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hr.pos).ne')
  refine ⟨u, hu, B.op, C.op, e.extends_units _, e.extends_units _, B.stochastic,
    C.stochastic, ⟨j, hne⟩, ?_, ?_⟩
  · rw [weighted_single, weighted_single]
    congr 1
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp only [← mul_sub, ← Rat.cast_sub, hdiff]
    simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
      mul_sub, ← mul_div_assoc, sum_sub_distrib]
    exact sub_eq_zero.mpr (weighted_parts q hd hpk hrk hwp hp hk hrN hpN (NeZero.pos N)
      (by exact_mod_cast hscale))
  · intro h
    have he := spectrum_recovery (e.extends_units e.right) (e.extends_units e.mid) hq hq' h.le
    exact hne (congrArg (fun D : Strides N ↦ D j (Pi.single u 1) 1) he)

/-- Three unit factors of sizes 2, 12 and 96, separated by three strides. -/
theorem collision_3783 : Collision 3783 2428 (1 / 2) := by
  refine collision_of_shift (k := 3) (crt (d := 3) (p := 13) (r := 97) (by decide)
    (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) _ (by norm_num) (by norm_num) ?_ 1843
    (by decide) ?_
  · rw [Nat.totient_prime (by decide : Nat.Prime 97), Nat.totient_prime (by decide : Nat.Prime 13)]
    norm_num
  · norm_num [part, contrast, Split.factor, Nat.ModEq, Nat.Coprime,
      Nat.totient_prime (by decide : Nat.Prime 3)]

/-- The first factor has modulus four. Both zero and two force it to average. -/
theorem collision_2716 : Collision 2716 101 (1 / 2) := by
  refine collision_of_shift (k := 4) (crt (d := 4) (p := 7) (r := 97) (by decide)
    (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) _ (by norm_num) (by norm_num) ?_ 1067
    (by decide) ?_
  · rw [Nat.totient_prime (by decide : Nat.Prime 97), Nat.totient_prime (by decide : Nat.Prime 7)]
    norm_num
  · have h : Nat.totient 4 = 2 := by
      rw [show 4 = 2 ^ 2 by decide, Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide)]
      norm_num
    norm_num [part, contrast, Split.factor, Nat.ModEq, Nat.Coprime, h]

end TDCSG.Continuation.EntryCollision
