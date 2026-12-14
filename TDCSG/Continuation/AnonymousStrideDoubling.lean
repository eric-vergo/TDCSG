/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.AnonymousStride

/-!
# Odd doubling and its parity correction

The odd representatives are a monoid section of reduction. The whole
even part differs from this section by one commuting projection.
-/

@[expose] public section

noncomputable section

open Module

namespace TDCSG.Continuation.AnonymousStride

open StableStride

variable {M N : ℕ} [NeZero N]

/-- Multiplicative section whose residue modulo two is one. -/
def oddSection (h : Odd M) : ZMod M →* ZMod (2 * M) :=
  (ZMod.chineseRemainder (Nat.coprime_two_left.mpr h)).symm.toMonoidHom.comp
    ((1 : ZMod M →* ZMod 2).prod (MonoidHom.id (ZMod M)))

/-- Idempotent which keeps the odd component and discards the two component. -/
def discardTwo (h : Odd M) : ZMod (2 * M) :=
  (ZMod.chineseRemainder (Nat.coprime_two_left.mpr h)).symm (0, 1)

/-- The discard stride is the second representative of one modulo the odd level. -/
theorem discardTwo_eq (h : Odd M) : discardTwo h = 1 + (M : ZMod (2 * M)) := by
  let e := ZMod.chineseRemainder (Nat.coprime_two_left.mpr h)
  apply e.injective
  change e (e.symm (0, 1)) = e (1 + (M : ZMod (2 * M)))
  rw [e.apply_symm_apply, map_add, map_one, map_natCast]
  exact Prod.ext (by change (0 : ZMod 2) = 1 + (M : ZMod 2); rw [h.natCast_zmod_two]; decide)
    (by change (1 : ZMod M) = 1 + (M : ZMod M); simp)

/-- Even coefficients lose exactly the summand on the kernel of the discard
projection. The formula includes stride zero. -/
theorem doubling_correction (h : Odd M)
    (B : ZMod (2 * M) →* End ℂ (Space (ZMod (2 * M)))) (n : ℕ) :
    B (n : ZMod (2 * M)) =
      B (oddSection h (n : ZMod M)) -
        (if Even n then B (oddSection h (n : ZMod M)) * (1 - B (discardTwo h)) else 0) := by
  let e := ZMod.chineseRemainder (Nat.coprime_two_left.mpr h)
  have hodd : e (oddSection h (n : ZMod M)) = (1, (n : ZMod M)) :=
    e.apply_symm_apply _
  have hdiscard : e (discardTwo h) = (0, 1) := e.apply_symm_apply _
  have hn : e (n : ZMod (2 * M)) = ((n : ZMod 2), (n : ZMod M)) := map_natCast e _
  by_cases he : Even n
  · have hx : (n : ZMod (2 * M)) = oddSection h (n : ZMod M) * discardTwo h := by
      apply e.injective
      rw [hn, map_mul, hodd, hdiscard, he.natCast_zmod_two]
      simp
    rw [ite_eq_left he, hx, map_mul, mul_sub, mul_one, sub_sub_cancel]
  · have hx : (n : ZMod (2 * M)) = oddSection h (n : ZMod M) := by
      apply e.injective
      rw [hn, hodd, (Nat.not_even_iff_odd.mp he).natCast_zmod_two]
    rw [ite_eq_right he, hx, sub_zero]

/-- The descent agrees with the smaller law on each labelled matrix entry,
and the smaller ratio is the reduction of the original ratio. -/
theorem recover_reduction {B : ZMod N →* End ℂ (Space (ZMod N))}
    {D : ZMod M →* End ℂ (Space (ZMod M))} (h : Extends B) (g : Extends D)
    (hd : M ∣ N) (w : (ZMod N)ˣ) (v : (ZMod M)ˣ) (he : row B w = row D v) :
    ZMod.unitsMap hd w = v ∧ ∀ (j : ℕ) (x y : (ZMod N)ˣ),
      B (j : ZMod N) (Pi.single y 1) x =
        D (j : ZMod M) (Pi.single (ZMod.unitsMap hd y) 1) (ZMod.unitsMap hd x) := by
  have hcast (u : (ZMod N)ˣ) :
      (((u : ZMod N).val : ℕ) : ZMod M) = ZMod.unitsMap hd u := by
    rw [ZMod.unitsMap_val, ZMod.natCast_val]
  have hv := congrFun he ((w : ZMod N).val)
  simp only [row, ZMod.natCast_zmod_val, entry_unit h, hcast, entry_unit g, ite_true] at hv
  have hw : ZMod.unitsMap hd w = v := by
    by_contra hn
    simp [hn] at hv
  refine ⟨hw, fun j x y ↦ ?_⟩
  let u := x * (w / y)
  have hu : ZMod.unitsMap hd u = ZMod.unitsMap hd x * (v / ZMod.unitsMap hd y) := by
    rw [map_mul, map_div, hw]
  rw [entry_recover h w, entry_recover g v]
  simpa only [row, Nat.cast_mul, ZMod.natCast_zmod_val, hcast, hu, u] using
    congrFun he ((u : ZMod N).val * j)

end TDCSG.Continuation.AnonymousStride
