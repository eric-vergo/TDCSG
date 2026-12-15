/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SensorBlocks

/-!
# Three directed disk acquisitions before packing

The decoder uses the register endpoints and the fixed marks. Each acquisition gets
its own disk pair, with the left order equal to the selected prime.
-/

@[expose] public section

open TDCSG.Continuation.CyclicSensor TDCSG.Physics.SpinMask
open TDCSG.Continuation.CyclicSensor.Triangle

namespace TDCSG.Physics.SensorBlocks

noncomputable section

variable {p M : ℕ} [NeZero p]

/-- Recover a unit label from a registered endpoint. Off the unit ticks the value
is arbitrary and is never used in the decoding guarantee. -/
def decode : ℂ → (ZMod p)ˣ :=
  Function.invFun fun x : (ZMod p)ˣ ↦ tick (x : ZMod p)

theorem decode_tick (x : (ZMod p)ˣ) : decode (tick (x : ZMod p)) = x :=
  Function.leftInverse_invFun (f := fun y : (ZMod p)ˣ ↦ tick (y : ZMod p))
    (fun _ _ h ↦ Units.ext (tick_injective h)) x

/-- Compare the observed unit site with the input mark and read the deck shift. -/
def comparison (D : Detector (ZMod p)ˣ M) (w : Word) (B : (ZMod p)ˣ ⧸ D.deck) : D.deck :=
  let y := (eval p 2 1 w).1 (tick (D.mark B : ZMod p))
  D.difference (decode y * (D.mark B)⁻¹) B

/-- One acquisition, without the stride as an input to the decoder. -/
def measured (D : Detector (ZMod p)ˣ M) (w : Word) : D.deck := by
  classical
  letI := Fintype.ofFinite ((ZMod p)ˣ ⧸ D.deck)
  exact ∏ B, comparison D w B

theorem comparison_eq {D : Detector (ZMod p)ˣ M} {g : (ZMod p)ˣ} {w : Word}
    (hw : Carries D g w) (B : (ZMod p)ˣ ⧸ D.deck) :
    comparison D w B = D.difference g B := by
  simp only [comparison, hw B, decode_tick, mul_inv_cancel_right]

theorem measured_eq {D : Detector (ZMod p)ˣ M} {g : (ZMod p)ˣ} {w : Word}
    (hw : Carries D g w) : measured D w = D.reading g := by
  change measured D w = D.output g
  simp only [measured, Detector.output, comparison_eq hw]

/-- A multiplicative phase error at a single marked comparison, with the same
registered word and the same endpoints. -/
def disturbed (D : Detector (ZMod p)ˣ M) (w : Word) (A : (ZMod p)ˣ ⧸ D.deck)
    (e : D.deck) : D.deck := by
  classical
  letI := Fintype.ofFinite ((ZMod p)ˣ ⧸ D.deck)
  exact ∏ B, (if B = A then e else 1) * comparison D w B

theorem phase_error {D : Detector (ZMod p)ˣ M} {g : (ZMod p)ˣ} {w : Word}
    (hw : Carries D g w) (A : (ZMod p)ˣ ⧸ D.deck) (e : D.deck) :
    disturbed D w A e = D.reading g ↔ e = 1 := by
  rw [← measured_eq hw]
  simp only [disturbed, measured, Finset.prod_mul_distrib]
  simp

theorem index31 : deck31.deck.index = 2 := by
  rw [deck31, Detector.ofOrder_index, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime (by decide)]

theorem index43 : deck43.deck.index = 2 := by
  rw [deck43, Detector.ofOrder_index, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime (by decide)]

theorem index71 : deck71.deck.index = 2 := by
  rw [deck71, Detector.ofOrder_index, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime (by decide)]

/-- The two marks at each prime move under the same word on their circle. -/
def Transports (x : (ZMod level)ˣ) (u v w : Word) : Prop :=
  Carries deck31 (ZMod.unitsMap (by decide) x) u ∧
  Carries deck43 (ZMod.unitsMap (by decide) x) v ∧
  Carries deck71 (ZMod.unitsMap (by decide) x) w

/-- Three acquisitions, each with two observed marked comparisons. -/
theorem triangle (x : (ZMod level)ˣ) :
    ∃ u v w : Word, u.length + v.length + w.length = 15 ∧ Transports x u v w ∧
      (measured deck31 u, measured deck43 v, measured deck71 w) = physical x := by
  obtain ⟨u, hu, ha⟩ := acquire deck31 index31 (ZMod.unitsMap (by decide) x)
  obtain ⟨v, hv, hb⟩ := acquire deck43 index43 (ZMod.unitsMap (by decide) x)
  obtain ⟨w, hw, hc⟩ := acquire deck71 index71 (ZMod.unitsMap (by decide) x)
  refine ⟨u, v, w, by omega, ⟨ha, hb, hc⟩, ?_⟩
  rw [measured_eq ha, measured_eq hb, measured_eq hc]
  rfl

private theorem reduce_neg {d : ℕ} [NeZero d] (h : d ∣ level) :
    ZMod.unitsMap h (-1) = -1 := by
  rw [ZMod.unitsMap_def, Units.map_neg_one]

/-- Global reversal costs all fifteen blocks when transporting the marks, despite
having the same three measured products as identity. -/
theorem reversal_cost : physical (-1) = physical 1 ∧
    ∀ u v w, Transports (-1) u v w → 15 ≤ u.length + v.length + w.length := by
  constructor
  · rw [map_one]
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change (↑(deck31.output (ZMod.unitsMap (by decide) (-1 : (ZMod level)ˣ))) : (ZMod 31)ˣ) = 1
      rw [Detector.coe_output, index31, reduce_neg, neg_sq, one_pow]
    · change (↑(deck43.output (ZMod.unitsMap (by decide) (-1 : (ZMod level)ˣ))) : (ZMod 43)ˣ) = 1
      rw [Detector.coe_output, index43, reduce_neg, neg_sq, one_pow]
    · change (↑(deck71.output (ZMod.unitsMap (by decide) (-1 : (ZMod level)ˣ))) : (ZMod 71)ˣ) = 1
      rw [Detector.coe_output, index71, reduce_neg, neg_sq, one_pow]
  · intro u v w h
    let : Fact (Nat.Prime 31) := ⟨by decide⟩
    let : Fact (Nat.Prime 43) := ⟨by decide⟩
    let : Fact (Nat.Prime 71) := ⟨by decide⟩
    simp only [Transports, reduce_neg] at h
    have ha := (sharp deck31 index31 (-1) (by decide)).2 u h.1
    have hb := (sharp deck43 index43 (-1) (by decide)).2 v h.2.1
    have hc := (sharp deck71 index71 (-1) (by decide)).2 w h.2.2
    omega

end

end TDCSG.Physics.SensorBlocks
