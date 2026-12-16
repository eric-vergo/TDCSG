/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tensor.SeparatedMasks
public import TDCSG.Tiling.PatternSynthesisBasic

/-! # Affine cuts with local reversal of partition sides -/

@[expose] public section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

/-- Choose a crossing partition per copy and reverse its two sides where the flag is true. -/
def oriented {m : ℕ} (v b : Word m) : Set (Fin m × Site) :=
  copyCut fun j ↦ if b j then (Laminar.CrossingExample.cut (v j))ᶜ
    else Laminar.CrossingExample.cut (v j)

/-- One affine half-plane realizes the word with some choice of local side reversals. -/
def Realizable {m : ℕ} (z : Fin m × Site → ℂ) (v : Word m) : Prop :=
  ∃ θ h b, above z θ h = oriented v b

/-- The two-choice partition menu of the plane cuts is exactly the mechanical table. -/
def ExactMenu {m : ℕ} (z : Fin m × Site → ℂ) : Prop :=
  ∀ v, Realizable z v ↔ ∃ i : Fin (2 * m), v = Tiling.PatternSynthesis.row i

/-- Each site lies strictly on its designated side of the affine line. -/
def StrictCut {m : ℕ} (z : Fin m × Site → ℂ) (θ h : ℝ) (v b : Word m) : Prop :=
  ∀ p, (p ∈ oriented v b → h < proj θ (z p)) ∧
    (p ∉ oriented v b → proj θ (z p) < h)

/-- The exact menu and its strict witnesses persist in an open set of placements. -/
def StableMenu {m : ℕ} (z : Fin m × Site → ℂ) : Prop :=
  ∃ U : Set (Fin m × Site → ℂ), IsOpen U ∧ z ∈ U ∧
    (∀ y ∈ U, Function.Injective y ∧ ExactMenu y) ∧
    ∀ i : Fin (2 * m), ∃ θ h b, ∀ y ∈ U, StrictCut y θ h (Tiling.PatternSynthesis.row i) b

end TDCSG.Tensor.CrossingPower.CutSynthesis
