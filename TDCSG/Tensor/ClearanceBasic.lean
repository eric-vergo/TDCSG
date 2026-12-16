/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.CapacitySynthesisBasic

/-! # Endpoint clearance for exact singleton recovery -/

@[expose] public noncomputable section

open Set TDCSG.Tiling TDCSG.Tiling.Distance

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance

variable {m k : ℕ} {z : Fin m × Site → ℂ} {S : Set ℂ} {ε : ℝ}

/-- Both sides of the specified affine cut have clearance at least `ε`.
The unit normal makes this a bound in the Euclidean metric. -/
def Witness (z : Fin m × Site → ℂ) (θ h : ℝ) (w b : Word m) (ε : ℝ) : Prop :=
  ∀ p, (p ∈ oriented w b → h + ε ≤ proj θ (z p)) ∧
    (p ∉ oriented w b → proj θ (z p) ≤ h - ε)

/-- One normalized encoder, with a separate cut allowed for each occupied word. -/
def EncodesWith (z : Fin m × Site → ℂ) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ V : Fin k → Word m → ℂ, IsCode V ∧
    (∀ i w, V i w ≠ 0 → ∃ θ h b, Witness z θ h w b ε) ∧ ∀ t, Recoverable V {t}

/-- The endpoints are chosen once, with the same grouping for all cuts. -/
def FitsWith (S : Set ℂ) (m k : ℕ) (ε : ℝ) : Prop :=
  ∃ z : Fin m × Site → ℂ, Function.Injective z ∧ (∀ x, z x ∈ S) ∧ EncodesWith z k ε

theorem Witness.strict {θ h : ℝ} {w b : Word m} (hw : Witness z θ h w b ε) (he : 0 < ε) :
    StrictCut z θ h w b := fun p ↦
  ⟨fun hp ↦ lt_of_lt_of_le (by linarith) ((hw p).1 hp),
    fun hp ↦ lt_of_le_of_lt ((hw p).2 hp) (by linarith)⟩

theorem EncodesWith.encodes (hz : EncodesWith z k ε) (he : 0 < ε) : Encodes z k := by
  obtain ⟨V, hc, hs, hr⟩ := hz
  refine ⟨V, hc, fun i w hi ↦ ?_, hr⟩
  obtain ⟨θ, h, b, hw⟩ := hs i w hi
  exact ⟨θ, h, b, (hw.strict he).above_eq⟩

theorem FitsWith.fits (hs : FitsWith S m k ε) (he : 0 < ε) : Fits S m k := by
  obtain ⟨z, hi, hz, hw⟩ := hs
  exact ⟨z, hi, hz, hw.encodes he⟩

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.Clearance
