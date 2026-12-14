/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.HeatRecordDigits
public import TDCSG.Physics.HeatRecordPurity
public import TDCSG.Physics.HeatRecordWalk

/-!
# Gaussian records and polygon recognition

A single regular reference record suffices. The probes measure all ordered pairs,
and their values may equivalently be taken from calibrated odds or Gram purity.
-/

@[expose] public section

namespace TDCSG.Physics.HeatRecord

open Walls.ChordObserver

variable {t : ℝ}

/-- Nine equispaced samples compared with a known regular pentagon. -/
theorem five {X Y : Fin 5 → ℂ} (hX : Normalized X) (hY : Regular Y) (ht : 0 < t)
    (h : ∀ j : ℕ, 0 < j → j < 10 → heat X (j * t) = heat Y (j * t)) : Regular X := by
  have hn := hY.normalized (by decide)
  have he := (recovery hX hn ht).mp h
  rw [pentagon_iff_zeroValue hX, zeroValue, reading_eq he]
  exact (pentagon_iff_zeroValue hn).mp hY

/-- Twenty equispaced samples compared with a known regular heptagon. -/
theorem seven {X Y : Fin 7 → ℂ} (hX : Normalized X) (hY : Regular Y) (ht : 0 < t)
    (h : ∀ j : ℕ, 0 < j → j < 21 → heat X (j * t) = heat Y (j * t)) : Regular X := by
  have hn := hY.normalized (by decide)
  have he := (recovery hX hn ht).mp h
  have hω := Complex.isPrimitiveRoot_exp 3 (by decide)
  rw [heptagon_iff_zeroValue hX hω, zeroValue, reading_eq he]
  exact (heptagon_iff_zeroValue hn hω).mp hY

end TDCSG.Physics.HeatRecord
