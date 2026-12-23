/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/

import TDCSG.Walls.DeletedPulseSharp
import TDCSG.Walls.DeletedPulseBounds

/-!
# Replay the one-loss thresholds and probe larger cutoffs and budgets

Run `lake env lean --run scripts/walls/DeletedPulse.lean`. Both sides of each proposed
threshold are tested. The extended families are experiments.
-/

open TDCSG.Walls.DeletedPulse
open TDCSG.Walls.EdgeCrossover (pulse)
open TDCSG.Walls.PulseDuration (errors)

example : Identifies 8 0 21 := (clean_iff (by decide) le_rfl).mpr le_rfl

example : ¬Identifies 8 0 20 := by
  rw [clean_iff (by decide) le_rfl]
  decide

example : Identifies 8 2 35 := (eight_iff (by decide)).mpr le_rfl

example : ¬Identifies 8 3 37 := by
  rw [eight_iff (by decide)]
  decide

-- Losing a one or an adjacent zero gives different records.
example : dropTick 1 (pulse 4 2 0) 1 ≠ dropTick 2 (pulse 4 2 0) 1 := by decide

-- The first and last ticks are both legal losses.
example : errors 5 (dropTick 0 (pulse 4 2 0)) (dropTick 5 (pulse 4 2 1)) = 0 := by decide

private def checkBoundary (K t L : ℕ) : IO Unit := do
  unless test K t L && !test K t (L - 1) do
    throw <| IO.userError s!"Failed at K={K}, t={t}, L={L}"
  IO.println s!"K={K}  t={t}  nominal={L}  observed={L - 1}"

def main : IO Unit := do
  for K in [4:9] do
    checkBoundary K 0 (clean K)
  for t in [1:4] do
    checkBoundary 8 t (eight t)
  IO.println "Experimental extensions"
  for K in [9:17] do
    checkBoundary K 0 (3 * K - K / 3 - 1)
  for t in [4:21] do
    checkBoundary 8 t (8 * t + 13)
