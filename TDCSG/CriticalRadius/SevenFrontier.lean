/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SevenFrontierReduction
public import TDCSG.CriticalRadius.SevenFrontierCheck
meta import TDCSG.CriticalRadius.SevenFrontierArithmetic
import TDCSG.CriticalRadius.SevenFrontierGenerate

/-!
# A strict lower bound for the critical radius at order seven

The closed intervals below cover a little more than the normalized boundary sector.
Each line supplies a finite trap for all seeds in its interval. Dividing by ten
million converts the integer radial and vertical coordinates into folded units.
-/

public section

open TDCSG.CriticalRadius.FoldedWalk (zeta)

namespace TDCSG.Seven

open Frontier

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band0 : Covered 8075000 0 1722304 :=
  Covered.join
    (Covered.join
      (Covered.join
        (frontierArc 8075000 0 818660)
        (frontierArc 8075000 818660 901916))
      (Covered.join
        (frontierArc 8075000 901916 1124879)
        (frontierArc 8075000 1124879 1318228)))
    (Covered.join
      (Covered.join
        (frontierArc 8075000 1318228 1376103)
        (frontierArc 8075000 1376103 1591662))
      (frontierArc 8075000 1591662 1722304))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band1 : Covered 8075000 1722304 1808807 :=
  Covered.join
    (Covered.join
      (frontierArc 8075000 1722304 1776059)
      (frontierArc 8075000 1776059 1797014))
    (Covered.join
      (frontierArc 8075000 1797014 1805489)
      (frontierArc 8075000 1805489 1808807))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band2 : Covered 8075000 1808807 1883403 :=
  frontierArc 8075000 1808807 1883403

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band3 : Covered 8075000 1883403 1924797 :=
  frontierArc 8075000 1883403 1924797

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band4 : Covered 8075000 1924797 1978406 :=
  frontierArc 8075000 1924797 1978406

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band5 : Covered 8075000 1978406 2007456 :=
  frontierArc 8075000 1978406 2007456

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band6 : Covered 8075000 2007456 2068565 :=
  frontierArc 8075000 2007456 2068565

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band7 : Covered 8075000 2068565 2115520 :=
  Covered.join
    (frontierArc 8075000 2068565 2088935)
    (frontierArc 8075000 2088935 2115520)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band8 : Covered 8075000 2115520 2190149 :=
  frontierArc 8075000 2115520 2190149

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band9 : Covered 8075000 2190149 2216404 :=
  Covered.join
    (frontierArc 8075000 2190149 2207372)
    (frontierArc 8075000 2207372 2216404)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band10 : Covered 8075000 2216404 2715374 :=
  Covered.join
    (Covered.join
      (frontierArc 8075000 2216404 2241491)
      (frontierArc 8075000 2241491 2313869))
    (Covered.join
      (frontierArc 8075000 2313869 2522025)
      (frontierArc 8075000 2522025 2715374))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band11 : Covered 8075000 2715374 2743957 :=
  frontierArc 8075000 2715374 2743957

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band12 : Covered 8075000 2743957 2786175 :=
  frontierArc 8075000 2743957 2786175

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band13 : Covered 8075000 2786175 3106746 :=
  Covered.join
    (frontierArc 8075000 2786175 2891187)
    (frontierArc 8075000 2891187 3106746)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band14 : Covered 8075000 3106746 3161325 :=
  frontierArc 8075000 3106746 3161325

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band15 : Covered 8075000 3161325 3206246 :=
  frontierArc 8075000 3161325 3206246

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks seven switches per row for each arc.
private theorem band16 : Covered 8075000 3206246 3520700 :=
  frontierArc 8075000 3206246 3520700

private theorem sector : Covered 8075000 0 3520700 :=
  Covered.join
    (Covered.join
      (Covered.join
        (Covered.join
          (Covered.join
            band0
            band1)
          band2)
        (Covered.join
          band3
          band4))
      (Covered.join
        (Covered.join
          band5
          band6)
        (Covered.join
          band7
          band8)))
    (Covered.join
      (Covered.join
        (Covered.join
          band9
          band10)
        (Covered.join
          band11
          band12))
      (Covered.join
        (Covered.join
          band13
          band14)
        (Covered.join
          band15
          band16)))

/-- Every seed on the indicated order-seven sector lies in a finite switch trap. -/
theorem sector_traps :
    ∀ z : ℂ, ‖z‖ = (1.615 : ℝ) / 2 → 0.9 * (1.615 / 2) ≤ z.re → 0 ≤ z.im →
      ∃ S : Set ℂ, S.Finite ∧ z ∈ S ∧ ∀ x ∈ S, ∀ k : ℕ, k < 7 →
        ‖zeta 7 ^ k - x‖ ≤ 1.615 / 2 → zeta 7 ^ k - x ∈ S := by
  intro z hz hx hy
  have h₁ : scale * ‖z‖ = (8075000 : ℕ) := by rw [hz]; norm_num [scale]
  have h₂ : (scale : ℝ) * z.im ≤ (3520700 : ℕ) := by
    have he := Complex.sq_norm_sub_sq_re z
    rw [hz] at he
    norm_num [scale]
    nlinarith
  have hs := sector z h₁ (by linarith) (by simp only [CharP.cast_eq_zero]; positivity) h₂
  rw [hz] at hs
  exact hs

/-- A strict lower bound certified by the order-seven boundary sector. -/
theorem frontier_lt_criticalRadius : 1.615 < criticalRadius 7 :=
  lt_criticalRadius_of_sector_traps (by norm_num) sector_traps

end TDCSG.Seven
