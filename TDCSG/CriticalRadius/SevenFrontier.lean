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
set_option maxHeartbeats 15000000 in
-- Kernel reduction checks all seven switches on every row of this table.
private noncomputable def central : Table 8105000 :=
  frontierTable 8105000 7834922 2054935 30831

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks all seven switches on every row of this table.
private noncomputable def outer : Table 8105000 :=
  frontierTable 8105000 7777321 2263000 42025

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks all seven switches on every row of this table.
private noncomputable def bridge : Table 8105000 :=
  frontierTable 8105000 7823394 2098649 10993

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band0 : Covered 8105000 0 1115725 :=
  Covered.join
    (Covered.join
      (Covered.join
        (frontierArc 8105000 0 786880)
        (frontierArc 8105000 786880 890344))
      (frontierArc 8105000 890344 906924 via outer 1857))
    (Covered.join
      (Covered.join
        (frontierArc 8105000 906924 938972 via outer 1857)
        (frontierArc 8105000 938972 1009458))
      (frontierArc 8105000 1009458 1115725))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band1 : Covered 8105000 1115725 1740114 :=
  Covered.join
    (Covered.join
      (Covered.join
        (frontierArc 8105000 1115725 1226184)
        (frontierArc 8105000 1226184 1273580))
      (frontierArc 8105000 1273580 1379847))
    (Covered.join
      (Covered.join
        (frontierArc 8105000 1379847 1560500)
        (frontierArc 8105000 1560500 1666767))
      (frontierArc 8105000 1666767 1740114))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band2 : Covered 8105000 1740114 1893629 :=
  Covered.join
    (Covered.join
      (Covered.join
        (frontierArc 8105000 1740114 1755358 via central 6800)
        (frontierArc 8105000 1755358 1784264))
      (frontierArc 8105000 1784264 1789224 via outer 1173))
    (Covered.join
      (Covered.join
        (frontierArc 8105000 1789224 1824478 via outer 1173)
        (frontierArc 8105000 1824478 1851873 via outer 1173))
      (frontierArc 8105000 1851873 1893629 via central 2737))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band3 : Covered 8105000 1893629 1965941 :=
  Covered.join
    (Covered.join
      (frontierArc 8105000 1893629 1905293 via central 6244)
      (frontierArc 8105000 1905293 1924225 via outer 1345))
    (Covered.join
      (frontierArc 8105000 1924225 1956478 via outer 1345)
      (frontierArc 8105000 1956478 1965941 via outer 1345))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band4 : Covered 8105000 1965941 1980959 :=
  frontierArc 8105000 1965941 1980959

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band5 : Covered 8105000 1980959 2021539 :=
  Covered.join
    (Covered.join
      (frontierArc 8105000 1980959 1992039 via central 840)
      (frontierArc 8105000 1992039 2012494 via central 840))
    (frontierArc 8105000 2012494 2021539 via central 8120)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band6 : Covered 8105000 2021539 2027038 :=
  frontierArc 8105000 2021539 2027038

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band7 : Covered 8105000 2027038 2167930 :=
  Covered.join
    (Covered.join
      (Covered.join
        (frontierArc 8105000 2027038 2054684 via central 10527)
        (frontierArc 8105000 2054684 2084290 via central 0))
      (frontierArc 8105000 2084290 2095370))
    (Covered.join
      (Covered.join
        (frontierArc 8105000 2095370 2105166 via bridge 0)
        (frontierArc 8105000 2105166 2114634))
      (frontierArc 8105000 2114634 2167930 via central 7049))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band8 : Covered 8105000 2167930 2303272 :=
  Covered.join
    (Covered.join
      (Covered.join
        (frontierArc 8105000 2167930 2172871 via central 5801)
        (frontierArc 8105000 2172871 2189813 via central 8088))
      (frontierArc 8105000 2189813 2221294 via central 3981))
    (Covered.join
      (Covered.join
        (frontierArc 8105000 2221294 2225505 via central 3981)
        (frontierArc 8105000 2225505 2263373 via outer 0))
      (frontierArc 8105000 2263373 2303272 via outer 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band9 : Covered 8105000 2303272 2718887 :=
  Covered.join
    (Covered.join
      (Covered.join
        (frontierArc 8105000 2303272 2340043)
        (frontierArc 8105000 2340043 2446310))
      (frontierArc 8105000 2446310 2508820))
    (Covered.join
      (Covered.join
        (frontierArc 8105000 2508820 2608101)
        (frontierArc 8105000 2608101 2706761))
      (frontierArc 8105000 2706761 2718887 via outer 1163))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band10 : Covered 8105000 2718887 2812500 :=
  Covered.join
    (Covered.join
      (Covered.join
        (frontierArc 8105000 2718887 2735647 via outer 1163)
        (frontierArc 8105000 2735647 2745209 via outer 1163))
      (frontierArc 8105000 2745209 2755973 via central 10464))
    (Covered.join
      (Covered.join
        (frontierArc 8105000 2755973 2789849 via central 10464)
        (frontierArc 8105000 2789849 2796925 via central 661))
      (frontierArc 8105000 2796925 2812500))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band11 : Covered 8105000 2812500 3179690 :=
  Covered.join
    (Covered.join
      (Covered.join
        (frontierArc 8105000 2812500 2816962 via bridge 445)
        (frontierArc 8105000 2816962 2925450))
      (frontierArc 8105000 2925450 3106103))
    (Covered.join
      (Covered.join
        (frontierArc 8105000 3106103 3137068)
        (frontierArc 8105000 3137068 3162770 via central 4730))
      (frontierArc 8105000 3162770 3179690 via central 8279))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Kernel reduction checks the subarcs and local tables in this band.
private theorem band12 : Covered 8105000 3179690 3533780 :=
  Covered.join
    (Covered.join
      (frontierArc 8105000 3179690 3234790 via outer 1273)
      (frontierArc 8105000 3234790 3252526 via outer 1273))
    (Covered.join
      (frontierArc 8105000 3252526 3358793)
      (frontierArc 8105000 3358793 3533780))

private theorem sector : Covered 8105000 0 3533780 :=
  Covered.join
    (Covered.join
      (Covered.join
        (Covered.join
          band0
          band1)
        (Covered.join
          band2
          band3))
      (Covered.join
        (Covered.join
          band4
          band5)
        band6))
    (Covered.join
      (Covered.join
        (Covered.join
          band7
          band8)
        band9)
      (Covered.join
        (Covered.join
          band10
          band11)
        band12))

/-- Every seed on the indicated order-seven sector lies in a finite switch trap. -/
theorem sector_traps :
    ∀ z : ℂ, ‖z‖ = (1.621 : ℝ) / 2 → 0.9 * (1.621 / 2) ≤ z.re → 0 ≤ z.im →
      ∃ S : Set ℂ, S.Finite ∧ z ∈ S ∧ ∀ x ∈ S, ∀ k : ℕ, k < 7 →
        ‖zeta 7 ^ k - x‖ ≤ 1.621 / 2 → zeta 7 ^ k - x ∈ S := by
  intro z hz hx hy
  have h₁ : scale * ‖z‖ = (8105000 : ℕ) := by rw [hz]; norm_num [scale]
  have h₂ : (scale : ℝ) * z.im ≤ (3533780 : ℕ) := by
    have he := Complex.sq_norm_sub_sq_re z
    rw [hz] at he
    norm_num [scale]
    nlinarith
  have hs := sector z h₁ (by linarith)
    (by simp only [CharP.cast_eq_zero]; positivity) h₂
  rw [hz] at hs
  exact hs

/-- A strict lower bound certified by the order-seven boundary sector. -/
theorem frontier_lt_criticalRadius : 1.621 < criticalRadius 7 :=
  lt_criticalRadius_of_sector_traps (by norm_num) sector_traps

end TDCSG.Seven
