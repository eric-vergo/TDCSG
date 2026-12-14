/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing.FourierOrbit
import Std.Data.HashSet

/-!
# Exact Fourier orbit examples and square lift experiment

The examples apply the public orbit theorems at actual positive widths. The
experiment enumerates the signed-permutation lift of the six-site chart in its
rational coordinates. Exponents are measured in eighth roots of unity.
-/

open TDCSG.Smoothing TDCSG.Smoothing.FourierOrbit

example :
    (forwardOrbit (turns 2 (1 / endpointLogOdds) 3 false)
      (turns 2 (1 / endpointLogOdds) 3 true) ((triangleAtCenter true).vertex 0)).ncard = 3 := by
  have hw := div_mul_cancel₀ (1 : ℝ) endpointLogOdds_pos.ne'
  rw [orbit_triangleAtCenter hw true false true 0, ncard_triangleAtCenter]

example :
    let h := (3 / 2) / endpointLogOdds
    (forwardOrbit (turns (5 / 2) h 3 true)
      (turns (5 / 2) h 3 false) (trianglesAtEdge.vertex 1)).ncard = 4 := by
  dsimp
  have hw := div_mul_cancel₀ (3 / 2 : ℝ) endpointLogOdds_pos.ne'
  rw [orbit_trianglesAtEdge hw true false 1, ncard_trianglesAtEdge]

example :
    let h := (3 / 4) / endpointLogOdds
    (forwardOrbit (turns 1 h 3 false)
      (turns 1 h 3 false) (trianglesAtVertex.vertex 2)).ncard = 5 := by
  dsimp
  have hw := div_mul_cancel₀ (3 / 4 : ℝ) endpointLogOdds_pos.ne'
  rw [orbit_trianglesAtVertex hw false false 2, ncard_trianglesAtVertex]

example :
    let h := 1 / endpointLogOdds
    (forwardOrbit (turns (3 / 2) h 4 true)
      (turns (3 / 2) h 4 true) (squaresAtEdge.vertex 3)).ncard = 6 := by
  dsimp
  have hw := div_mul_cancel₀ (1 : ℝ) endpointLogOdds_pos.ne'
  rw [orbit_squaresAtEdge_orderFour hw true true 3, ncard_squaresAtEdge]

example :
    let h := 2 / (endpointLogOdds + threeQuarterLogOdds)
    let a := 1 / 2 + h * threeQuarterLogOdds
    (forwardOrbit (turns a h 3 true)
      (turns a h 3 false) (squaresAtEdge.vertex 4)).ncard = 6 := by
  dsimp
  have hp := add_pos endpointLogOdds_pos threeQuarterLogOdds_pos
  have hw := div_mul_cancel₀ (2 : ℝ) hp.ne'
  have he := orbit_squaresAtEdge_orderThree hw true false 4
  dsimp at he
  rw [he, ncard_squaresAtEdge]

example :
    let h := (1 / 2) / endpointLogOdds
    forwardOrbit (turns (1 / 2) h 3 true) (turns (1 / 2) h 3 false) 0 = {0} := by
  dsimp
  have hw := div_mul_cancel₀ (1 / 2 : ℝ) endpointLogOdds_pos.ne'
  have hh : (1 / 2 : ℝ) / endpointLogOdds ≠ 0 :=
    div_ne_zero (by norm_num) endpointLogOdds_pos.ne'
  rw [forwardOrbit_eq_singleton_iff (by decide) hh]
  exact Or.inl ⟨Or.inl rfl, by linarith⟩

private def chartSummary {k : ℕ} (C : Chart k) :
    List ((ℚ × ℚ) × ℚ × ℚ × ℕ × ℕ) :=
  (List.finRange k).map fun i ↦
    (C.site i, C.radiusSq false (C.site i), C.radiusSq true (C.site i),
      (C.next false true i).val + 1, (C.next true true i).val + 1)

#eval chartSummary (triangleAtCenter false)
#eval chartSummary trianglesAtEdge
#eval chartSummary trianglesAtVertex
#eval chartSummary squaresAtEdge

private structure Lift where
  permutation : Array Nat
  phase : Array Nat
  deriving BEq, Hashable, Inhabited, Repr

private def one : Lift := ⟨#[0, 1, 2, 3, 4, 5], #[0, 0, 0, 0, 0, 0]⟩

private def generator (right positive : Bool) : Lift :=
  ⟨(List.finRange 6).toArray.map (fun i ↦ (squaresAtEdge.next right positive i).val),
    (List.finRange 6).toArray.map fun i ↦
      if squaresAtEdge.radiusSq right (squaresAtEdge.site i) = squaresAtEdge.active then
        if positive then 1 else 7
      else 0⟩

private def Lift.mul (a b : Lift) : Lift :=
  ⟨b.permutation.map (a.permutation[·]!),
    b.permutation.mapIdx (fun i j ↦ (b.phase[i]! + a.phase[j]!) % 8)⟩

private def Lift.pow (a : Lift) : Nat → Lift
  | 0 => one
  | n + 1 => a.mul (a.pow n)

private def A : Lift := generator false true
private def B : Lift := generator true true
private def T : Lift := A.mul B
private def H : Lift := (A.pow 2).mul (B.mul ((generator false false).pow 2))
private def HT : Lift := H.mul T
private def TTH : Lift := (T.pow 2).mul H

example : T.phase = #[1, 2, 1, 1, 1, 2] := by decide +kernel
example : H.phase = #[0, 0, 7, 1, 1, 3] := by decide +kernel
example : HT.permutation = TTH.permutation := by decide +kernel
example : HT.phase = #[2, 2, 2, 1, 4, 1] := by decide +kernel
example : TTH.phase = #[2, 4, 2, 3, 4, 5] := by decide +kernel

private def liftGroup : Std.HashSet Lift := Id.run do
  let mut seen : Std.HashSet Lift := ({} : Std.HashSet Lift).insert one
  let mut pending := #[one]
  while !pending.isEmpty do
    let g := pending.back!
    pending := pending.pop
    for x in [A, B] do
      let next := x.mul g
      if !seen.contains next then
        seen := seen.insert next
        pending := pending.push next
  return seen

/-- Lift size, planar size, kernel size, kernel congruences, and scalar exponents. -/
private def liftStatistics : Nat × Nat × Nat × Bool × Array Nat := Id.run do
  let group := liftGroup
  let mut planar : Std.HashSet (Array Nat) := {}
  let mut kernelSize := 0
  let mut kernelCongruences := true
  let mut scalars := #[]
  for g in group.toArray do
    planar := planar.insert g.permutation
    if g.permutation == one.permutation then
      kernelSize := kernelSize + 1
      kernelCongruences := kernelCongruences &&
        g.phase.all (fun p ↦ p % 2 == 0) && g.phase.foldl (· + ·) 0 % 8 == 0
      if g.phase.all (· == g.phase[0]!) then
        scalars := scalars.push g.phase[0]!
  return (group.size, planar.size, kernelSize, kernelCongruences, scalars.qsort (· < ·))

/-- info: (122880, 120, 1024, true, #[0, 4]) -/
#guard_msgs in
#eval liftStatistics

#print axioms forwardOrbit_eq_singleton_iff
#print axioms phase_pow_ne_one_of_eight_le
#print axioms existsUnique_logOdds
#print axioms Chart.forwardOrbit_eq_carrier
#print axioms orbit_triangleAtCenter
#print axioms orbit_trianglesAtEdge
#print axioms orbit_trianglesAtVertex
#print axioms orbit_squaresAtEdge_orderThree
#print axioms orbit_squaresAtEdge_orderFour
#print axioms turns_squaresAtEdge
#print axioms twist_squaresAtEdge
