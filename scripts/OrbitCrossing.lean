/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Tensor.OrbitCrossingControl

/-! Exact downstream checks and a numerical replay of two finite disk orbits. -/

open TDCSG.Tensor TDCSG.Tensor.Laminar TDCSG.Tensor.OrbitCrossing

private theorem five :
    Realization (strict 5 (3 / 2)) (sample 5 (1 / 8) (1 / 4)) axis offset :=
  (realization_of_clearance (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

example (c : Bool) :
    CrossingExample.reading (bits (strict 5 (3 / 2)) (sample 5 (1 / 8) (1 / 4)))
      (above (sample 5 (1 / 8) (1 / 4)) (axis c) (offset c)) = 4 :=
  (five.failure.2.1 c).1

example : ¬ Recovery (bits (strict 5 (3 / 2)) (sample 5 (1 / 8) (1 / 4)))
    CrossingExample.term (fun c ↦ above (sample 5 (1 / 8) (1 / 4)) (axis c) (offset c))
      (1 - (1 / 2 : ℝ) ^ 2) := by
  rw [five.recovery_iff]
  norm_num

#print axioms realization_of_clearance
#print axioms exists_realization
#print axioms cuts_of_perturbation
#print axioms Realization.injective
#print axioms Realization.failure
#print axioms Realization.recovery_iff
#print axioms five_dense_realization
#print axioms not_cuts_of_collinear
#print axioms parallel_recovery

private abbrev Point := Float × Float

private def pi : Float := 3.141592653589793

private def point (n : ℕ) (x : Bool × Bool) : Point :=
  let t := pi * (n / 2).toFloat / n.toFloat - pi / 4
  let angle := if x.1 then (if x.2 then t + pi / 2 else -t) else
    if x.2 then -(t + pi / 2) else t
  let radius : Float := if x.1 then 0.25 else 0.125
  (-1 + radius * angle.cos, radius * angle.sin)

private def distanceSq (p q : Point) : Float :=
  (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)

private def step (n : ℕ) (r center : Float) (p : Point) : Point :=
  if distanceSq p (center, 0) ≤ r * r then
    let t := -2 * pi / n.toFloat
    (center + (p.1 - center) * t.cos - p.2 * t.sin, (p.1 - center) * t.sin + p.2 * t.cos)
  else p

private def replay (n : ℕ) (r : Float) : IO Unit := do
  let sites := [(false, false), (false, true), (true, false), (true, true)]
  let close := fun (p q : Point) ↦ distanceSq p q < 1.0e-20
  let biases := sites.map fun x ↦ let z := point n x; (z.1 + 1, z.2)
  for (x, (horizontal, vertical)) in sites.zip biases do
    unless ((horizontal > 0) == (x.2 == false)) && ((vertical > 0) == (x.2 == x.1)) do
      throw (IO.userError s!"projection cut mismatch at order {n}, site {x}")
  for row in [false, true] do
    let seed := point n (row, row)
    let mate := point n (row, !row)
    let other := sites.filter (fun x ↦ x.1 != row)
    let mut z := seed
    for j in [:n] do
      unless close (step n r 1 z) z && other.all (fun x ↦ !(close (point n x) z)) do
        throw (IO.userError s!"orbit clearance mismatch at order {n}, row {row}, step {j}")
      if j == n / 2 && !(close z mate) then
        throw (IO.userError s!"row mate mismatch at order {n}, row {row}")
      z := step n r (-1) z
    unless close z seed do
      throw (IO.userError s!"orbit did not close at order {n}, row {row}")
  IO.println s!"n={n}, r={r}, signed projections={biases}"

/-- Replay the strict-interior examples in disjoint and overlapping disks numerically. -/
def main : IO Unit := do
  replay 2 0.75
  replay 5 1.5
