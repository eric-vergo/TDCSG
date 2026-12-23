/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/

import TDCSG.Physics.PurityList

open TDCSG.Physics.PurityList
open scoped BigOperators

#print axioms exists_three_nodes
#print axioms gaussian_midpoint
#print axioms integral_gaussian_midpoint
#print axioms diagonal_le_weighted_sum
#print axioms local_mass_sq_le
#print axioms equal_local_sum_sq
#print axioms weightedGram_purity
#print axioms meanPhoton_scale
#print axioms pairEnergy_scale_eq_heat

example (X : Fin 5 → ℂ) (h : meanPhoton X (fun _ ↦ 1 / 5) = 1) :
    meanPhoton (fun i ↦ (Real.sqrt 3 : ℂ) * X i) (fun _ ↦ 1 / 5) = 3 := by
  rw [meanPhoton_scale _ _ _ (by norm_num), h, mul_one]

example (X : Fin 5 → ℂ) :
    (weightedGram (fun i ↦ (Real.sqrt 3 : ℂ) * X i) (fun _ ↦ (5 : ℝ)⁻¹) ^ 2).trace =
      (TDCSG.Physics.HeatRecord.heat X 3 : ℂ) := by
  rw [weightedGram_purity _ _ (fun _ ↦ by positivity)]
  exact_mod_cast pairEnergy_scale_eq_heat X 3 (by norm_num)

namespace PurityListExperiment

private structure Polygon where
  radius : Float
  count : Nat
  deriving Inhabited

private def gauss4 : List (Float × Float) :=
  [(-0.8611363115940526, 0.3478548451374539), (-0.3399810435848563, 0.6521451548625461),
    (0.3399810435848563, 0.6521451548625461), (0.8611363115940526, 0.3478548451374539)]

private def squared (x : Float) : Float := x * x

private def radialMass (radius a b : Float) : Float :=
  (b - a) * (b + a) / squared radius * (2 - (squared a + squared b) / squared radius)

private def radiusAtMass (radius mass : Float) : Float :=
  radius * (mass / (1 + (1 - mass).sqrt)).sqrt

private def integrateBand (radius a b : Float) (f : Float → Float) : Float :=
  let midpoint := (a + b) / 2
  let halfWidth := (b - a) / 2
  gauss4.foldl (fun sum (x, w) ↦
    let r := midpoint + x * halfWidth
    sum + w * halfWidth * 4 * r * (radius - r) * (radius + r)
      / squared (squared radius) * f r) 0

private def bisect (f : Float → Float) (a b : Float) (fuel : Nat) : Float :=
  match fuel with
  | 0 => (a + b) / 2
  | n + 1 =>
    let midpoint := (a + b) / 2
    if f a * f midpoint ≤ 0 then bisect f a midpoint n else bisect f midpoint b n

private def listLength (R : Nat) : Nat := 8 * R ^ 3

private def makePolygons (R : Nat) : IO (Array Polygon × Float) := do
  let radius := R.toFloat
  let length := listLength R
  let core := 64
  let a₀ := radiusAtMass radius (core.toFloat / length.toFloat)
  let rms (a b : Float) := (integrateBand radius a b squared / radialMass radius a b).sqrt
  let mut polygons := #[⟨rms 0 a₀, core⟩]
  let mut used := core
  let mut a := a₀
  let mut maxMomentError := 0.0
  while radius - a ≥ 2 do
    let trialWidth := 0.4 / (1 + radius - a).sqrt
    let m := (length.toFloat * radialMass radius a (a + trialWidth) / 3).toUInt64.toNat
    if m == 0 then throw (IO.userError "zero count in an ordinary band")
    used := used + 3 * m
    let b := radiusAtMass radius (used.toFloat / length.toFloat)
    let mass := radialMass radius a b
    let mean := a + integrateBand radius a b (fun r ↦ r - a) / mass
    let scale := (b - a) / 2
    let central (r : Float) := (r - mean) / scale
    let v := integrateBand radius a b (fun r ↦ squared (central r)) / mass
    let s := integrateBand radius a b (fun r ↦ squared (central r) * central r) / mass
    let f (u : Float) := squared u * u - 1.5 * v * u - s
    if f (-0.875) ≥ 0 || f (-0.5) ≤ 0 || f 0.5 ≥ 0 || f 0.875 ≤ 0 then
      throw (IO.userError "radial cubic did not bracket three roots")
    let x := bisect f (-0.875) (-0.5) 45
    let y := bisect f (-0.5) 0.5 45
    let z := bisect f 0.5 0.875 45
    let error := ((x + y + z) / 3).abs + ((squared x + squared y + squared z) / 3 - v).abs +
      ((x * squared x + y * squared y + z * squared z) / 3 - s).abs
    maxMomentError := max maxMomentError error
    for u in [x, y, z] do
      let r := mean + scale * u
      if r ≤ a || r ≥ b then throw (IO.userError "radial node outside band")
      polygons := polygons.push ⟨r, m⟩
    a := b
  return (polygons.push ⟨rms a radius, length - used⟩, maxMomentError)

private def kernel (r s phase : Float) : Float :=
  let sine := (3.141592653589793 * phase).sin
  (-(squared (r - s) + 4 * r * s * squared sine)).exp

private def averagePair (p q : Polygon) : Float := Id.run do
  -- For R ≤ 16, Gaussian aliasing beyond mode 256 is negligible.
  let period := min (p.count.lcm q.count) 256
  let mut sum := kernel p.radius q.radius 0
  for k in [1:(period + 1) / 2] do
    sum := sum + 2 * kernel p.radius q.radius (k.toFloat / period.toFloat)
  if period % 2 == 0 then
    sum := sum + kernel p.radius q.radius 0.5
  return sum / period.toFloat

private def directAverage (p q : Polygon) : Float := Id.run do
  let mut sum := 0.0
  for i in [:p.count] do
    for j in [:q.count] do
      sum := sum + kernel p.radius q.radius
        (i.toFloat / p.count.toFloat - j.toFloat / q.count.toFloat)
  return sum / (p.count * q.count).toFloat

private def run : IO Unit := do
  let p : Polygon := ⟨2.8, 8⟩
  let q : Polygon := ⟨3.1, 12⟩
  if (averagePair p q - directAverage p q).abs > 1e-12 then
    throw (IO.userError "angle averaging control failed")
  for R in [8, 12, 16] do
    let (polygons, momentError) ← makePolygons R
    let length := listLength R
    let T := (R ^ 2).toFloat
    let count := polygons.foldl (fun acc p ↦ acc + p.count) 0
    let mean := polygons.foldl (fun acc p ↦ acc + p.count.toFloat * squared p.radius) 0
      / length.toFloat
    let mut energy := 0.0
    for i in [:polygons.size] do
      let p := polygons[i]!
      energy := energy + (p.count ^ 2).toFloat * averagePair p p
      for j in [:i] do
        let q := polygons[j]!
        energy := energy + 2 * (p.count * q.count).toFloat * averagePair p q
    energy := energy / squared length.toFloat
    let quantum := 2 * (1 + 2 * T / 3) / ((T + 1) * (T + 2))
    let scaledGap := squared T * R.toFloat * (energy - quantum)
    if count != length || (mean - T / 3).abs > 1e-10 || momentError > 1e-12 ||
        scaledGap < 0 || scaledGap > 20 then
      throw (IO.userError s!"quadrature control failed at R={R}, scaled gap {scaledGap}")
    IO.println s!"R={R}, N={count}, rings={polygons.size}, scaled gap={scaledGap}"

#eval run

end PurityListExperiment
