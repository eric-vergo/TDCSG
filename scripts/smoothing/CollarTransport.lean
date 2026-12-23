/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing.CollarTransport
import TDCSG.Smoothing.CollarTransportPulse

/-!
# Rational checks on opposing twists and a detuned radius-two flag

Run with `lake env lean --run scripts/smoothing/CollarTransport.lean`. The proof guide
derives all interval errors. An unresolved comparison fails the run.
-/

open TDCSG.Walls.EdgeCrossover TDCSG.Smoothing.CollarTransport

#print axioms average_bound
#print axioms entry_bounds
#print axioms measurable_entry
#print axioms entry_mono
#print axioms marked_entry
#print axioms early_entry
#print axioms iterate_distance
#print axioms detuned_errors
#print axioms detuned_unique
#print axioms tuned_period

example (h r₆ r₇ : ℝ) (hh : 0 < h)
    (h₆ : r₆ ^ 2 = 1 + h * Real.log (1 / 3))
    (h₇ : r₇ ^ 2 = 1 + h * Real.log (1 / 7)) :
    TDCSG.Smoothing.logisticTurns (· ^ 2) 1 6 1 h r₆ =
      TDCSG.Smoothing.logisticTurns (· ^ 2) 1 7 1 h r₇ := by
  apply (tuned_period (m := 8) (by decide) (by decide) hh ?_).trans
    (tuned_period (by decide) (by decide) hh ?_).symm
  · norm_num
    exact h₆
  · norm_num
    exact h₇

private def checkTest (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

/-- Taylor polynomial at x/8 raised to the eighth power for |x| ≤ 8. -/
private def expApprox (x : ℚ) : ℚ := Id.run do
  let mut t : ℚ := 1
  for i in [:22] do
    t := 1 + t * x / (8 * ((22 - i : ℕ) : ℚ))
  return t ^ 8

private def checkRow (gap peak splitRay : ℕ) (guarded split : Bool) : IO Unit := do
  let a : ℚ := (9801 - (gap : ℚ) / 1000) / 10000
  let l := fun r : ℚ ↦ 2 * r - 1 - (1 - a) * r ^ 2
  let e : ℚ := 1 / 10 ^ 14
  for (r, target, above) in [(peak, fun x : ℚ ↦ a * x / (x - 1), guarded),
      (splitRay, fun _ : ℚ ↦ a, !split)] do
    let u : ℚ := ((r - 2 : ℕ) : ℚ) / 1000000
    let v : ℚ := ((r + 2 : ℕ) : ℚ) / 1000000
    let au := a * (10000 - u ^ 2)
    let av := a * (10000 - v ^ 2)
    checkTest (99 < u && u < v && v < 100 && au < 8 && -1 < l v && l u < 0) "domain"
    let hu := expApprox (l u) + e
    let hv := expApprox (l v) - e
    checkTest (hu - 2 * e > target u && hv + 2 * e < target v && hu < 1) "root"
    if above then checkTest ((expApprox av - e) * (1 - hu) > 1) "above"
    else checkTest ((expApprox au + e) * (1 - hv) < 1) "below"
  IO.println s!"d = -{gap}/1000, strict guard {guarded}, two maxima {split}"

/-- Cosine at j/32 turns, with absolute error below 10⁻⁹. -/
private def cosine (j : ℕ) : ℚ := Id.run do
  let x := (314159265358979 / 10 ^ 14 : ℚ) * (min j (32 - j) : ℕ) / 16
  let mut t : ℚ := 1
  for i in [:10] do
    let k : ℕ := 20 - 2 * i
    t := 1 - t * x ^ 2 / ((k * (k - 1) : ℕ) : ℚ)
  return t

private def pulseTest : IO Unit := do
  let r : ℚ := 7653668647 / 10 ^ 10
  let π₀ : ℚ := 314159265358979 / 10 ^ 14
  let e : ℚ := 1 / 10 ^ 8
  let mut bad := #[]
  let mut risk := #[]
  for i in [:31] do
    let j := (31 + 4 * i) % 32
    let k := (775 + 99 * i) % 800
    let hard := j ≤ 6 || 26 ≤ j
    let smooth := k ≤ 150 || 650 ≤ k
    checkTest (hard == pulse 8 3 1 i) "hard phase"
    if hard != smooth then bad := bad.push i
    let d := 1 + r ^ 2 - 2 * r * cosine j
    let arc := r * π₀ * i / 400
    let lo := (1 - arc) ^ 2
    let hi := (1 + arc) ^ 2
    if lo + e < d && d < hi - e then risk := risk.push i
    else checkTest (d < lo - e || d > hi + e) "clearance interval"
  checkTest (bad == #[26] && risk == bad) "bad ticks"
  checkTest (certificate 8 3 31 && !certificate 8 3 30) "duration"
  for i in [:8] do
    let c := cosine ((1 + 4 * i) % 32)
    checkTest (if pulse 8 3 1 i then 2 * c > 1 + e else 2 * c < 998 / 1000 - e) "alias"
  IO.println s!"detuned {bad}, susceptible {risk}, T₈(3) = 31, common period 8 verified"

def main : IO Unit := do
  let v : ℚ := 47 / 100
  let sinLo := v - v ^ 3 / 6
  let cosHi := 1 - v ^ 2 / 2 + v ^ 4 / 24
  let cosLo : ℚ := 1 - (3 / 4 : ℚ) ^ 2 / 2
  checkTest (2 * (4 * cosHi - 3 * sinLo) / 5 - 1 < -1 / 20 &&
    2 * (7 * cosLo + 24 * sinLo) / 25 - 1 - 11 / 100 > 1 / 20) "opposite crossings"
  checkRow 54 99977812 99982888 false true
  checkRow 58 99975793 99980869 true true
  checkRow 61 99974279 99979355 true false
  pulseTest
