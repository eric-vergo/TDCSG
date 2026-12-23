/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import TDCSG.Smoothing.SlowResonance

/-!
# Exact phase sweeps, clearance checks and paired plate for the slow resonance

Run with `lake env lean --run scripts/smoothing/SlowResonance.lean [--check]`.
-/

open TDCSG.Smoothing.SlowResonance TDCSG.Walls.PulseCutoff TDCSG.Walls.EdgeCrossover

#print axioms crossover
#print axioms resonance
#print axioms logistic
#print axioms ambiguity_bounds
#print axioms ambiguity_iff
#print axioms cutoff
#print axioms flips_subset
#print axioms hard_budget_fails
#print axioms detuned_collision

example : ambiguous (9/25) (-1/100) 31 3 := by
  convert detuned_collision (t := 3) (e := 1/800) (by norm_num) (by norm_num) using 1
  norm_num

example : ambiguous (9/25) 0 30 3 ∧ ¬ambiguous (9/25) 0 31 3 := by
  rw [ambiguity_iff, ambiguity_iff]
  decide

example (B : ℕ) : curve (8*(9/25)) (1/4) = 63/100 ∧
    ¬ambiguous (9/25) 0 (proposed B 3) 3 := by
  exact ⟨by norm_num [curve, Int.fract], cutoff _ _⟩

namespace Replay

private def ensure (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

/-- Scale all tick coordinates by `unit`. Changes at an integer endpoint are
processed separately from changes just after it. -/
private def events (unit step n L : ℕ) : Array (ℕ × ℕ) := Id.run do
  let mut rows := #[]
  let p := n*unit
  for i in [:L] do
    let a := (p - i*step%p)%p
    rows := rows.push (2*a,i) |>.push (2*((a+9*p/25)%p)+1,i)
  return rows.qsort (fun a b ↦ a.1 < b.1)

/-- One long phase per cell and endpoint. Sweep both short edges in cyclic
order, batching equal events before measuring the Hamming cost. -/
private def minimum (B : ℕ) (k : ℤ) (omitLast : ℕ := 0) : ℕ := Id.run do
  let L := 8*B - omitLast
  let unit := 200*B
  let step := (unit + k : ℤ).toNat
  let xs := events unit step 4 L
  let ys := events unit step 8 L
  let mut best := L
  let mut previous := 16*unit+1
  for (y,_) in ys do
    if y == previous then continue
    previous := y
    let mut diffs := #[]
    let mut cost := 0
    for i in [:L] do
      let a := (8*unit-1 + 2*i*step)%(8*unit) ≤ 8*unit*9/25
      let b := (y+2*i*step)%(16*unit) ≤ 16*unit*9/25
      let bad := decide a != decide b
      diffs := diffs.push bad
      if bad then cost := cost + 1
    let mut last := 8*unit
    for (x,i) in xs do
      if last != x then best := min best cost
      last := x
      cost := if diffs[i]! then cost-1 else cost+1
      diffs := diffs.set! i (!diffs[i]!)
  return best

private def limitRate (D : ℚ) : ℚ :=
  if D = 0 then 1/4 else
    (2*D + ⌊D⌋*(22/25) + max 0 (Int.fract D - 3/25)) / (8*D)

/-- Taylor evaluation in at most half a turn. -/
private def piQ : ℚ := 314159265358979 / 10^14

private def cosine (x : ℚ) : ℚ := Id.run do
  let a := Int.fract x
  let u := 2*piQ * min a (1-a)
  let mut v : ℚ := 1
  for j in [:12] do
    let k : ℕ := 24-2*j
    v := 1 - v * u^2 / ((k*(k-1) : ℕ) : ℚ)
  return v

private def flagAt (q : ℚ) : Bool := decide (Int.fract q ≤ 9/25)

/-- Check all signed clearance comparisons against the cosine error margin. -/
private def trace (B n : ℕ) (D ref : ℚ) : IO (Array ℕ × Array ℕ) := do
  let mut risk := #[]
  let mut flips := #[]
  let v := (3/4 : ℚ)*(1+D/(8*B))/n
  let u := ref/n
  let x := (9/10 : ℚ)*(3/4)/n
  let r := 2*cosine (9/50)
  for i in [:8*B] do
    let t := x + i*u
    let a := 2*piQ*r*i*|u-v|
    let sq := 1 + r^2 - 2*r*cosine (t-9/50)
    let lo := (max 0 (1-a))^2
    let hi := (1+a)^2
    let e : ℚ := 1/10^7
    if lo+e < sq && sq+e < hi then risk := risk.push i
    else ensure (sq+e < lo || hi+e < sq) s!"Unresolved clearance at {i}"
    if flagAt t != flagAt (x+i*v) then
      ensure (risk.contains i) "Flip without susceptibility"
      flips := flips.push i
  return (risk,flips)

private def check : IO Unit := do
  ensure (certificate 8 3 31 && !certificate 8 3 30 && proposed 8 3 == 31) "Cutoff"
  for k in [(0:ℤ),1,-1,3,-3,4,-4,6,-6,25,-25] do
    IO.println s!"Signed D = {k}/25, minima at L = 30,31,32 are {minimum 4 k 2}, {minimum 4 k 1}, {minimum 4 k}"
  for k in [(0:ℤ),2,3,4,6,12,25,28,31,50] do
    let D := (k : ℚ)/25
    let a := minimum 24 k
    let b := minimum 24 (-k)
    let C := 192*limitRate D
    ensure (|a-C| ≤ 8*(D+1) && |b-C| ≤ 8*(D+1)) "Crossover"
    IO.println s!"D = {D}, L = 192, exact minima (+,−) = ({a},{b}), prediction {C}"
  for D in [(0:ℚ),1/4,-1/4] do
    let v := (3/4 : ℚ)*(1+D/32)
    let mut diff := #[]
    for i in [:32] do
      let q := (9/10:ℚ)*(3/4)+i*v
      if flagAt (q/3) != flagAt (q/6) then diff := diff.push i
    IO.println s!"Signed D = {D}, orders disagree at {diff}"
    for n in [(3:ℕ),6] do
      for ref in [(1:ℚ),3/4] do
        let (risk,flips) ← trace 4 n D ref
        IO.println s!"{n}, reference {ref}, susceptible {risk}, flips {flips}"

private def row (i : ℕ) (e : ℚ) (fast : Bool) : Bool :=
  let x := if fast then 2 + 59/1600 else 699/100
  flagAt ((x+i*(1-e))/(if fast then 4 else 8))

private def witnessTest : IO Unit := do
  let mut diff := #[]
  for i in [:31] do
    let s := row i (1/800) true
    let l := row i (1/800) false
    ensure (row i 0 true == pulse 4 2 2 i && row i 0 false == l) "Resonant pair"
    ensure (s == (pulse 4 2 2 i && i != 30) && l == pulse 8 2 6 i) "Tilted pair"
    if s != l then diff := diff.push i
    for (x,p) in [((2 + 59/1600 : ℚ),(4:ℚ)), (699/100,8)] do
      let a := Int.fract ((x+i*(799/800))/p)
      ensure (0 < a && a != 9/25) "Closed edge"
  ensure (diff == #[6,7,14,15,22,23]) "Tilted distance"
  ensure (minimum 4 (-1) 1 == 6 && minimum 4 0 1 == 7 && minimum 4 1 1 == 7) "Signed minima"
  IO.println s!"Strict tilted witness, L = 31, disagreements {diff}"

private def navy := "#0c2337"
private def teal := "#0b746d"
private def aqua := "#71e3d7"
private def gold := "#ffcd71"
private def ice := "#c2dae9"
private def textAt (x y size : ℕ) (s color : String) (weight : ℕ := 400)
    (anchor : String := "start") : String :=
  s!"<text x='{x}' y='{y}' font-size='{size}' fill='{color}' " ++
    s!"font-weight='{weight}' text-anchor='{anchor}'>{s}</text>\n"

private def box (x y w h : ℕ) (color : String) (r : ℕ := 0) : String :=
  s!"<rect x='{x}' y='{y}' width='{w}' height='{h}' rx='{r}' fill='{color}'/>\n"

private def ordinate (r : ℚ) : ℕ := ⌊500-1900*(r-22/100)⌋.toNat

private def chart : String := Id.run do
  let mut s := box 0 0 700 700 navy
  s := s ++ textAt 44 56 17 "01    /    MOVING WINDOW" aqua 700 ++
    textAt 44 111 34 "How many ticks disagree?" "white" 700 ++
    textAt 44 151 20 "Minimum fraction over all starting phases" ice
  for (r,label) in [((36/100:ℚ),"0.36"), (30/100,"0.30"), (1/4,"0.25")] do
    let y := ordinate r
    s := s ++ box 108 y 542 1 "#567083" ++ textAt 93 (y+6) 18 label ice 400 "end"
  s := s ++ box 108 187 1 313 ice ++ box 108 500 542 1 ice
  for j in [:5] do
    let x := 108 + j*135
    s := s ++ box x 500 1 8 ice ++ textAt x 531 17 #["0","0.5","1","1.5","2"][j]! ice 400 "middle"
  let mut p := ""
  for i in [:541] do
    p := p ++ s!"{108+i},{ordinate (limitRate (i/270:ℚ))} "
  s := s ++ s!"<polyline points='{p}' fill='none' stroke='{aqua}' stroke-width='4'/>\n"
  for k in [(0:ℤ),2,3,4,6,12,25,28,31,50] do
    let x := 108 + 270*k.toNat/25
    let y := ordinate ((minimum 24 k : ℚ)/192)
    s := s ++ s!"<circle cx='{x}' cy='{y}' r='5' fill='{gold}'/>\n"
  return s ++ textAt 161 436 17 "D = 3/25" aqua 600 ++
    textAt 378 571 20 "Total drift D in tick spacings" "white" 600 "middle" ++
    box 47 613 27 4 aqua ++ textAt 90 622 18 "Limiting curve as the detuning vanishes" ice ++
    s!"<circle cx='60' cy='657' r='5' fill='{gold}'/>" ++
    textAt 90 664 18 "Exact minima at 192 ticks, nonnegative detuning" ice

private def diagram : String := Id.run do
  let mut s := box 700 0 700 700 "#f7fafb" ++
    textAt 742 56 17 "02    /    THE LAST TICK" teal 700 ++
    textAt 742 111 34 "One missed rise changes the test" navy 700 ++
    textAt 742 151 20 "Three substitutions per candidate, 31 ticks" navy
  for j in [:7] do
    let x := 923+60*j
    let i := 24+j
    s := s ++ textAt (x+23) 221 18 (toString i) navy 600 "middle"
    for k in [:3] do
      let b := row i (if k == 0 then 0 else 1/800) (k != 1)
      let y := 239+k*72
      let color := if j == 6 && k != 1 then (if b then "#9e500e" else gold)
        else if b then teal else "#e0e9ee"
      s := s ++ box x y 46 48 color 6 ++
        textAt (x+23) (y+32) 22 (if b then "1" else "0") (if b then "white" else navy) 700 "middle"
  for (k,name) in [(0,"3 at resonance"), (1,"6 at both speeds"), (2,"3 slowed")] do
    s := s ++ textAt 742 (270+72*k) 18 name navy 600
  return s ++ textAt 742 221 17 "Tick" teal 600 ++
    box 742 466 610 1 "#afc6d2" ++
    textAt 742 511 22 "The first 24 ticks give six disagreements." navy 600 ++
    textAt 742 552 19 "At resonance tick 30 adds a seventh. Slowing both" navy ++
    textAt 742 581 19 "turns by a factor of 799/800 removes that one hit." navy ++
    box 742 612 610 58 "#dcefeb" 8 ++
    textAt 765 648 20 "Six errors can split evenly between the two orders." teal 600

private def svg : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1400' height='700' " ++
  "viewBox='0 0 1400 700' font-family='Helvetica Neue,Arial,sans-serif' role='img' " ++
  "aria-labelledby='title desc'>\n<title id='title'>Orders three and six near resonance</title>\n" ++
  "<desc id='desc'>Minimum disagreement rises from a quarter and oscillates toward 0.36. " ++
  "On a 31-bit record a small negative detuning permits a common received word.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol -->\n" ++ chart ++ diagram ++ "</svg>\n"

def generate (args : List String) : IO Unit := do
  check
  witnessTest
  let path := "notes/figures/smoothing/slow-resonance.svg"
  match args with
  | [] => IO.FS.writeFile path svg
  | ["--check"] => ensure ((← IO.FS.readFile path) == svg) "Regenerate slow-resonance.svg"
  | _ => throw (IO.userError "Use SlowResonance.lean [--check]")

end Replay

def main : List String → IO Unit := Replay.generate
