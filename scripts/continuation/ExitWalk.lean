/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
import Std

/-!
# First hits and marked counts

Run `lake env lean --run scripts/continuation/ExitWalk.lean --check` from the project root.
Omit the flag to regenerate plate 14. All numerical tests use integers or rationals.
-/

namespace ExitWalk

def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

abbrev Row := Array Rat
abbrev Counts := Array Nat

/-- Counts at each time. The two end entries have just hit a barrier and die there. -/
def layers (n j steps : Nat) : Array Counts := Id.run do
  let mut v := (Array.replicate (n+1) 0).set! j 1
  let mut rows := #[v]
  for _ in [:steps] do
    v := (Array.range (n+1)).map fun i ↦
      (if i > 1 then v[i-1]! else 0) + (if i+1 < n then v[i+1]! else 0)
    rows := rows.push v
  return rows

def hits (v : Counts) := v[0]! + v.back!

/-- Evaluate the unabsorbed boundary problem by shooting from the left.
The two trial solutions start at height one, with first values zero and one. -/
def shoot (n : Nat) (z : Rat) : Row := Id.run do
  let mut lo := #[1, (0 : Rat)]
  let mut hi := #[1, (1 : Rat)]
  for i in [1:n] do
    lo := lo.push (2 * lo[i]! / z - lo[i-1]!)
    hi := hi.push (2 * hi[i]! / z - hi[i-1]!)
  let r := (1 - lo.back!) / (hi.back! - lo.back!)
  return lo.zipWith (fun x y ↦ x + r * (y-x)) hi

/-- Solve the discrete Poisson equations for successive expected binomial coefficients. -/
def binomial (n : Nat) (last : Row) : Row := Id.run do
  let rhs := (Array.range (n+1)).map fun j ↦
    if j == 0 || j == n then 0 else last[j-1]! + last[j+1]!
  let mut delta := (Array.range n).foldl (fun s i ↦ s + (n-i : Nat) * rhs[i]!) 0 / n
  let mut out := #[(0 : Rat)]
  for i in [:n] do
    delta := delta - rhs[i]!
    out := out.push (out.back! + delta)
  return out

def choose (n k : Nat) : Nat := Id.run do
  let mut v := 1
  for i in [:k] do v := v * (n-i) / (i+1)
  return v

/-- Dense integer multiplication on the side-decorated graph. -/
def advance (m : Nat) (rows : Array Counts) : Array Counts :=
  rows.map fun r ↦ (Array.range m).map fun j ↦
    (Array.range m).foldl (fun s k ↦
      s + r[k]! * (if j+k+1 < m then 2 else if j+k+1 == m then 1 else 0)) 0

def checkWalk : IO (Array Nat) := do
  let mut quarter := #[]
  for m in [1:17] do
    let n := 2*m
    let ix := Array.range m
    let mut rows := ix.map fun i ↦ ix.map fun j ↦ if i == j then 1 else 0
    let mut bin := #[Array.replicate (n+1) (1 : Rat)]
    for p in [:6] do
      rows := advance m (advance m rows)
      let diag := ix.map fun i ↦ rows[i]![i]!
      bin := bin.push (binomial n bin.back!)
      check (bin.back!.back! == 0) "right boundary condition"
      for a in [:m+1] do
        let delta := (diag.take a).sum - (a : Rat) * diag.sum / m
        let transform := (Array.range (p+1)).foldl (fun s k ↦
          s + 2^(k+1) * (choose p k : Rat) * bin[k+1]![2*a]!) 0
        check (4 * delta == transform) s!"moment at {m}, {a}, {p+1}"
        if m == 4 && a == 1 then quarter := quarter.push delta.num.toNat
    for w in [(1/2 : Rat), 2/3, 1] do
      let z := 2*w / (1+w^2)
      let f := shoot n z
      for a in [:m+1] do
        check (f[2*a]! == (w^(2*a) + w^(n-2*a)) / (1+w^n)) "resolvent"
        let v := layers n (2*a) 16
        let mut acc : Rat := 0
        for t in [:v.size] do
          let b := v[t]!
          acc := acc + hits b * (z/2)^t
          let tail := (Array.range (n-1)).foldl (fun s j ↦ s + b[j+1]! * f[j+1]!) 0
          check (acc + tail * (z/2)^t == f[2*a]!) s!"path remainder at {m}, {a}, {t}"
      for l in [2:5] do
        let g := shoot (l*n) z
        let h := shoot n ((shoot (2*l) z)[l]!)
        check (h == (Array.range (n+1)).map fun j ↦ g[l*j]!) "refinement"
  check (quarter.take 2 == #[6,148]) "quarter moments"
  IO.println s!"Through M = 16, six moments and all cuts. M = 4, a = 1 gives {quarter}."
  return quarter

/-- A pair of threshold ties for a flag with two erased outcomes.
Check every ordered pair of folded starts and hit times on a finite grid. -/
def checkThresholds : IO Unit := do
  for m in [2:17] do
    let f := (Array.range (m/2)).map fun a ↦ (layers (2*m) (2*a+2) 40).map hits
    for i in [:f.size] do
      for j in [i+1:f.size] do
        for r in [1:20] do
          for s in [r+1:21] do
            check (f[i]![2*r]! * f[j]![2*s]! ≥ f[j]![2*r]! * f[i]![2*s]!) "crossing"
    if m == 4 then
      let early := fun i t ↦ (Array.range (t+1)).foldl
        (fun a k ↦ a + ((f[i]![k]! : Nat) : Rat) / 2^k) 0
      check (early 0 2 == 1/4 && early 1 2 == 0 && early 0 4 == 3/8 &&
        early 1 4 == 1/8 && f[0]![6]! < f[1]![6]!) "flag tie"
  IO.println "Folded hitting tables pass the crossing test. Two optimal flags at four bins."

/-- Logarithmic derivative of the probability generating function of T/2 − 1,
multiplied by the variable. Factor out the mass at zero before division. -/
def logData (b : Rat) : Row := Id.run do
  let f := layers 16 2 16
  let g := layers 16 6 16
  let h := (Array.range 8).map fun k ↦
    (hits f[2*k+2]! + b * hits g[2*k+2]!) / (4 : Rat)^k
  let mut d := #[(0 : Rat)]
  for k in [1:8] do
    let mut v := k * h[k]!
    for i in [1:k] do v := v - d[i]! * h[k-i]!
    d := d.push v
  return d

/-- Both sides have degree at most seven in b, so eight rational tests suffice.
See the referee report for the sign test at all subsequent orders. -/
def checkLog : IO Unit := do
  for b in [:8] do
    let u := (1 + (b : Rat)) / 16
    check (logData b == #[0, 1/2, 1/4+2*u, 1/8+3*u, 1/32+4*u-2*u^2,
      -3/64+5*u*(1-u), -29/256+6*u-9*u^2+2*u^3, -87/512+7*u*(1-u)^2]) "log polynomial"
  let d := fun u : Rat ↦ -29/256+6*u-9*u^2+2*u^3
  check (d (3/4) > 0 && d (79/100) < 0) "sixth coefficient"
  check (4*((79/100 : Rat)/(24/25)^2)^9 < 1) "tail inequality"
  let r := (logData 63)[4]! / 4
  check (r == -511/128) "positive mixture log obstruction"
  IO.println s!"At M = 8 with weights 1 and 63 the fourth log coefficient is {r}."

/-- Polynomials in a primitive `2M`-th root. Reduce after folding exponents. -/
abbrev Poly := Array Int

def reduce (m : Nat) (terms : Array (Nat × Int)) : Poly := Id.run do
  let mut r := Array.replicate m (0 : Int)
  for (k,c) in terms do
    r := r.modify (k % m) (· + if k/m % 2 == 0 then c else -c)
  if m == 10 || m == 12 then
    let phi := if m == 10 then #[1,0,-1,0,1,0,-1,0,(1 : Int)] else #[1,0,0,0,-1,0,0,0,1]
    for i in [:m-8] do
      let a := r[m-1-i]!
      for j in [:9] do r := r.modify (m-9-i+j) (· - a * phi[j]!)
  return r

def add (f g : Poly) := f.zipWith (· + ·) g
def scale (a : Int) (f : Poly) := f.map (a * ·)

def mul (m : Nat) (f g : Poly) : Poly :=
  reduce m ((Array.range m).flatMap fun i ↦
    (Array.range m).map fun j ↦ (i+j, f[i]! * g[j]!))

/-- Twice i times the sine of nπ/M. -/
def sine (m n : Nat) : Poly := reduce m #[(n,1), ((2*m - n%(2*m)),-1)]

def character (m n : Nat) : Int :=
  if n.gcd (2*m) != 1 then 0 else if n%(2*m) < m then 1 else -1

def checkSines : IO Unit := do
  for (m,b) in [(2,0), (4,0), (10,3), (12,5)] do
    let d := if m == 2 then 2 else 1
    let f := fun n ↦ add (sine m n) (sine m (b*n))
    check (scale 4 (mul m (f 1) (f 1)) == reduce m #[(0,-(d*d*2*m : Int))])
      "sine normalization"
    for n in [:2*m] do
      if n % 2 == 1 then
        check (f n == scale (character m n) (f 1)) s!"sine at {m},{n}"
      for k in [:2*m] do
        check (character m (n*k) == character m n * character m k) "multiplicativity"
  let u := sine 8 1
  let v := sine 8 3
  let i2 := reduce 8 #[(4,2)]
  let num := add i2 (scale (-1) u)
  for n in [1,3,5,7,9,11,13,15] do
    let c := if n % 8 == 1 || n % 8 == 7 then v else num
    let lhs := add (mul 8 v (sine 8 n)) (mul 8 num (sine 8 (3*n)))
    check (lhs == scale (if n < 8 then 1 else -1) (mul 8 i2 c)) s!"control at {n}"
  IO.println "Four character tables and the reciprocal control passed in cyclotomic rings."

def pale := "#daeff7"
def aqua := "#7ce8dc"
def gold := "#ffce77"
def rose := "#ffa490"
def ink := "#102b40"
def green := "#007363"
def rust := "#9f4227"

def label (x y size : Nat) (color t : String) (align := "start") (bold := false) : String :=
  s!"<text x='{x}' y='{y}' font-size='{size}' fill='{color}' text-anchor='{align}' " ++
  s!"font-weight='{if bold then 700 else 400}'>{t}</text>\n"

def path (d color : String) (weight := 2) : String :=
  s!"<path d='{d}' stroke='{color}' stroke-width='{weight}' fill='none'/>\n"

def dot (x y r : Nat) (color : String) : String :=
  s!"<circle cx='{x}' cy='{y}' r='{r}' fill='{color}'/>\n"

def field (v : Array Counts) : String := Id.run do
  let X := fun t ↦ 105 + 44*t
  let Y := fun j ↦ 601 - 47*j
  let mut s := label 44 54 17 aqua "DISK ORBITS     /     14" "start" true ++
    label 44 103 36 "#fff" "The first visit ends the walk" "start" true ++
    label 44 143 20 pale "Start at 2. Move one place left or right with equal probability." ++
    path "M79 225H656" rose ++ path "M79 601H656" gold ++
    label 84 193 16 rose "FIRST HITS AT 8" "start" true ++
    label 84 640 16 gold "HITS AT 0" "start" true
  for j in [:9] do
    s := s ++ label 50 (Y j + 6) 18 pale (toString j) "middle"
  for t in [:12] do
    for j in [1:8] do
      if v[t]![j]! == 0 then continue
      s := s ++ path s!"M{X (t+1)} {Y (j-1)}L{X t} {Y j}L{X (t+1)} {Y (j+1)}" "#4d728a"
  for t in [:13] do
    if t % 2 == 0 then s := s ++ label (X t) 693 18 pale (toString t) "middle"
    for j in [:9] do
      let c := v[t]![j]!
      if c == 0 then continue
      let color := if j == 0 then gold else if j == 8 then rose else aqua
      s := s ++ dot (X t) (Y j) (4 + (289*c / 2^t).sqrt) color
      if j == 0 || j == 8 then
        s := s ++ label (X t) (if j == 0 then 640 else 193) 18 color (toString c) "middle" true
  return s ++ label 50 693 16 aqua "Step" "middle" true ++
    path "M44 721H656" "#426078" 1 ++
    label 44 758 19 pale "Larger dots carry more probability. End labels count paths." ++
    label 44 785 19 pale "Divide each count by 2 raised to the step number."

def panel (q : Array Nat) (v : Array Counts) : String := Id.run do
  let mut s := label 744 54 17 green "FOUR BINS     /     CUT AFTER BIN 1" "start" true ++
    label 744 103 36 ink "From counts to exit times" "start" true ++
    label 744 143 20 ink "T counts walk steps. Each disk period uses two half-steps." ++
    label 744 193 16 green "FIRST HITS AT EITHER END" "start" true ++
    label 744 234 20 ink "Step" ++ label 744 272 20 ink "Paths" ++
    label 744 310 20 ink "Chance"
  for i in [:5] do
    let t := 2*i+2
    let x := 901 + i*100
    let c := hits v[t]!
    s := s ++ label x 234 20 ink (toString t) "middle" ++
      label x 272 20 ink (toString c) "middle" ++
      label x 310 20 green (toString ((c : Rat) / 2^t)) "middle" true
  s := s ++ path "M744 345H1356" "#b0c8d4" 1 ++
    label 744 386 16 green "CENTERED MARKED COUNTS" "start" true ++
    label 1064 386 16 green "EXIT MOMENTS" "start" true
  for i in [:2] do
    let y := 433+48*i
    let t := if i == 0 then "One period" else "Two periods"
    let m := if i == 0 then "E[T]" else "E[T²]"
    s := s ++ label 744 y 20 ink t ++ label 935 y 25 ink (toString q[i]!) "end" true ++
      label 997 (y-2) 18 rust "× 2" "middle" true ++
      label 1064 y 24 ink s!"{m} = {2*q[i]!}" "start" true
  s := s ++ path "M744 518H1356" "#b0c8d4" 1 ++
    label 744 558 16 green "RECIPROCITY IN THE SCALING LIMIT" "start" true
  for (y,t) in [(602,"Bins"),(643,"Cuts"),(684,"Character")] do
    s := s ++ label 744 y 19 ink t
  for (i,m,a) in [(0,2,"1"),(1,4,"1"),(2,10,"1, 3"),(3,12,"1, 5"),(4,8,"1, 3")] do
    let x := 902 + 103*i
    let c := if m == 8 then rust else green
    s := s ++ label x 602 20 ink (toString m) "middle" ++ label x 643 20 ink a "middle" ++
      label x 684 19 c (if m == 8 then "No" else
        s!"χ<tspan dy='4' font-size='15'>−{2*m}</tspan>") "middle" true
  return s ++ path "M744 721H1356" "#b0c8d4" 1 ++
    label 744 758 19 ink "At 10 and 12 bins use equal weights. The 8-bin example" ++
    label 744 785 19 ink "uses unequal weights and fails multiplication at 3 × 3."

def plate (q : Array Nat) : String :=
  let v := layers 8 2 12
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 804' width='1400' height='804' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>The first visit ends the walk</title>\n" ++
  "<desc id='desc'>Paths from two stop at zero or eight. The first two centered marked " ++
  "counts are six and 148. Doubling gives mean exit time 12 and second moment 296. " ++
  "Four reciprocal laws give quadratic characters. A fifth fails multiplicativity.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.3 Astra and OpenAI GPT-6.2 Sol -->\n" ++
  "<rect width='1400' height='804' fill='#fff'/><rect width='700' height='804' fill='#091c30'/>\n" ++
  field v ++ panel q v ++ "</svg>\n"

end ExitWalk

open ExitWalk

def main (args : List String) : IO Unit := do
  check (args == [] || args == ["--check"]) "usage: ExitWalk.lean [--check]"
  let q ← checkWalk
  checkSines
  checkLog
  checkThresholds
  let svg := plate q
  let file := "notes/figures/physics/14-exit-walk.svg"
  if args.isEmpty then
    IO.FS.writeFile file svg
    IO.println s!"Wrote {file}"
  else
    check ((← IO.FS.readFile file) == svg) "plate 14 differs"
    IO.println "Plate 14 matches."
