/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
import Init

/-! Reproduce the deterministic finite-word simulation and plate 16. -/

namespace RandomPlate

def pi : Float := 3.141592653589793

structure Profile where
  turn : Float
  radius : Float
  rate : Float

structure System where
  slow : Profile
  fast : Profile
  weight : Float

def equalRates : System := ⟨⟨2*pi/3, 1.5, 0.5⟩, ⟨2*pi/4, 1.5, 0.5⟩, 0.5⟩
def unequalRates : System := {equalRates with fast.rate := 0.75}

def Profile.velocity (P : Profile) (v : Float) : Float :=
  P.turn / (1 + Float.exp (P.rate * (v - P.radius * P.radius)))

def Profile.tail (P : Profile) (v : Float) : Float :=
  let e := Float.exp (P.rate * (P.radius * P.radius - v))
  let log := if e < 0.00001 then e * (1 - e / 2 + e * e / 3) else Float.log (1 + e)
  P.turn / P.rate * log

def Profile.amplitude (P : Profile) : Float :=
  P.turn * Float.exp (P.rate * P.radius * P.radius)

structure Point where
  x : Float
  y : Float

def Point.potential (z : Point) (S : System) : Float :=
  let t := z.x*z.x + z.y*z.y
  let s := t - 2*z.x + 1
  S.weight * S.slow.tail t + (1-S.weight) * S.fast.tail s

def Point.twist (z : Point) (P : Profile) (center : Float) : Point :=
  let x := z.x - center
  let a := P.velocity (x*x + z.y*z.y)
  let c := Float.cos a
  let s := Float.sin a
  ⟨center + c*x - s*z.y, s*x + c*z.y⟩

def polarPotential (S : System) (t c : Float) : Float :=
  let s := t + 1 - 2*Float.sqrt t*c
  S.weight * S.slow.tail t + (1-S.weight) * S.fast.tail s

/-- For these positive profiles the chart is strictly radial for `t > 1`.
The checks below certify that the chosen contours enclose the unit disk numerically. -/
def upperBracket (u : Float) : Float :=
  u + 2*Float.sqrt (u+10) + 20

def contour (S : System) (u c : Float) : Float := Id.run do
  let V := Float.exp (-S.slow.rate*u)
  let mut lo := 1
  let mut hi := upperBracket u
  for _ in [:48] do
    let mid := (lo+hi)/2
    if polarPotential S mid c > V then
      lo := mid
    else
      hi := mid
  return (lo+hi)/2

structure Level where
  energy : Float
  enclosed : Float

def level (S : System) (u : Float) (angles : Nat) : Level := Id.run do
  let p := S.weight
  let q := 1-p
  let V := Float.exp (-S.slow.rate*u)
  let step := 2*pi/angles.toFloat
  let mut D := 0
  let mut enclosed := 0
  for j in [:angles] do
    let θ := j.toFloat * step
    let c := Float.cos θ
    let t := contour S u c
    let r := Float.sqrt t
    let s := t + 1 - 2*r*c
    let W₀ := p * S.slow.velocity t
    let W₁ := q * S.fast.velocity s
    let ρ := S.slow.rate*V / (W₀ + W₁*(1-c/r))
    let Yu := -2*r*Float.sin θ * (W₁/q) * W₀/(S.slow.rate*V)
    D := D + q/(2*p)*ρ*Yu*Yu
    enclosed := enclosed + t
  return ⟨step*D, step*enclosed⟩

/-- `g(v)` is the enclosed area in the convention `dt dθ`.
The finite integral of `g / D` uses the measured contour and angular flux. -/
def driftIntegral (S : System) (u₀ u : Float) (slices angles : Nat) : Float := Id.run do
  let step := (u-u₀)/slices.toFloat
  let mut total := 0
  for j in [:slices] do
    let L := level S (u₀ + (j.toFloat+0.5)*step) angles
    total := total + L.enclosed/L.energy
  return total*step

def endpointClock (S : System) (u : Float) (L : Level) : Float :=
  pi*u/(S.fast.rate*L.energy)

def tailClock (S : System) (u : Float) : Float :=
  let α := S.slow.rate
  let β := S.fast.rate
  let p := S.weight
  let q := 1-p
  let D := if α == β then
    β/(3*p*q) * Float.sqrt u * Float.exp (-2*β*u)
  else
    let a := Float.log (p*S.slow.amplitude/α)/α
    let c₁ := S.fast.amplitude
    let k := 4*β
    2*q*c₁*c₁*Float.sqrt (2*pi)/(p*k*Float.sqrt k) *
      Float.sqrt (Float.sqrt u) * Float.exp (-2*β*(a+1+u)+4*β*Float.sqrt u)
  pi*u/(β*D)

def next (state : UInt64) : UInt64 :=
  let state := state ^^^ (state >>> 12)
  let state := state ^^^ (state <<< 25)
  state ^^^ (state >>> 27)

def sampleLetter (state : UInt64) : Bool :=
  (state * 2685821657736338717) >>> 63 == 0

def sampleSeed (i : Nat) : UInt64 :=
  (i.toUInt64+1) * 11400714819323198485 + 6174517289280456

def fixedStart : Point := ⟨0.41, 0.36⟩

def startAt (i : Nat) : Point :=
  if i % 2 == 0 then fixedStart else ⟨-0.84, 0.72⟩

structure Clock where
  u : Float
  finite : Float
  endpoint : Float
  asymptotic : Float
  deriving Inhabited

def clocks (S : System) (levels : Array Float) : Array Clock :=
  levels.map fun u ↦
    ⟨u, driftIntegral S 3 u 128 96, endpointClock S u (level S u 192), tailClock S u⟩

structure Sample where
  hit : Array Nat
  lowest : Float
  deriving Inhabited

/-- Record every first crossing, retaining `cap+1` as the censoring marker.
The first `horizon` letters also give a separate maximum reading. -/
def simulate (S : System) (barriers : Array Float) (horizon cap : Nat) (i : Nat) :
    Sample := Id.run do
  let mut state := sampleSeed i
  let mut z := startAt i
  let mut lowest := z.potential S
  let mut hit := Array.replicate barriers.size (cap+1)
  let mut j := 0
  for k in [:cap+1] do
    if k != 0 then
      state := next state
      z := if sampleLetter state then z.twist S.slow 0 else z.twist S.fast 1
    let v := z.potential S
    if k <= horizon then
      lowest := min lowest v
    while j < barriers.size && v <= barriers[j]! do
      hit := hit.set! j k
      j := j+1
    if k >= horizon && j == barriers.size then
      break
  return ⟨hit, lowest⟩

structure Report where
  label : String
  clocks : Array Clock
  maximumClocks : Array Clock
  horizon : Nat
  cap : Nat
  trials : Array Sample

def runBatch (label : String) (S : System) (runs : Nat) : Report := Id.run do
  let C := clocks S #[6, 7, 8]
  let shift := 1/(2*S.fast.rate)
  let G := clocks S #[7-shift, 7, 7+shift]
  let horizon := C[1]!.finite.toUInt64.toNat
  let cap := max horizon (Float.ceil ((4 : Float)*C[2]!.finite)).toUInt64.toNat
  let barriers := C.map fun c ↦ Float.exp (-S.slow.rate*c.u)
  let mut trials := #[]
  for i in [:runs] do
    trials := trials.push (simulate S barriers horizon cap i)
  return ⟨label, C, G, horizon, cap, trials⟩

def fraction (xs : Array α) (p : α → Bool) : Float :=
  (xs.foldl (fun n x ↦ if p x then n+1 else n) (0 : Nat)).toFloat / xs.size.toFloat

def realMean (xs : Array α) (f : α → Float) : Float :=
  xs.foldl (fun n x ↦ n + f x) 0 / xs.size.toFloat

def survival (R : Report) (j : Nat) (x : Float) : Float :=
  fraction R.trials (fun s ↦ (s.hit[j]!).toFloat > x)

def truncatedMean (R : Report) (j : Nat) : Float :=
  realMean R.trials (fun s ↦ (min R.cap s.hit[j]!).toFloat)

def maximumCdf (S : System) (R : Report) (j : Nat) : Float :=
  let barrier := Float.exp (-S.slow.rate*R.maximumClocks[j]!.u)
  fraction R.trials (fun s ↦ s.lowest > barrier)

def fixed (x : Float) (digits : Nat := 3) : String :=
  let s := toString x
  let fields := s.splitOn "."
  match fields with
  | a :: b :: _ => a ++ "." ++ String.ofList (b.toList.take digits)
  | _ => s

def showReport (S : System) (R : Report) : IO Unit := do
  IO.println s!"{R.label}: {R.trials.size} sampled words, censor {R.cap}, max horizon {R.horizon}"
  IO.println "b  integral  endpoint  asymptote  mean(capped)  censored  survival at 0.5, 1, 2 integrals"
  for j in [:R.clocks.size] do
    let c := R.clocks[j]!
    let probs := [0.5, 1, 2].map fun x ↦ fixed (survival R j (x*c.finite))
    let refineIntegral := driftIntegral S 3 c.u 256 192
    let halfSize := R.trials.size/2
    let atClock := fun side ↦ fraction ((Array.range halfSize).map fun i ↦ R.trials[2*i+side]!)
      (fun s ↦ s.hit[j]!.toFloat > c.finite)
    IO.println s!"{c.u}  {fixed c.finite 1}  {fixed c.endpoint 1}  {fixed c.asymptotic 1}  {fixed (truncatedMean R j) 1}  {fixed (survival R j R.cap.toFloat)}  {probs}"
    IO.println s!"  refined/finite {fixed (refineIntegral/c.finite) 6}, different starts ({halfSize} each) at one finite clock {fixed (atClock 0)}, {fixed (atClock 1)}"
  for j in [:R.maximumClocks.size] do
    let c := R.maximumClocks[j]!
    let x := j.toFloat-1
    IO.println s!"max x={fixed x 1}: empirical {fixed (maximumCdf S R j)}, finite {fixed (Float.exp (-R.horizon.toFloat/c.finite))}, Gumbel {fixed (Float.exp (-Float.exp (-x)))}"

def navy := "#091c30"
def ink := "#142c3c"
def aqua := "#65dfd7"
def gold := "#ffd283"
def ice := "#bcd6e4"
def teal := "#087c78"
def rule := "#c7d9df"

def label (x y : Nat) (body color : String) (size : Nat := 19)
    (strong : Bool := false) (anchor : String := "start") : String :=
  let w := if strong then "700" else "400"
  s!"<text x='{x}' y='{y}' fill='{color}' font-size='{size}' font-weight='{w}' text-anchor='{anchor}'>{body}</text>
"

def line (x₀ y₀ x₁ y₁ : Nat) (color : String) : String :=
  s!"<line x1='{x₀}' y1='{y₀}' x2='{x₁}' y2='{y₁}' stroke='{color}' stroke-width='1.5'/>
"

def dot (x y r : Float) (color : String) : String :=
  s!"<circle cx='{fixed x 2}' cy='{fixed y 2}' r='{r}' fill='{color}'/>
"

def X (x : Float) : Float := 333 + 60*x
def Y (y : Float) : Float := 433 - 60*y

def occupationField (S : System) (n : Nat) (seed : Nat) : String := Id.run do
  let mut dots := ""
  let mut z := fixedStart
  let mut state := sampleSeed seed
  for j in [:n+1] do
    if j % 29 == 0 then
      let c := if 3*j < n then "#247fa5" else if 3*j < 2*n then "#4bc7c2" else "#fac56f"
      dots := dots ++ dot (X z.x) (Y z.y) 1.3 c
    state := next state
    z := if sampleLetter state then z.twist S.slow 0 else z.twist S.fast 1
  return dots

def barrierPath (S : System) (b : Float) : String := Id.run do
  let mut path := ""
  for j in [:181] do
    let θ := 2*pi*j.toFloat/180
    let c := Float.cos θ
    let r := Float.sqrt (contour S b c)
    path := path ++ s!"{if j == 0 then "M" else "L"}{fixed (X (r*c)) 2},{fixed (Y (r*Float.sin θ)) 2} "
  return s!"<path d='{path}Z' fill='none' stroke='{ice}' stroke-opacity='.85' stroke-dasharray='5 6'/>
"

def field (R : Report) : String :=
  label 44 54 "DISK ORBITS     /     16" aqua 17 true ++
  label 44 103 "Two smooth twists, one random word" "#fff" 32 true ++
  label 44 145 "Equal decay rates · positive turns about 0 and 1" ice 20 ++
  label 44 177 s!"{R.horizon} letters · every 29th position plotted" ice 19 ++
  "<g clip-path='url(#field)'>
" ++
  line 62 433 637 433 "#284557" ++ line 333 211 333 660 "#284557" ++
  "<g opacity='.72'>
" ++ occupationField equalRates R.horizon 0 ++ "</g>
" ++
  barrierPath equalRates 7 ++ dot (X 0) (Y 0) 5 "#fff" ++ dot (X 1) (Y 0) 5 "#fff" ++
  label 326 459 "0" "#fff" 15 true ++ label 389 459 "1" "#fff" 15 true ++
  "</g>
" ++ line 44 704 656 704 "#365366" ++
  dot 51 738 5 "#247fa5" ++ label 62 744 "Early" ice 16 ++
  dot 142 738 5 "#4bc7c2" ++ label 153 744 "Middle" ice 16 ++
  dot 258 738 5 "#fac56f" ++ label 269 744 "Late" ice 16 ++
  "<g stroke-dasharray='5 6'>" ++ line 364 738 405 738 ice ++ "</g>
" ++
  label 416 744 "Passage level u = 7" ice 16

def proofPanel (P Q : Report) : String := Id.run do
  let mut s := label 744 54 "PROOF DIAGRAM" teal 17 true ++
    label 744 103 "The clock for a high first hit" ink 34 true ++
    label 744 154 "1   A radial test f grows to T(b) / (2π) at the barrier." ink 19 ++
    label 744 190 "2   The drift tends to 1 / (2π). The edge bands take o(T) steps." ink 19 ++
    label 744 226 "3   Discount the sum up to the first hit by exp(−s / T)." ink 19 ++
    "<rect x='744' y='250' width='612' height='73' rx='9' fill='#e5f3f2'/>
" ++
    label 1050 296 "L(s) = (1 − L(s)) / s    ⇒    L(s) = 1 / (1 + s)" teal 24 true "middle" ++
    label 744 365 "PASSAGE SURVIVAL IN THE SIMULATION" teal 16 true ++
    label 744 401 s!"Fraction taking more than one finite drift integral · {P.trials.size} words per system" ink 17 ++
    line 744 427 1356 427 rule ++
    label 752 455 "Level b" ink 17 true ++
    label 953 455 "Equal rates" ink 17 true "middle" ++
    label 1123 455 "Unequal rates" ink 17 true "middle" ++
    label 1289 455 "Exp(1)" ink 17 true "middle"
  for j in [:3] do
    let y := 495 + 38*j
    let e := P.clocks[j]!
    let u := Q.clocks[j]!
    s := s ++ label 752 y (toString (6+j)) ink ++
      label 953 y (fixed (survival P j e.finite)) ink 19 false "middle" ++
      label 1123 y (fixed (survival Q j u.finite)) ink 19 false "middle" ++
      label 1289 y "0.368" ink 19 false "middle"
  return s ++ line 744 598 1356 598 rule ++
    label 744 636 "The limiting passage time has an exponential law." ink 20 true ++
    label 744 668 "Shifting the level by x / (2β) multiplies its clock by eˣ." ink 18 ++
    label 744 700 "This gives the Gumbel law for the maximum." ink 18 ++
    label 744 744 "The table uses finite quadrature and pseudorandom letters." teal 17

def plate (P Q : Report) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 776' width='1400' height='776' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>
" ++
  "<title id='title'>A random twist orbit and the high passage clock</title>
" ++
  "<desc id='desc'>On the left, a simulated orbit about two centers, colored by time, with a dashed " ++
  "potential barrier. On the right, the discounted drift argument that gives the exponential " ++
  "passage limit, and finite survival fractions for equal and unequal decay rates.</desc>
" ++
  "<!-- Apache 2.0 · Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra -->
" ++
  "<defs><clipPath id='field'><rect x='39' y='194' width='622' height='491'/></clipPath></defs>
" ++
  "<rect width='1400' height='776' fill='#fff'/><rect width='700' height='776' fill='" ++ navy ++ "'/>
" ++
  field P ++ proofPanel P Q ++ "</svg>
"

def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def checkClocks (S : System) (R : Report) : IO Unit := do
  check (S.weight == 0.5) "the current letter source uses equal weights"
  let V := Float.exp (-3*S.slow.rate)
  check (polarPotential S 1 (-1) > V) "lower end of radial bracket"
  check (polarPotential S (upperBracket 3) 1 < Float.exp (-9*S.slow.rate))
    "upper end of radial bracket"
  for c in R.clocks do
    let refined := driftIntegral S 3 c.u 256 192
    check (Float.abs (refined/c.finite - 1) < 0.001) "quadrature refinement"
  for s in R.trials do
    check (s.hit[0]! ≤ s.hit[1]! && s.hit[1]! ≤ s.hit[2]!) "nested passage times"

end RandomPlate

open RandomPlate

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--check"] do throw (IO.userError "expected --check or no flags")
  let P := runBatch "equal" equalRates 256
  checkClocks equalRates P
  showReport equalRates P
  let Q := runBatch "unequal" unequalRates 256
  checkClocks unequalRates Q
  showReport unequalRates Q
  let path := "notes/figures/physics/16-random-twist.svg"
  let svg := plate P Q
  if args == [] then
    IO.FS.writeFile path svg
    IO.println s!"Wrote {path}"
  else
    check ((← IO.FS.readFile path) == svg) "plate 16 differs"
    IO.println "Plate 16 matches."
