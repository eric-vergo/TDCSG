/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing.SquareLift
import Std.Data.HashSet

/-!
# Orbit lifts and shortest phase pairs

Run `lake env lean --run scripts/smoothing/SquareLift.lean --check`. Omit the flag to
regenerate plate 15.
Distances count letters in chronological order. The breadth-first search uses exact finite
arithmetic. Floating point is used only for the coordinates in the drawing.
-/

open TDCSG.Smoothing TDCSG.Smoothing.FourierOrbit TDCSG.Smoothing.SquareLift
open TDCSG.MatchingCode TDCSG.MatchingCode.Five

example (l r : Bool) (x y : Site) (hxy : x ≠ y) :
    action (3 / 2) (1 / endpointLogOdds) 4 l r (Equiv.refl Site) (pairPhase x y) := by
  rw [action_eq_table order_four]
  exact table_pair x y hxy

example (l r : Bool) (V : Code Site) :
    let h := 2 / (endpointLogOdds + threeQuarterLogOdds)
    CollectiveKL (action (1 / 2 + h * threeQuarterLogOdds) h 3 l r) V → ∀ x, V x = 0 :=
  fun hv ↦ five_zero order_three l r hv

example (l r : Bool) (V : Code Site)
    (hv : CollectiveKL (action (3 / 2) (1 / endpointLogOdds) 4 l r) V) :
    ∀ x, V x = 0 := five_zero order_four l r hv

example : RogueKL Site := rogueKL Site

namespace SquarePlate

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

/-- Each entry packs an output site and its accumulated exponent, indexed by input site. -/
abbrev State := Array Nat

def identity (k n : Nat) := (Array.range k).map (· * n)

def generator {k : Nat} (C : Chart k) (n : Nat) (l : Letter) : State :=
  (List.finRange k).toArray.map fun i ↦
    let j := C.next l.1 l.2 i
    j.val * n + if C.radiusSq l.1 (C.site i) = C.active then (if l.2 then 1 else n - 1) else 0

def follow (n : Nat) (u v : State) : State :=
  u.map fun t ↦
    let b := v[t / n]!
    b / n * n + ((b % n + t % n) % n)

def pairs (n : Nat) (s : State) : Bool :=
  n == 8 && (s.map (· % n)).qsort (· < ·) == #[0, 0, 0, 0, 2, 6]

structure Stats where
  planar : Nat
  lifted : Nat
  kernel : Nat
  distances : Array (Nat × Nat)
  deriving BEq, Repr

/-- The finite charts have no center hits. Site and phase determine every extension.
Keep only previously unseen states at each exact distance. -/
def search {k : Nat} (C : Chart k) (letters : List Letter) : IO Stats := do
  let n := if C.quarter then 8 else 6
  for i in List.finRange k do
    for side in [false, true] do
      let d := C.radiusSq side (C.site i)
      check (d == C.active || d == C.fixed) "unmodeled radius"
  let generators := letters.map (generator C n)
  let start := identity k n
  let mut seen := ({} : Std.HashSet State).insert start
  let mut layer := #[start]
  let mut planar : Std.HashSet State := {}
  let mut kernel := 0
  let mut depth := 0
  let mut distances := #[]
  while !layer.isEmpty do
    let mut next := #[]
    let mut count := 0
    for s in layer do
      let p := s.map (· / n)
      planar := planar.insert p
      if p == Array.range k then
        kernel := kernel + 1
        let e := s.map (· % n)
        let sum := e.foldl (· + ·) 0
        check (match k with
          | 4 => sum % 3 == 0
          | 5 => e.all (· % 3 == 0)
          | 6 => sum % 8 == 0 && e.all (· % 2 == 0)
          | _ => false) "kernel congruences"
        if pairs n s then count := count + 1
      for g in generators do
        let v := follow n s g
        if !seen.contains v then
          seen := seen.insert v
          next := next.push v
    if count != 0 then distances := distances.push (depth, count)
    depth := depth + 1
    layer := next
  return ⟨planar.size, seen.size, kernel, distances⟩

def compare {k : Nat} (C : Chart k) (letters : List Letter) (expected : Stats) : IO Unit := do
  let actual ← search C letters
  IO.println s!"{k} sites, {letters} → {repr actual}"
  check (actual == expected) "unexpected group or pair lengths"

def allChecks : IO Unit := do
  let signs := [A, B, back A, back B]
  compare trianglesAtEdge signs ⟨12, 5184, 432, #[]⟩
  compare trianglesAtVertex signs ⟨60, 1920, 32, #[]⟩
  compare squaresAtEdge signs ⟨120, 122880, 1024, #[(10, 26), (12, 4)]⟩
  for l in [A, back A] do
    for r in [B, back B] do
      let d := if l.2 == r.2 then #[(20, 30)] else #[(14, 14), (16, 12), (18, 4)]
      compare squaresAtEdge [l, r] ⟨120, 122880, 1024, d⟩
  let w := loopWord.foldl (fun u l ↦ follow 8 u (generator squaresAtEdge 8 l)) (identity 6 8)
  check (w == #[2, 8, 16, 24, 38, 40]) "ten-letter loop"
  IO.println "Every group, diagonal congruence, distance histogram and phase pair passed."


def navy := "#091c30"
def ice := "#d8eff5"
def aqua := "#7ce8dc"
def gold := "#ffce77"
def ink := "#102b40"
def teal := "#007568"
def rust := "#aa4622"
def rule := "#bad1db"

def px (x : Float) : String :=
  let i := (x.abs * 10 + 0.5).toUInt64.toNat
  (if x < 0 then "-" else "") ++ s!"{i / 10}.{i % 10}"

def fl (r : ℚ) : Float := r.num.toFloat / r.den.toFloat

def label (x y : Float) (text color : String) (size := 19) (bold := false)
    (anchor := "start") : String :=
  s!"<text x='{px x}' y='{px y}' fill='{color}' font-size='{size}' " ++
  s!"text-anchor='{anchor}' font-weight='{if bold then 700 else 400}'>{text}</text>\n"

def line (x y u v : Float) (color : String) (w : Float := 2) : String :=
  s!"<path d='M{px x} {px y}L{px u} {px v}' stroke='{color}' stroke-width='{px w}'/>\n"

def dot (x y r : Float) (fill : String) (color := "none") (w : Float := 2) : String :=
  s!"<circle cx='{px x}' cy='{px y}' r='{px r}' fill='{fill}' stroke='{color}' " ++
  s!"stroke-width='{px w}'/>\n"

def center (x y : Float) (color : String) : String :=
  line (x-6) y (x+6) y color 3 ++ line x (y-6) x (y+6) color 3

/-- Oppositely directed edges are offset slightly toward their own center. -/
def arrow (x y u v : Float) (color : String) (split : Bool) : String :=
  let d := Float.sqrt ((u-x)*(u-x) + (v-y)*(v-y))
  let side := if split then 4.5 else 0
  let a := Float.atan2 (v-y) (u-x) * 57.29577951308232
  s!"<g transform='translate({px x} {px y}) rotate({px a}) translate(0 {px (-side)})'>\n" ++
  line 0 0 d 0 color 3 ++
  s!"<path d='M{px (d/2 - 6)} -6l15 6 -15 6z' fill='{color}'/></g>\n"

/-- Draw positive cycles from the exact chart. The only center hit has a ring around the cross. -/
def diagram {k : Nat} (C : Chart k) (x y scale shift : Float) (order count : String) : String :=
  Id.run do
  let X := fun i ↦ x + (fl (C.site i).1 - shift) * scale
  let Y := fun i ↦ y - fl (C.site i).2 * Float.sqrt (fl (Chart.weight C.quarter)) * scale
  let cx := fun side ↦ x + (fl (Chart.coordinate side) - shift) * scale
  let mut s := label x (y-113) s!"{k} sites   ·   {order}" "#fff" 21 true "middle" ++
    s!"<clipPath id='orbit{k}'><rect x='{px (x-151)}' y='{px (y-95)}' width='302' " ++
    s!"height='190'/></clipPath>\n<g clip-path='url(#orbit{k})'>\n"
  for side in [false, true] do
    let c := if side then gold else aqua
    let r := scale * Float.sqrt (fl C.fixed)
    if (List.finRange k).any (fun i ↦ C.radiusSq side (C.site i) == C.fixed) then
      s := s ++ "<g opacity='0.72' stroke-dasharray='4 6'>" ++
        dot (cx side) y r "none" c 1.8 ++ "</g>\n"
    for i in List.finRange k do
      let j := C.next side true i
      if j != i then
        let shared := C.next (!side) true j == i
        s := s ++ arrow (X i) (Y i) (X j) (Y j) c shared
  for i in List.finRange k do
    if k == 6 then
      s := s ++ dot (X i) (Y i) 14 "#fff" navy 2 ++
        label (X i) (Y i+5.5) (toString (i.val+1)) navy 16 true "middle"
    else if C.radiusSq true (C.site i) == 0 then
      s := s ++ dot (X i) (Y i) 12 navy "#fff" 3
    else
      s := s ++ dot (X i) (Y i) 8 "#fff" navy 2
  return s ++ center (cx false) y aqua ++ center (cx true) y gold ++ "</g>\n" ++
    label x (y + 119) count ice 17 false "middle"

def field : String :=
  label 44 54 "DISK ORBITS     /     15" aqua 17 true ++
  label 44 103 "Four orbits of smooth twists" "#fff" 36 true ++
  center 51 141 aqua ++ label 67 147 "Left (A)" aqua ++
  center 178 141 gold ++ label 194 147 "Right (B)" gold ++
  "<g stroke-dasharray='4 6'>" ++ line 321 141 365 141 ice ++ "</g>\n" ++
  label 377 147 "Circle of zero turn" ice ++
  diagram (triangleAtCenter false) 183 305 91 0.25 "order 3" "3 permutations · infinitely many lifts" ++
  diagram trianglesAtEdge 513 305 82 0.5 "order 3" "12 permutations · 5,184 lifts" ++
  diagram trianglesAtVertex 183 570 146 0.5 "order 3" "60 permutations · 1,920 lifts" ++
  diagram squaresAtEdge 513 570 112 0.5 "orders 3 and 4" "120 permutations · 122,880 lifts" ++
  line 44 717 656 717 "#365366" 1.5 ++
  label 44 751 "A fixed site can still carry a changing phase." gold 21 true ++
  label 44 782 "On the first triangle, B fixes every site but spins the ringed one." ice 19

def axes : String := Id.run do
  let mut s := label 744 54 "PROOF DIAGRAM" teal 17 true ++
    label 744 103 "A return with two phases" ink 36 true ++
    label 744 145 "At squared distance D, divide the profile value by the order." ink 20 ++
    label 744 177 "For the squares, ¾ ÷ 3 and 1 ÷ 4 give the same quarter turn." ink 20 ++
    label 744 219 "SITES" teal 16 true ++
    label 916 219 "D FOR MOTION" teal 16 true "middle" ++
    label 1098 219 "D FOR ZERO TURN" teal 16 true "middle" ++
    label 1285 219 "TURN" teal 16 true "middle"
  for (j, a, f, angle) in [(3, "1", "3", "⅓"), (4, "1", "4", "⅓"), (5, "¼", "7/4", "⅓"),
      (6, "½", "5/2", "¼")] do
    let y := (252 : Float) + (j-3).toFloat*32
    s := s ++ label 767 y (toString j) ink 20 true "middle" ++
      label 916 y a ink 20 false "middle" ++ label 1098 y f ink 20 false "middle" ++
      label 1285 y angle ink 20 true "middle"
  return s ++ line 744 370 1356 370 rule 1.5 ++
    label 744 403 "SIX SITES     /     TEN SIGNED STEPS" teal 16 true ++
    label 744 435 "Follow sites 1 and 5 from left to right. A minus reverses a turn." ink 19

def traceLoop : String := Id.run do
  let X := fun j : Nat ↦ (808 : Float) + j.toFloat * 47
  let Y := fun i : Site ↦ (503 : Float) + i.val.toFloat * 34
  let mut s := label 744 474 "Site" ink 16 true ++ label 1332 474 "Phase" ink 16 true "middle"
  for i in List.finRange 6 do
    let c := if i == 0 then teal else if i == 4 then rust else ink
    let phaseName := match (ticks loopWord i).val with
      | 2 => "+i"
      | 6 => "−i"
      | _ => "1"
    s := s ++ line (X 0) (Y i) (X 10) (Y i) "#dbe7ec" 1.4 ++
      label 759 (Y i + 6) (toString (i.val+1)) c 18 true "middle" ++
      label 1332 (Y i + 6) phaseName c 20 true "middle"
    for j in [:11] do s := s ++ dot (X j) (Y i) 3 rule
  for j in [:10] do
    let l := loopWord[j]!
    let name := (if l.1 then "B" else "A") ++ (if l.2 then "" else "−")
    s := s ++ label (X j + 23.5) 474 name ink 16 true "middle"
  for (i, c) in [(0, teal), (4, rust)] do
    let row := fun j ↦ Y (dest (loopWord.take j) i)
    for j in [:10] do
      s := s ++ line (X j) (row j) (X (j+1)) (row (j+1)) "#fff" 8 ++
        line (X j) (row j) (X (j+1)) (row (j+1)) c 4
    for j in [:11] do s := s ++ dot (X j) (row j) 6 c "#fff" 1.5
  return s ++ line 744 717 1356 717 rule 1.5 ++
    label 744 751 "All six sites return. Only two phases change." ink 21 true ++
    label 744 782 "Each moving step adds or subtracts an eighth turn of spin." ink 19

def plate : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 1400 804' width='1400' height='804' " ++
  "font-family='Helvetica,Arial,sans-serif' role='img' aria-labelledby='title desc'>\n" ++
  "<title id='title'>Four orbits of smooth twists and a return with two phases</title>\n" ++
  "<desc id='desc'>Triangles give three, four or five sites. The adjacent squares have six " ++
  "sites at both orders three and four. A ten-step word returns all six, with phases i at " ++
  "site one and minus i at site five. Each other phase is one.</desc>\n" ++
  "<!-- Apache 2.0 · Eric Vergo and OpenAI GPT-6.3 Astra -->\n" ++
  "<rect width='1400' height='804' fill='#fff'/><rect width='700' height='804' fill='#091c30'/>\n" ++
  field ++ axes ++ traceLoop ++ "</svg>\n"

end SquarePlate

open SquarePlate

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--check"] do throw (IO.userError "expected --check or no flags")
  allChecks
  let path := "notes/figures/physics/15-square-lift.svg"
  if args == [] then
    IO.FS.writeFile path plate
    IO.println s!"Wrote {path}"
  else
    check ((← IO.FS.readFile path) == plate) "plate 15 differs"
    IO.println "Plate 15 matches."
