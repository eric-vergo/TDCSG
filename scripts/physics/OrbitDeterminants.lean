/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import Std

/-!
# Exact finite tests for signed orbit determinants

Run with `lake env lean --run scripts/physics/OrbitDeterminants.lean`.
All comparisons use integers. The script checks finite examples, including
the choice of observable. It proves no infinite determinant identity.
-/

namespace OrbitDeterminants

abbrev G := Int × Int

def scale (n : Int) (x : G) : G := (n * x.1, n * x.2)
def add (x y : G) : G := (x.1 + y.1, x.2 + y.2)
def mul (x y : G) : G := (x.1 * y.1 - x.2 * y.2, x.2 * y.1 + x.1 * y.2)
def conj (x : G) : G := (x.1, -x.2)
def one : G := (1, 0)
def zero : G := (0, 0)
def i : G := (0, 1)

def check (test : Bool) (message : String) : IO Unit := do
  unless test do throw (IO.userError message)

structure Sector where
  name : String
  values : Array G
  spin : Bool := true
  character : Bool := true

def sectors : List Sector :=
  [⟨"unsigned", #[one], false, true⟩, { name := "trivial", values := #[one] },
   { name := "chi3", values := #[zero, one, scale (-1) one] },
   { name := "chi3 lifted to 6", values := #[zero, one, zero, zero, zero, scale (-1) one] },
   { name := "mod 3 control", values := #[scale (-1) one, one, one], character := false }] ++
    [0, 1, 2, 3].map fun k ↦
      let t := #[one, i, scale (-1) one, conj i][k]!
      { name := s!"chi5^{k}", values := #[zero, one, t, conj t, mul t t] }

def Sector.read (s : Sector) (n : Nat) : G := s.values[n % s.values.size]!

/-- The entries encode digits 0,1,2 and resets 12,13 to the roots 2,3. -/
abbrev Word := Array Nat

def child (b r d : Nat) := b * r + d - 2 * (b - 2)

def move (b q r d : Nat) : Nat :=
  if d ≥ 10 then (d - 10) % q else child b (r + q) d % q

/-- Push a whole Fourier vector on *pairs* of residues through the original
monomials. Drop any result whose first coordinate has lost exact order. -/
def checkTorsion (b : Nat) (s : Sector) : IO Unit := do
  let q := s.values.size
  for a in [:q] do
    check ((s.read a != zero) == (a.gcd q == 1)) s.name
    for t in [:q] do check (s.read (a * t) == mul (s.read a) (s.read t)) s.name
  for r in [:q] do
    for d in List.range b ++ [12, 13] do
      let mut out := Array.replicate (q*q) zero
      let mut expected := out
      for x in [:q] do
        if x.gcd q != 1 then continue
        let y := x * r % q
        let u := if d ≥ 10 then y else x
        let v := if d ≥ 10 then (d-10) * y else b * (y + q) + d*x - 2*(b-2)*x
        if u.gcd q == 1 then
          out := out.modify (u*q + v%q) (add (conj (s.read x)))
        let coeff := if d ≥ 10 then s.read r else one
        expected := expected.set! (x*q + x * move b q r d % q) (mul coeff (conj (s.read x)))
      check (out == expected) s!"{s.name} pushforward b={b}, r={r}, d={d}"

/-- A literal sharp history. Each entry denotes one inverse generator letter. -/
abbrev History := Array Bool

def repeatWord (w : History) (n : Nat) : History := Id.run do
  let mut v := #[]
  for _ in [:n] do v := v ++ w
  return v

/-- Recover one block backwards from its integer, independently of path enumeration.
The ternary second register is Z, and the observed history is UZ. -/
def block (b n : Nat) : Word := Id.run do
  let mut r := n
  let mut ds := #[]
  for _ in [:n] do
    if r < 4 then break
    let x := r + 2 * (b-2)
    ds := ds.push (x % b)
    r := x / b
  return #[10 + r] ++ ds.reverse

def checkLoop (b n : Nat) : IO Unit := do
  let mut u := Array.replicate 5 false
  let mut z := Array.replicate 5 true
  let initial := if b == 2 then z else u ++ z
  let mut exponent := 1
  for d in block b n do
    let v := if b == 2 then z else u ++ z
    if d ≥ 10 then
      u := v
      z := repeatWord v (d - 10 - (b-2))
      exponent := d - 10
    else
      z := repeatWord z b ++ repeatWord u d
      exponent := child b exponent d
    let w := if b == 2 then z else u ++ z
    let stretch := if d ≥ 10 then (d-10) * v.size else b*v.size + d*u.size - 2*(b-2)*u.size
    check (w.size == stretch && w == repeatWord initial exponent && 2*u.size ≤ w.size)
      s!"sharp history b={b}, n={n}, d={d}"
  check (exponent == n) s!"block inversion at {n}"

structure Path where
  labels : Word
  weight : Nat
  sign : Int
  primitive : Bool
  marked : Bool

/-- Strict comparison with every nontrivial rotation selects one representative
of a primitive orbit. Include the side at each word boundary. -/
def least (w : Word) : Bool := Id.run do
  for j in [1:w.size] do
    let mut lower := false
    for k in [:w.size] do
      let x := w[k]!
      let y := w[(k+j)%w.size]!
      if x != y then
        lower := x < y
        break
    unless lower do return false
  return true

/-- Read in cyclic order from a marker. For ternary, append to n−1. -/
def clock (b : Nat) (w : Word) : Nat := Id.run do
  let start := w.findIdx (· ≥ 10)
  if start == w.size then return b^w.size
  let mut total := 1
  let mut value := 0
  for k in [:w.size] do
    let d := w[(start+k)%w.size]!
    if d ≥ 10 then
      if k != 0 then total := total * (value + (b-2))
      value := d - 10 - (b-2)
    else
      value := b * value + d
  return total * (value + (b-2))

/-- Input 0/1 denotes low/high on the current side, and 2 switches sides.
The returned winding uses the positive-twist table. -/
def half (upper : Bool) (t : Nat) : Nat × Bool :=
  if t == 2 then (1, !upper) else (t + upper.toNat, upper)

def decode (b len index : Nat) (upper : Bool) : Option Path := Id.run do
  let mut side := upper
  let mut num := index
  let mut winding := 0
  let mut edges := #[]
  let mut labels := #[]
  for _ in [:len] do
    let l := num % b
    let r := num / b % b
    edges := edges.push (side.toNat * b*b + num % (b*b))
    num := num / (b*b)
    let (m, mid) := half side l
    let (n, next) := half mid r
    side := next
    winding := winding + m + n
    let d := if l == 2 && r == 2 then 2 else if l == 2 || r == 2 then 0
      else if m%2 == n%2 then m%2 else 12 + m%2
    labels := labels.push d
  if side != upper then return none
  return some ⟨labels, clock b labels, if winding%2 == 0 then 1 else -1, least edges,
    labels.any (· ≥ 10)⟩

def enumerate (b limit depth : Nat) : IO (Array Path) := do
  let mut paths := #[]
  for k in [1:depth+1] do
    let mut count := 0
    let mut signed : Int := 0
    for side in [false, true] do
      for idx in [:(b*b)^k] do
        let some p := decode b k idx side | continue
        count := count + 1
        signed := signed + p.sign
        if p.weight ≤ limit then paths := paths.push p
    check (count == (if b == 2 then 2*4^k else 9^k+1)) s!"count at length {k}"
    check (signed == (if b == 2 then 0 else 2)) s!"spin at length {k}"
  let num := paths.countP (·.primitive)
  IO.println s!"b={b}, N={limit}, depth={depth}, pointed={paths.size}, primitive={num}"
  if b == 2 then check (num == 2*1752) "binary necklace count"
  return paths

/-- Coefficient at u^j [n] has index j*(limit+1)+n. -/
abbrev Series := Array G

structure Box where
  limit : Nat
  depth : Nat

def Box.ix (box : Box) (j n : Nat) := j*(box.limit+1)+n
def Box.blank (box : Box) := Array.replicate (box.ix (box.depth+1) 0) zero
def Box.unit (box : Box) := box.blank.set! 1 one

/-- Multiply by 1−z u^j [n] in descending order. -/
def Box.factor (box : Box) (a : Series) (j n : Nat) (z : G) : Series := Id.run do
  let mut out := a
  for k in [j:box.depth+1] do
    let l := box.depth-k
    for m in [1:box.limit/n+1] do
      let c := out[box.ix l m]!
      if c != zero then
        out := out.modify (box.ix (l+j) (m*n)) (add (scale (-1) (mul z c)))
  return out

def Box.prod (box : Box) (a t : Series) : Series := Id.run do
  let mut out := box.blank
  for j in [:box.depth+1] do
    for n in [1:box.limit+1] do
      let z := a[box.ix j n]!
      if z == zero then continue
      for k in [:box.depth-j+1] do
        for m in [1:box.limit/n+1] do
          out := out.modify (box.ix (j+k) (n*m)) (add (mul z t[box.ix k m]!))
  return out

def Box.compare (box : Box) (tag : String) (a t : Series) : IO Unit := do
  for j in [:box.depth+1] do
    for n in [1:box.limit+1] do
      let x := a[box.ix j n]!
      let y := t[box.ix j n]!
      unless x == y do throw (IO.userError s!"{tag} at ({j},{n}): {x} != {y}")

/-- Markers read the *incoming* residue, even if the path begins in mid-block. -/
def transport (b : Nat) (s : Sector) (p : Path) (start : Nat) : Nat × G := Id.run do
  let mut r := start
  let mut v := if s.spin then scale p.sign one else one
  for d in p.labels do
    if d ≥ 10 then v := mul v (s.read r)
    r := move b s.values.size r d
  return (r, v)

/-- Product over primitive base cycles and their residue cycles. Independently
use *all* pointed walks, even powers, in the length derivative identity. -/
def direct (box : Box) (b : Nat) (paths : Array Path) (s : Sector) :
    IO (Series × Series) := do
  let mut unmarked := box.unit
  let mut marked := box.unit
  let mut trace := box.blank
  let q := s.values.size
  for p in paths do
    let j := p.labels.size
    for r in [:q] do
      let (r', z) := transport b s p r
      if r == r' then trace := trace.modify (box.ix j p.weight) (add z)
      if !p.primitive || r' < r || z == zero then continue
      let mut t := r'
      let mut w := z
      let mut n := p.weight
      for k in [1:q+1] do
        if t < r || n > box.limit || w == zero then break
        if t == r then
          if p.marked then marked := box.factor marked (j*k) n w
          else unmarked := box.factor unmarked (j*k) n w
          break
        let (next, weight) := transport b s p t
        t := next
        w := mul w weight
        n := n * p.weight
  let full := box.prod marked unmarked
  let deriv := full.mapIdx fun k z ↦ scale (-(k / (box.limit+1) : Nat) : Int) z
  box.compare (s.name ++ " pointed trace") deriv (box.prod trace full)
  return (unmarked, marked)

/-- Independent prediction from the number of fixed residues of pure powering.
Recover permutation cycles by subtracting the points of smaller exact periods.
The fixed point 0 accounts for division by 1−X. -/
def residueCycles (b q j : Nat) : Array Nat := Id.run do
  let mut counts := #[0]
  for k in [1:j+1] do
    let mut a := Nat.gcd (b^k-1) q
    for t in [1:k] do
      if k%t == 0 then a := a - t*counts[t]!
    counts := counts.push (a / k)
  return counts

/-- For unsigned ternary words the side flip contributes ±4 in the two
eigenspaces, added to the ordinary zero digit. -/
def predicted (box : Box) (b : Nat) (s : Sector) : Series × Series := Id.run do
  let mut unmarked := box.unit
  let mut marked := box.unit
  let counts := residueCycles b s.values.size box.depth
  for side in [(1 : Int), -1] do
    let extra := if b == 3 && !s.spin then 4 * side else 0
    unmarked := box.factor unmarked 1 b (scale (b + extra) one)
    for k in [1:box.depth+1] do
      for _ in [:(counts[k]! - (if k == 1 then 1 else 0))] do
        unmarked := box.factor unmarked k (b^k) one
    let mut a := box.unit
    for n in [2:box.limit+1] do
      let ds := block b n
      let coeff := (if s.spin then 1 else -1) * (1 + extra) ^ (ds.count 0)
      a := a.set! (box.ix ds.size n) (scale coeff (s.read n))
    marked := box.prod marked a
  return (unmarked, marked)

/-- Compare the logarithmic derivative at u=1 prime by prime. Formally
differentiate [n] by its p-adic valuation and compare with the predicted
prime-power series multiplied by the original determinant. -/
def checkDerivative (box : Box) (b : Nat) (s : Sector) (a : Series) : IO Unit := do
  let mut d := Array.replicate (box.limit + 1) zero
  for j in [:box.depth+1] do
    for n in [1:box.limit+1] do d := d.modify n (add a[box.ix j n]!)
  for p in [2:box.limit+1] do
    if (List.range (p-2)).any (fun i ↦ p % (i+2) == 0) then continue
    for n in [p:box.limit+1] do
      if n%p != 0 then continue
      let mut expected := zero
      let mut power := p
      let mut v := 0
      for _ in [:box.depth] do
        if n%power != 0 then break
        v := v+1
        let correction := if p == b then power - 1 + Nat.gcd (power-1) s.values.size else 0
        let c := add (s.read power) (scale (-(correction : Int)) one)
        expected := add expected (mul (scale 2 c) d[n/power]!)
        power := power*p
      check (scale v d[n]! == expected) s!"{s.name} derivative at p={p}, n={n}"

/-- At s=−d the (d+1)st forward difference vanishes. Evaluate the boundary
terms only. Return the negative quotient as a numerator and positive denominator.
Keep c_j scaled by Q^j to stay in the Gaussian integers. -/
def continued (b d : Nat) (s : Sector) : G × Nat := Id.run do
  let q := b*s.values.size
  let mut c := (Array.range q).map fun r ↦
    if r%b == 0 then add (s.read r) (scale (-(b : Int)) (s.read (r/b))) else s.read r
  let mut f := (Array.range (d+1)).map fun (n : Nat) ↦ ((n+1 : Int)^d)
  let mut out := zero
  for _ in [:d+1] do
    let mut sums := #[zero]
    for r in [1:q] do sums := sums.push (add sums.back! c[r]!)
    let center := sums.foldl add zero
    c := sums.map fun z ↦ add (scale q z) (scale (-1) center)
    out := add (scale q out) (scale (-f[0]!) c[0]!)
    f := (Array.range (f.size-1)).map fun r ↦ f[r]! - f[r+1]!
  return (out, q^(d+1) * (b^(d+1)-1))

def checkContinuation (s : Sector) : IO Unit := do
  for d in [:9] do
    let (x, u) := continued 2 d s
    let (y, v) := continued 3 d s
    check (scale v x == scale u y) s!"continuation {s.name} at -{d}"
    if s.values.size == 1 && d == 1 then check (scale 12 x == scale u one) "zeta(-1)"
    if !s.character then
      let (z, w) := continued 2 d { name := "trivial", values := #[one] }
      check (scale w x == scale (u * (1 - 2 * (3 : Int)^d)) z) s!"control at -{d}"

def run (b : Nat) (box : Box) : IO Unit := do
  for n in [2:box.limit+1] do checkLoop b n
  let paths ← enumerate b box.limit box.depth
  for s in sectors do
    check (s.spin || s.values.size == 1) "unsigned prediction requires q=1"
    if s.character then checkTorsion b s
    let (u, m) ← direct box b paths s
    let (v, t) := predicted box b s
    box.compare (s.name ++ " unmarked") u v
    box.compare (s.name ++ " marked") m t
    if s.spin && s.character then checkDerivative box b s (box.prod u m)
    IO.println s!"  {s.name} passed"

end OrbitDeterminants

def main : IO Unit := do
  OrbitDeterminants.run 2 ⟨256, 8⟩
  OrbitDeterminants.run 3 ⟨81, 6⟩
  for s in OrbitDeterminants.sectors do OrbitDeterminants.checkContinuation s
  IO.println "Continuation at 0, −1, …, −8 passed"
