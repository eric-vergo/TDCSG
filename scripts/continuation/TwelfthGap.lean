/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/

import TDCSG.Continuation.Twelfth

/-!
# Exact gap experiment for twelfth-root characters

Use a chain of subgroups of the units at each level. At a new generator,
try all twelve images consistent with the first power in the old subgroup.
Order the resulting readings by the exact sign in ℚ(√3). The experiment
does not provide a kernel proof of enumeration or minimality.
-/

open TDCSG.Continuation.RealThermal.Half

namespace TwelfthGap

abbrev Table := Array ℕ

/-- The coset representatives preceding the first return and the relation. -/
def powers (n g : ℕ) (t : Table) : List ℕ × ℕ := Id.run do
  let mut a := 1 % n
  let mut reps := []
  for _ in [:n] do
    reps := a :: reps
    a := a * g % n
    if t[a]! != 12 then return (reps.reverse, t[a]!)
  panic! "unit did not return"

def extend (n g : ℕ) (t : Table) : List Table := Id.run do
  if t[g]! != 12 then return [t]
  let (reps, r) := powers n g t
  let mut out := []
  for x in [:12] do
    if reps.length * x % 12 == r then
      let mut u := t
      for a in reps, j in [:reps.length] do
        for i in [:n] do
          if t[i]! != 12 then u := u.set! (a * i % n) ((t[i]! + j * x) % 12)
      out := u :: out
  return out

def rows (n : ℕ) : List Table := Id.run do
  let mut ts := [(Array.replicate n 12).set! (1 % n) 0]
  for g in [:n] do
    if n.gcd g == 1 then ts := ts.flatMap (extend n g)
  return ts

/-- The real reading is (a + b√3)/d with d positive. -/
structure Value where
  a : ℤ
  b : ℤ
  d : ℤ
  deriving Repr, Inhabited

def reading (t : Table) : Value := Id.run do
  let mut a : ℤ := 0
  let mut b : ℤ := 0
  for i in [1:t.size + 1] do
    let x := t[i % t.size]!
    a := 2 * a + digit x - 2
    b := 2 * b + radical x - 2
  return ⟨a, b, 2 * (2 ^ t.size - 1)⟩

def sub (x y : Value) : Value :=
  ⟨x.a * y.d - x.d * y.a, x.b * y.d - x.d * y.b, x.d * y.d⟩

def pos (x : Value) : Bool :=
  if x.b ≥ 0 then x.a > 0 || 3 * x.b ^ 2 > x.a ^ 2
  else x.a > 0 && x.a ^ 2 > 3 * x.b ^ 2

def sample (limit : ℕ) : ℕ × ℕ × ℕ × ℕ × Value := Id.run do
  let all := (List.range limit).flatMap fun i ↦
    (rows (i + 1)).map fun t ↦ (i + 1, reading t)
  let sorted := all.mergeSort fun x y ↦ !(pos (sub x.2 y.2))
  let mut best : Value := ⟨3, 0, 1⟩
  let mut levels := (0, 0)
  let mut distinct := 1
  for x in sorted, y in sorted.tail do
    let gap := sub y.2 x.2
    if pos gap then
      distinct := distinct + 1
      if pos (sub best gap) then
        best := gap
        levels := (x.1, y.1)
  return (all.length, distinct, levels.1, levels.2, best)

#eval [8, 16, 32, 64, 128, 256].map sample

end TwelfthGap
