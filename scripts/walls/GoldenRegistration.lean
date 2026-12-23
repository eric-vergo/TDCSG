/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.GoldenRegistration

open TDCSG.Five TDCSG.Five.Label TDCSG.Five.GoldenRegistration

#print axioms TraceAt.unique
#print axioms progression
#print axioms label_trace
#print axioms reconstruction
#print axioms available_iff
#print axioms classification
#print axioms all_residues_needed
#print axioms boundary_test
#print axioms source_spectrum

example : Available {0, 1} (internal (basis 0)) :=
  (classification _ _).mpr (.inl ⟨basis 0, rfl, by simp⟩)

example : ¬Available {0, 2} (internal (basis 0)) := by
  intro h
  obtain ⟨r, hr, he⟩ := (available_iff _ _).mp h 0
  rw [he.unique (label_trace _ _), weight_basis] at hr
  exact (by decide : ¬((1 : ℤ) : ZMod 5) ∈ ({0, 2} : Set (ZMod 5))) hr

namespace RegistrationCheck

open Cyc

deriving instance Hashable for Cyc

def origin : Cyc := ⟨0, 0, 0, 0⟩

/-- Physical site x = Dq/T. Restrict target and overlay to q = -1 + 2y. -/
def classOne (q : Cyc) : Bool :=
  q.c0 % 2 == 1 && q.c1 % 2 == 0 && q.c2 % 2 == 0 && q.c3 % 2 == 0

/-- The desired bit at shift 1 and the marker in phase 1 or 3 registered at -1.
Both phases use the negative real tilt. -/
def bits (q : Cyc) : Bool × Bool × Bool := Id.run do
  if !classOne q then return (false, false, false)
  let s := ((q.c0 + q.c1 + q.c2 + q.c3 + 1) / 2) % 5
  let σ : Int := if s == 1 || s == 3 then 1 else -1
  let mut target := s != 0
  let mut mark := true
  -- Twice y-star + 2, in the basis of powers of ζ.
  let mut w : Cyc := ⟨q.c0 - q.c2 + 3, q.c3 - q.c2, q.c1 - q.c2, -q.c2⟩
  for j in [:5] do
    let a := 2 * w.c0 - w.c1
    let b := w.c1 - w.c2 - w.c3
    if !nonnegCheck (σ * a + if s == 2 || s == 3 then 2 else 0) (σ * b + 2) then
      target := false
    for e in [1, -1] do
      let A := -2 - e * a
      let B := 4 - e * b
      if !nonnegCheck A B || (A == 0 && B == 0 && ((j == 2 || j == 3) == (e > 0))) then
        mark := false
    w := w.mulZetaInv
  return (target, mark && (s == 4 || s == 0), mark && (s == 4 || s == 3))

/-- Best classification on the same crop, using all relative offsets within radius one.
Sort by absolute coefficients once. Translation preserves the lexicographic order. -/
def report (r n count : Nat) (xs : Array Cyc) : IO Unit := do
  let ys := (xs.qsort fun x y ↦
    compare [x.c0, x.c1, x.c2, x.c3] [y.c0, y.c1, y.c2, y.c3] == .lt).map fun x ↦ (x, bits x)
  let mut keys : Array (Std.HashMap (Array (Cyc × Bool)) (Nat × Nat)) := #[{}, {}, {}]
  let mut total := 0
  let mut centres := 0
  let mut yes := 0
  for (x, target, _, _) in ys do
    if !memCheckAt 64 0 origin x then continue
    total := total + 1
    if !classOne x then continue
    centres := centres + 1
    if target then yes := yes + 1
    let mut patch := #[]
    for (y, _, hit, miss) in ys do
      if memCheckAt 1 0 x y then patch := patch.push (y-x, hit, miss)
    for i in [:3] do
      let key := patch.map fun (v, h, m) ↦ (v, if i == 0 then false else if i == 1 then h else m)
      let (a, b) := keys[i]!.getD key (0, 0)
      let pair := if target then (a+1, b) else (a, b+1)
      keys := keys.set! i (keys[i]!.insert key pair)
  let errors := keys.map fun k ↦ k.fold (fun t _ p ↦ t + min p.1 p.2) 0
  IO.println s!"{r} {n} {count} {total} {centres} {yes} {errors}"

/-- Breadth-first search with closed disks and both directions, including paths outside
the crop. The integer r is the excess of the squared radius in hundredths. -/
def replay (r : Nat) : IO Unit := do
  let mut seen : Std.HashSet Cyc := {origin}
  let mut layer := #[origin]
  let mut crop := #[origin]
  for n in [1:135] do
    let mut next := #[]
    for q in layer do
      for c in [left, right] do
        if memCheckAt (300+r : Int) 100 origin ((10 : Int) • (q - q.mulZeta - c)) then
          for w in [q.mulZeta + c, (q-c).mulZetaInv] do
            if seen.contains w then continue
            seen := seen.insert w
            next := next.push w
            let x := linePt w 5 8
            if memCheckAt 81 0 origin x then crop := crop.push x
    layer := next
    if n == 67 || n == 134 then report r n seen.size crop

end RegistrationCheck

def main : IO Unit := do
  for r in [0, 1, 2] do RegistrationCheck.replay r
