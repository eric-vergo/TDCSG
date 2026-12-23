/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.MatchingCode
import Std.Data.HashMap

/-!
# Exact checks on the five- and six-slot tests

Build TDCSG.Walls.MatchingCode and run `lake env lean scripts/walls/MatchingCode.lean`.
Gram entries are scaled by 18 and stored as pairs of integers for 1 and ω.
All nullities use rational elimination.
-/

open TDCSG.MatchingCode

example : Five.Rich (fun (_ : Equiv.Perm (Fin 6)) (φ : Fin 6 → ℂ) ↦ ∀ a, ‖φ a‖ = 1) :=
  Five.rich_monomial (by simp)

example (i j : Color) :
    outlier (0 : Fin 6) 1 i = outlier 0 1 j ↔ i = j := by
  simp [outlier_eq_iff (by decide : (0 : Fin 6) ≠ 1) (by decide : (0 : Fin 6) ≠ 1)]

example (g h : Motion (Fin 6)) :
    Scalar (flagged (false, 0) (true, 1) g h (0, 0) (2, 1)) :=
  flagged_kl _ _ (by decide) _ _ _ _

example (g h : Fault (Fin 6)) : Scalar (rogue g h) := rogueKL _ g h

example {G : Five.Action (Fin 6)} (h : Five.Rich G) {V : Five.Code (Fin 6)}
    (hv : Five.CollectiveKL G V) : V ![1, 2, 1, 2, 4] = 0 :=
  h.zero hv _

namespace MatchingChecks

private abbrev Letters := Array Nat
private abbrev MatrixQ := Array (Array ℚ)

private def rank (a : MatrixQ) : Nat := Id.run do
  let mut m := a
  let mut r := 0
  for j in [:m[0]!.size] do
    for i in [r:m.size] do
      if (m[i]!)[j]! == 0 then continue
      m := m.swapIfInBounds r i
      let p := m[r]!
      for k in [r+1:m.size] do
        if (m[k]!)[j]! == 0 then continue
        let q := (m[k]!)[j]! / p[j]!
        m := m.modify k (fun row ↦ Array.zipWith (fun x y ↦ x - q * y) row p)
      r := r + 1
      break
  return r

private def cycleNullity (base : List Nat) : Nat := Id.run do
  let words := (base.permutations.eraseDups.map List.toArray).toArray
  let mut rows := #[]
  for x in words do
    for i in [:5] do
      for j in [i+1:5] do
        for k in [j+1:5] do
          if x[i]! == x[j]! || x[i]! == x[k]! || x[j]! == x[k]! then continue
          let y := (x.swapIfInBounds i j).swapIfInBounds j k
          let z := (y.swapIfInBounds i j).swapIfInBounds j k
          if x[i]! < y[i]! && x[i]! < z[i]! then
            rows := rows.push (words.map fun u ↦ if u == x || u == y || u == z then 1 else 0)
  return words.size - rank rows

/-- info: [5, 0, 0] -/
#guard_msgs in
#eval [[0,0,1,1,2], [0,0,1,2,3], [0,1,2,3,4]].map cycleNullity

private structure Term where
  w : Letters
  bit : Nat
  power : Nat
  deriving Inhabited

private def rows : List Row := [false, true].flatMap fun d ↦ (List.finRange 3).map (d, ·)

private def samples : Array Term :=
  (rows.flatMap fun r ↦ rows.map fun s ↦
    let x := (r, s)
    ⟨(rows.map fun p ↦ (word x p).val).toArray, (odd x).toNat,
      if odd x then (index x).val else 0⟩).toArray

private abbrev Gram := Array (Int × Int)

private def zero : Gram := Array.replicate 4 (0, 0)

private def add (m : Gram) (a b : Term) (extra : Nat := 0) : Gram :=
  m.modify (2 * a.bit + b.bit) fun (x, y) ↦
    match (extra + b.power + 3 - a.power) % 3 with
    | 0 => (x + 1, y)
    | 1 => (x, y + 1)
    | _ => (x - 1, y - 1)

private def scalar (m : Gram) : Bool :=
  m[0]! == m[3]! && m[1]! == (0, 0) && m[2]! == (0, 0)

private def pairTests : Nat := Id.run do
  let mut n := 0
  for p in [:6] do
    for q in [p+1:6] do
      for π in [0, 1, 2].permutations.map List.toArray do
        let mut tests := Array.replicate 81 zero
        for a in samples do
          for b in samples do
            if (List.range 6).all (fun r ↦ r == p || r == q || a.w[r]! == π[b.w[r]!]!) then
              let k := 27 * a.w[p]! + 9 * a.w[q]! + 3 * b.w[p]! + b.w[q]!
              tests := tests.modify k (fun m ↦ add m a b)
        n := n + (tests.filter scalar).size
  return n

/-- info: 7290 -/
#guard_msgs in
#eval pairTests

private def fourier : Gram := Id.run do
  let mut m := zero
  for a in samples do
    for b in samples do
      m := add m a b (Array.zipWith (· * ·) a.w b.w).toList.sum
  return m

-- The denominator is 18 · 27.
/-- info: #[(-162, 0), (0, 0), (0, 0), (0, 0)] -/
#guard_msgs in
#eval fourier

private abbrev Branch := Array Term

private def blocks : Std.HashMap Letters (Array Branch) := Id.run do
  let mut acc : Std.HashMap Letters (Array Branch) := {}
  for i in [:6] do
    for j in [i+1:6] do
      for k in [j+1:6] do
        let names := #[i, j, k]
        for p in [:6] do
          for a in [:3] do
            for b in [:6] do
              let terms := (samples.filter (fun x ↦ x.w[p]! == a)).map fun x ↦
                { x with w := (x.w.map (names[·]!)).set! p b }
              let key := terms[0]!.w.qsort (· < ·)
              acc := acc.insert key ((acc.getD key #[]).push terms)
  return acc

private def inner (u v : Branch) : Gram := Id.run do
  let mut g := zero
  for x in u do
    for y in v do
      if x.w == y.w then g := add g x y
  return g

private def multiplicity (m : MatrixQ) (t : ℚ) : Nat :=
  m.size - rank (m.mapIdx fun i row ↦ row.modify i (· - t))

private def spectrum : Option (Nat × Nat × Nat × Nat × Nat) := Id.run do
  let mut n := 0
  let mut a := 0
  let mut b := 0
  let mut c := 0
  let mut dim := 0
  for (_, block) in blocks.toList do
    let mut m : MatrixQ := #[]
    for u in block do
      let mut row := #[]
      for v in block do
        let g := inner u v
        if !scalar g || g[0]!.2 != 0 then return none
        row := row.push (g[0]!.1 : ℚ)
      m := m.push row
    n := n + block.size
    dim := dim + rank m
    match block.size with
    | 18 =>
      if multiplicity m 36 != 1 || multiplicity m 9 != 8 then return none
      a := a + 1
    | 6 =>
      if multiplicity m 6 != 6 then return none
      b := b + 1
    | 12 =>
      if multiplicity m 12 != 2 || multiplicity m 6 != 8 then return none
      c := c + 1
    | _ => return none
  return some (n, a, b, c, dim)

/-- info: some (2160, 20, 120, 90, 1800) -/
#guard_msgs in
#eval spectrum

end MatchingChecks

#print axioms isometry
#print axioms flagged_kl
#print axioms rogueKL
#print axioms Five.obstruction
#print axioms Five.Rich.zero
#print axioms Five.exists_separating_pair
#print axioms Five.rich_monomial
#print axioms outlier_eq_iff
