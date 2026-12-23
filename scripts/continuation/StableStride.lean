/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.StableStride

open TDCSG.Continuation.StableStride TDCSG.Physics.Pulse

example : (∃ u : (ZMod 4)ˣ, ↑u * (2 : ZMod 4) ^ 2 = 2 ^ (2 + 1)) ∧
    ¬∃ u : (ZMod 4)ˣ, ↑u * (2 : ZMod 4) ^ 1 = 2 ^ (1 + 1) := by
  constructor
  · exact ⟨1, by decide⟩
  · rintro ⟨u, hu⟩
    have hz : (u : ZMod 4) * 2 = 0 := by
      simpa only [pow_one, show (2 : ZMod 4) ^ (1 + 1) = 0 by decide] using hu
    exact (by decide : (2 : ZMod 4) ≠ 0) (u.isUnit.mul_left_cancel (hz.trans (mul_zero _).symm))

example (s : ZMod 12 → Prop) (h : Single s) :
    ∃ u : (ZMod 12)ˣ, table s u * table s 2 ^ 2 = table s 2 ^ (2 + 1) := by
  rw [table_feasible h, ← endpoint_exists_iff]
  exact ⟨⟨5, 5, by decide, by decide⟩, by decide⟩

example : spectrum ℂ (weighted (action (ZMod 10)) (1 / 2)) =
    spectrum ℂ (weighted (action (ZMod 5)) (1 / 2)) :=
  (maximal_spectrum_iff (by norm_num) (by norm_num) (by decide)).mpr ⟨rfl, by decide⟩

example : spectrum ℂ (weighted (action (ZMod 12)) (2 / 3)) ≠
    spectrum ℂ (weighted (action (ZMod 6)) (2 / 3)) := by
  rw [Ne, maximal_spectrum_iff (by norm_num) (by norm_num) (by decide)]
  decide

#print axioms unique_maximal
#print axioms Extends.rank_eq_iff
#print axioms Selection.unique
#print axioms cycle_rank
#print axioms table_feasible
#print axioms table_maximal
#print axioms primitive_wave
#print axioms Extends.dirichlet
#print axioms Extends.reading_injective
#print axioms spectrum_recovery
#print axioms level_constraint
#print axioms maximal_spectrum_iff

-- Iterate observed multiplication until two successive images coincide.
private def powers (N n : ℕ) : List (List ℕ) :=
  (List.range (N + 2)).map fun k ↦
    ((List.range N).map fun x ↦ (n ^ k * x) % N).eraseDups.mergeSort

private def sample (N n : ℕ) : ℕ × ℕ × List ℕ := Id.run do
  let p := (powers N n).toArray
  let k := ((List.range (N + 1)).find? fun i ↦ p[i]! == p[i+1]!).get!
  let row := (List.range N).filter fun u ↦
    u.gcd N == 1 && p[k]!.all (fun x ↦ u * x % N == n * x % N)
  return (k, p[k]!.length, row)

#guard sample 4 2 == (2, 1, [1, 3])
#guard sample 12 2 == (2, 3, [5, 11])
#guard sample 12 3 == (1, 4, [7, 11])
#guard sample 12 0 == (1, 1, [1, 5, 7, 11])

-- Test exact convolution with integer counts, including the zero stride.
private def checkRows (N : ℕ) : Bool := Id.run do
  let all := List.range N
  let rows := (all.map (sample N)).toArray
  let units := all.filter fun a ↦ a.gcd N == 1
  for n in all do
    let (k, d, s) := rows[n]!
    if s.isEmpty || units.length != s.length * (List.range d).countP (fun a ↦ a.gcd d == 1) then
      return false
    if (List.range k).any (fun j ↦ units.any fun a ↦ a * n ^ j % N == n ^ (j + 1) % N) then
      return false
    for m in all do
      let t := rows[m]!.2.2
      let target := rows[n*m%N]!.2.2
      let products := s.flatMap fun a ↦ t.map fun b ↦ a * b % N
      if target.any (fun c ↦ products.count c * target.length != products.length) then
        return false
  return true

#guard ([1,2,3,4,5,6,7,8,9,10,12,15,16,18,20,24,27,30,36,45,60] : List ℕ).all checkRows

-- Compare the full normalized composition table with the opposite-tick test.
private def affineAudit (N : ℕ) : ℕ × ℕ × ℕ := Id.run do
  let all := List.range N
  let units := all.filter fun a ↦ a.gcd N == 1
  let rows := (all.map fun a ↦ (sample N a).2.2).toArray
  let mut accepted := 0
  let mut oppositeErrors := 0
  let mut zeroErrors := 0
  for a in units do
    for b in all do
      let c := (a + b) % N
      let u := (units.find? fun t ↦ rows[c * t % N]! == rows[1]!).getD 0
      let f (n : ℕ) := u * (a * n + b) % N
      let pass := u != 0 && all.all fun x ↦ all.all fun y ↦
        rows[f (x * y)]! == rows[f x * f y % N]!
      let opposite := u != 0 && rows[f (N-1) ^ 2 % N]! == rows[1]!
      accepted := accepted + pass.toNat
      oppositeErrors := oppositeErrors + (pass != opposite).toNat
      zeroErrors := zeroErrors + (pass != (rows[b]! == units)).toNat
  return (accepted, oppositeErrors, zeroErrors)

#eval ([3,4,5,6,8,9,12,15,16,18,24] : List ℕ).map fun n ↦ (n, affineAudit n)

#guard affineAudit 6 == (4, 0, 0)
#guard affineAudit 9 == (6, 0, 12)
#guard affineAudit 16 == (32, 0, 32)
#guard affineAudit 18 == (12, 0, 24)

-- A valid relabeling may only be recognized up to invisible fibres.
private def scrambled (N : ℕ) : ℕ × ℕ := Id.run do
  let all := List.range N
  let rows := (all.map fun a ↦ (sample N a).2.2).toArray
  let mut passed := 0
  let mut falseOpposite := 0
  for p in all.permutations do
    let a := p.toArray
    let c := a[1]!
    let r := (all.find? fun t ↦ rows[c * t % N]! == rows[1]!).getD 0
    if r == 0 then continue
    let f (n : ℕ) := r * a[n%N]! % N
    if rows[f (N-1) ^ 2 % N]! != rows[1]! then continue
    let pass := all.all fun x ↦ all.all fun y ↦ rows[f (x*y)]! == rows[f x * f y % N]!
    passed := passed + pass.toNat
    falseOpposite := falseOpposite + (!pass).toNat
  return (passed, falseOpposite)

#eval ([3,4,5,6,7,8] : List ℕ).map fun n ↦ (n, scrambled n)

#guard scrambled 5 == (8, 16)
#guard scrambled 6 == (16, 272)
