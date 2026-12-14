/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SevenFrontierCheck
public meta import TDCSG.CriticalRadius.SevenFrontierArithmetic
public meta import Lean.Elab.Term
meta import Std.Data.HashMap.Basic

/-!
# Proposing order-seven frontier certificates

An integer breadth-first search proposes the rows for an arc. The elaborator
passes only the resulting numbers to the proved checker. Kernel reduction
checks the box bounds, chosen row and every block of successor rows.
-/

public meta section

open Lean Elab

namespace TDCSG.Seven.Frontier

/-- Encode the initial state, with seven digits equal to 32 and positive sign. -/
private def initial : ℕ := ((1 <<< 42) - 1) / 63 * 32

/-- Search with the outward radius used by the checker. The low 43 bits identify
the state. The remaining fields carry destinations numbered from one. -/
private def rows (x y radius : ℕ) : Except String (Array ℕ) := do
  let mut queue := #[initial]
  let mut seen : Std.HashMap ℕ ℕ := ({} : Std.HashMap ℕ ℕ).insert initial 1
  let mut result := #[]
  for i in [:16383] do
    if i ≥ queue.size then break
    let id := queue[i]!
    let v := decode id
    let a := v.X x
    let b := v.Y y
    let mut row := id
    for k in [:7] do
      let (u, w) := dir k
      if (a - u) ^ 2 + (b - w) ^ 2 ≤ (radius : ℤ) ^ 2 then
        let next := 2 * initial + (1 <<< 42) + (1 <<< (6 * k)) - id
        let target ← match seen[next]? with
          | some j => pure j
          | none => do
            if queue.size ≥ 16383 then throw "frontier table exhausted its 14-bit destinations"
            queue := queue.push next
            seen := seen.insert next queue.size
            pure queue.size
        row := row + (target <<< (44 + 14 * k))
    result := result.push row
  return result

/-- Construct a certificate with independent kernel decisions for small blocks. -/
elab "frontierTable " r:num x:num y:num δ:num : term => do
  let .ok table := rows x.getNat y.getNat (r.getNat + δ.getNat + 1000)
    | throwError "no finite trap within the row limit"
  let t := table.foldr (fun row rest ↦ row + (rest <<< 144)) 0
  let mut proof ← `(Verified.of_check (by decide +kernel))
  for mid in [128:table.size:128] do
    proof ← `(Verified.join (mid := $(quote mid)) $proof (Verified.of_check (by decide +kernel)))
  let term ← `(Table.mk (r := $r) $x $y $δ $(quote table.size) $(quote t) $proof)
  Term.elabTerm term none

/-- Check that a row of an existing table covers an arc, or generate a fresh table. -/
syntax "frontierArc " num num num (" via " ident num)? : term

elab_rules : term
  | `(frontierArc $r:num $lo:num $hi:num $[via $common:ident $i:num]?) => do
      let xmin := Nat.sqrt (r.getNat ^ 2 - hi.getNat ^ 2)
      let xmax := Nat.sqrt (r.getNat ^ 2 - lo.getNat ^ 2) + 1
      let x := (xmin + xmax) / 2
      let y := (lo.getNat + hi.getNat) / 2
      let dx := xmax - x
      let dy := hi.getNat - y
      let δ := Nat.sqrt (dx ^ 2 + dy ^ 2) + 1
      let table ← match common with
        | some T => `($T)
        | none => `(frontierTable $r $(quote x) $(quote y) $(quote (δ + 896)))
      let term ← `(Table.cover $table $lo $hi $(quote x) $(quote y) $(quote dx) $(quote dy)
        $(quote δ) $(quote (i.map TSyntax.getNat |>.getD 0))
        (by decide +kernel) (by decide +kernel))
      Term.elabTerm term none

end TDCSG.Seven.Frontier
