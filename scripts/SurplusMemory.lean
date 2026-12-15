/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.SurplusMemory
import TDCSG.Supercritical.LargeOverlap
import Mathlib.Tactic

/-!
# Finite checks for nearly balanced flagged loss
-/

open TDCSG.Physics.SurplusMemory TDCSG.Physics.SpinMask TDCSG.Supercritical
open TDCSG.Walls.MixedSpelling

#print axioms infinite_sites
#print axioms joint_matching
#print axioms even_matching
#print axioms word_phase_of_dvd
#print axioms word_phase
#print axioms sector_phase
#print axioms TDCSG.Physics.SurplusMemory.spectrum
#print axioms uniform_tail
#print axioms two_cut
#print axioms cross_purity
#print axioms reference_mass
#print axioms phase_moment
#print axioms reference_moment
#print axioms sparse_purity
#print axioms completion_bound
#print axioms sector_moment

example (X Y : Fin 7 ↪ sites 8 8 (1 / 10) 0) :
    ∃ w : Word, ∀ i v, (eval 8 8 128 w).2 (frame (X i) v) = frame (Y i) v :=
  even_matching (admissible_of_seven_le (by decide) (by decide)) (by decide) (by decide)
    le_rfl X Y

example (w : Word) (z : ℂ) : ∃ p : ℂ, p ^ 16 = 1 ∧ ∀ v,
    (eval 8 8 128 w).2 (frame z v) = frame ((eval 8 8 128 w).1 z) (scale p v) :=
  word_phase_of_dvd (admissible_of_seven_le (by decide) (by decide)) (by norm_num)
    (by decide) (by decide) w z

example : (‖(1 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 - 1) * 7 ≤ 7 :=
  two_cut 1 1 1 (by simp) (by simp) (by simp) (by norm_num) (by norm_num) (by simp)

-- Different occupations on the same names acquire precisely the same phase.
example (p : Fin 3 → ℂ) (hp : ∀ a, p a ^ 2 = 1) :
    (∏ i : Fin 7, p (![0, 0, 0, 1, 2, 2, 2] i)) =
      ∏ i : Fin 7, p (![0, 1, 1, 1, 2, 2, 2] i) := by
  refine (sector_phase (![0, 0, 0, 1, 2, 2, 2] : Fin 7 → Fin 3) p hp ?_).trans
    (sector_phase (![0, 1, 1, 1, 2, 2, 2] : Fin 7 → Fin 3) p hp ?_).symm
  all_goals decide +kernel

example : completions 3 (![1, 1, 1] : Fin 3 → ZMod 2) = 6 := by
  decide +kernel

private abbrev String3 := List Nat

private def strings (n : Nat) : List String3 :=
  (List.range (3 ^ n)).filterMap fun x ↦
    let w := (List.range n).map fun i ↦ x / 3 ^ i % 3
    if [0, 1, 2].all (fun a ↦ w.count a % 2 == 1) then some w else none

private def splitAtCut (cut : Nat) (w : String3) : String3 × String3 :=
  let (x, y) := w.zipIdx.partition fun p ↦ cut.testBit p.2
  (x.map Prod.fst, y.map Prod.fst)

private def cuts (m e : Nat) : List Nat :=
  (List.range (2 ^ m)).filter fun x ↦ ((List.range m).filter x.testBit).length == e

private def full (w : String3) : Bool := w.eraseDups.length == 3

private def projected : Bool := Id.run do
  let ws := strings 9
  for cut in cuts 9 4 do
    let mut counts := Array.replicate 243 0
    for w in ws do
      let (x, y) := splitAtCut cut w
      if full x && full y then
        let i := y.foldl (fun acc a ↦ 3 * acc + a) 0
        counts := counts.modify i (· + 1)
    unless counts.sum == 1080 && (counts.map (· ^ 2)).sum == 12960 do return false
  return true

-- At seven positions the two strings can have unequal survivor counts
-- or unequal surviving sets, including in a single off-diagonal entry.
private def coherence : Nat × Nat × Nat × Nat := Id.run do
  let ws := strings 7
  let mut checked := 0
  let mut changed := 0
  let mut missing := 0
  let mut failed := 0
  for cut in cuts 7 3 do
    let pairs := ws.map (splitAtCut cut)
    for (x, y) in pairs do
      for (a, b) in pairs do
        if a == x then
          checked := checked + 1
          for i in [:3] do
            if y.count i % 2 != b.count i % 2 then failed := failed + 1
          if [0, 1, 2].any (fun i ↦ y.count i != b.count i) then changed := changed + 1
          if [0, 1, 2].any (fun i ↦ y.contains i != b.contains i) then missing := missing + 1
  return (checked, changed, missing, failed)

-- Enumerate all opposed marker placements directly and by block sizes.
private def markerChecks : Nat × Nat × Array Nat := Id.run do
  let sets := (List.range 4).map fun j ↦
    (List.range 4096).filter fun x ↦
      let is := (List.range 12).filter x.testBit
      is.length == j && (is.map (· / 3)).eraseDups.length == j
  let mut checked := 0
  let mut failed := 0
  let mut zero := Array.replicate 4 0
  for a in cuts 13 6 do
    for k in [:4] do
      let j := 3 - k
      let erased := sets[j]!.filter fun x ↦ x &&& a == x
      for y in sets[k]! do
        if y &&& a == 0 then
          let mut forbidden := 0
          let mut coeff := #[1, 0, 0, 0]
          for i in [:4] do
            let block := 7 <<< (3 * i)
            if y &&& block != 0 then
              forbidden := forbidden ||| block
            else
              let size := ((List.range 3).filter fun l ↦ a.testBit (3 * i + l)).length
              coeff := #[1, coeff[1]! + size, coeff[2]! + size * coeff[1]!,
                coeff[3]! + size * coeff[2]!]
          let count := (erased.filter fun x ↦ x &&& forbidden == 0).length
          if count == 0 then zero := zero.modify k (· + 1)
          if count != coeff[j]! then failed := failed + 1
          checked := checked + 1
  return (checked, failed, zero)

-- Three names, counts modulo L. The last coordinate follows from the length.
-- Return the maximum relative deviation in parts per million, rounded up.
private def deviation (L e : Nat) : Nat := Id.run do
  let mut a := (Array.replicate (L * L) 0).set! 0 1
  for _ in [:e] do
    a := Array.ofFn fun i : Fin (L * L) ↦
      let x := i.val / L
      let y := i.val % L
      a[i.val]! + a[((x + 1) % L) * L + y]! + a[x * L + (y + 1) % L]!
  let total := 3 ^ e
  let err := a.foldl (fun m n ↦ max m (L * L * n - total + (total - L * L * n))) 0
  return (1000000 * err + total - 1) / total

#eval show IO Unit from do
  let (n, diff, missing, failed) := coherence
  unless n > 0 && diff > 0 && missing > 0 && failed == 0 do
    throw <| IO.userError "survivor residue check"
  IO.println s!"{n} coherent pairs, {diff} with different counts, {missing} with different sets"
  unless projected do throw <| IO.userError "projected purity check"
  IO.println "All 126 cuts have projected mass 1080 and squared diagonal mass 12960"
  let (k, bad, zero) := markerChecks
  IO.println s!"{k} positional marker cases, {zero} zero, {bad} failures"
  unless k == 60432 && zero == #[42, 36, 0, 0] && bad == 0 do
    throw <| IO.userError "positional test"
  for e in [1, 33, 129, 513, 1025] do
    IO.println s!"L = 16, e = {e}, deviation ≤ {deviation 16 e} ppm"
