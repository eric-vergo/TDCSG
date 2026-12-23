/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.ReducedPair
import TDCSG.CriticalRadius.ReducedPairTriples

/-!
# Replaying the bridge and checking the pair and triple tests

Run `lake env lean --run scripts/critical-radius/ReducedPair.lean` in the project root.
-/

open TDCSG TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.CriticalRadius.ReducedPair Complex Metric Set

namespace ReducedPairChecks

example {M : Set Triple} (h : Registered 5 10 M) : ¬ Fits M 1 := by
  have had : Admissible 5 10 := by unfold Admissible; decide
  exact fun hs ↦ (one_lt_firstRadius had).not_ge (h.first_le had hs)

example (S : Bool → Set Triple) (hc : IsCompact (S true)) (ht : Registered 5 10 (S true))
    (hs : Fits (S true) (firstRadius 5 10)) (h : Discounts (cyclotomicField 10) S) :
    IsAlgebraic ℚ (firstRadius 5 10) := by
  have had : Admissible 5 10 := by unfold Admissible; decide
  have he : Discounts (cyclotomicField (Nat.lcm 5 10)) S := h
  have hx := he.first_sq_mem had hc ht hs
  apply (isAlgebraic_algebraMap_iff (R := ℚ) Complex.ofReal_injective).mp
  exact IsAlgebraic.of_pow (n := 2) (by decide) (isAlgebraic_of_mem_cyclotomicField hx)

-- A two-successor discounted equation on a singleton.
example (K : IntermediateField ℚ ℂ) (x : Triple) (hx : ∀ j, x j ∈ K) :
    Discounts K (fun _ : Unit ↦ {x}) := by
  intro _ y hy
  have he : y = x := hy.1
  subst y
  refine ⟨2, fun _ ↦ (), (1 / 2 : ℝ) • x, fun _ ↦ 1 / 4, fun _ ↦ x,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    simp only [Pi.smul_apply, real_smul, ofReal_div, ofReal_one, ofReal_ofNat]
    exact K.mul_mem (K.div_mem K.one_mem (natCast_mem _ 2)) (hx j)
  · intro _
    exact ⟨by push_cast; exact K.div_mem K.one_mem (natCast_mem _ 4), by norm_num, rfl⟩
  · norm_num [Fin.sum_univ_two]
  · rw [Fin.sum_univ_two]
    module
  · rintro _ z (rfl : z = x)
    simp

#guard turn 5 true false == [5]
#guard turn 5 false false == []
#guard encode (· < ·) [1, 2, 3, 2] == [(1, 2, true), (2, 3, false)]

#print axioms both_arcs
#print axioms Arc.splice
#print axioms encode_flatMap
#print axioms no_additive_lengths
#print axioms dist_child
#print axioms sources_subsingleton
#print axioms Discounts.mem
#print axioms Registered.first_le
#print axioms Registered.extreme
#print axioms Discounts.first_sq_mem

private def unpack (s : String) : Array ℕ := Id.run do
  let mut out := #[]
  for part in (s.splitOn ".block ").drop 1 do
    let len := ((part.splitOn " ")[0]!).toNat!
    let limbs := (((part.splitOn "(pack [")[1]!).splitOn "]")[0]!
    let mut code := 0
    for limb in (limbs.splitOn ",").reverse do
      let v := (limb.trimAscii.toString.toList.drop 2).foldl
        (fun a c ↦ a * 16 + c.toNat - (if c.isDigit then 48 else 87)) 0
      code := (code <<< 256) + v
    for j in [:len] do
      out := out.push ((code >>> (3 * j)) % 8)
  return out

-- Use a radix larger than twice the lap length to separate signed coefficient rows.
private def simpleLap (w : Array ℕ) : Bool := Id.run do
  let units := (List.range 7).toArray.map fun i ↦ (2 : ℤ) ^ (22 * i)
  let mut seen : Std.HashSet ℤ := ∅
  let mut x : ℤ := 0
  for j in [:7] do
    for i in [:w.size] do
      if seen.contains x then return false
      seen := seen.insert x
      let u := units[(w[i]! + 2 * j) % 7]!
      x := if i % 2 == 0 then x + u else x - u
  return x == 0

private def interior (s : Array ℕ) (short : Bool) : ℕ := Id.run do
  let mut prev := true
  let mut total := 0
  for i in [1:s.size] do
    let a := s[i-1]!
    let b := s[i]!
    let j := 3 * (b + 7 - a) % 7
    let dir := if short then decide (j ≤ 3) else decide (a < b)
    let count := if short then min j (7-j) else 3 * (max a b - min a b)
    total := total + count * 117942 - 1
    if i > 1 && dir != prev then total := total + 1
    prev := dir
  return total

/-- Verify lap closure, the initial repeated mark and both rectangular obstructions. -/
def replay : IO Unit := do
  let data ← IO.FS.readFile "TDCSG/CriticalRadius/SevenClosePair.lean"
  let parts := data.splitOn "private noncomputable opaque "
  let w := unpack parts[1]!
  let v := unpack parts[2]!
  let h := (w ++ v.reverse).map fun i ↦ (i + 1) % 7
  unless w.size == 58470 && v.size == 59472 && (w ++ v).all (· < 7) &&
      h.extract 0 12 == #[1, 2, 3, 2, 1, 0, 6, 5, 4, 3, 1, 0] &&
      h[12]! == 6 && h.extract (h.size - 3) h.size == #[0, 1, 2] do
    throw <| IO.userError "bridge"
  for i in [1:h.size] do
    if h[i-1]! == h[i]! then throw <| IO.userError "backtrack"
  for (p, s) in [(#[80, 57, 0, 2], #[1, 2, 1]), (#[24, 40, 362, 0], #[5, 4, 3, 2])] do
    let words := p.map fun i ↦ h.extract i (i + s.size)
    unless words[0]! == s do throw <| IO.userError "start"
    let expected := if s.size == 3 then #[#[1,2,1], #[3,2,3], #[1,2,3], #[3,2,1]]
      else #[#[5,4,3,2], #[1,2,3,4], #[5,4,3,4], #[1,2,3,2]]
    unless words == expected do throw <| IO.userError "rectangle"
    let a := words.map (interior · false)
    unless a == words.map (interior · true) && a[0]! + a[1]! != a[2]! + a[3]! do
      throw <| IO.userError "length obstruction"
    IO.println s!"At {p}, both routes have interior lengths {a}"
  unless simpleLap h && !(simpleLap (h.set! 0 2)) do throw <| IO.userError "lap"
  IO.println s!"Simple signed lap of {7 * h.size} switches"

end ReducedPairChecks

def main : IO Unit := ReducedPairChecks.replay
