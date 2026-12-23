/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.ApproximateOrbit
import TDCSG.Physics.ApproximateOrbitSigns
import Mathlib.Tactic

/-!
# Controls for approximate collective recovery

Run with `lake env lean scripts/physics/ApproximateOrbit.lean`.
-/

open TDCSG.Physics.ApproximateOrbit TDCSG.Physics.WeightedOrbit
open scoped ComplexConjugate

#print axioms testOverlap
#print axioms crossSlice
#print axioms crossOperator
#print axioms pairMoment
#print axioms signMoment
#print axioms complexSignMoment

-- Unequal amplitudes and a negative overlap attain the absolute bound.
example : ‖∑ _ : Unit, ∑ _ : Unit, ∑ _ : Fin 2, conj (1 / 2 : ℂ) * (-1 / 4 : ℂ)‖ *
    Real.sqrt 4 ≤ 1 / 2 := by
  apply crossSlice (fun _ : Unit ↦ 1) (fun _ : Unit ↦ 1)
    (fun _ _ (_ : Fin 2) ↦ 1 / 2) (fun _ _ _ ↦ -1 / 4)
  all_goals norm_num [weightedSq, Fin.sum_univ_two]

example : ‖∑ _ : Unit, ∑ _ : Unit, ∑ _ : Fin 2, conj (1 / 2 : ℂ) * (-1 / 4 : ℂ)‖ *
    Real.sqrt 4 = 1 / 2 := by
  norm_num [Fin.sum_univ_two, ← neg_div]

-- A vanishing decoder projection is allowed, even on a nonzero component.
example (x : ℂ) : ‖x‖ ^ 2 - ‖x‖ ^ 2 - 0 ≤ 2 * (inner ℂ (0 : ℂ) x).re := by
  simpa only [LinearMap.id_apply, sub_zero, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    using testOverlap (LinearMap.id : ℂ →ₗ[ℂ] ℂ) x 0 x (fun _ ↦ le_rfl)

-- Enumerate a quadratic form with diagonal, symmetric and skew terms.
private def coeff : Fin 3 → Fin 3 → ℤ := ![![9, 2, 1], ![2, 0, 3], ![-1, 1, -5]]

private def centeredValue (r : Fin 3 → Bool) : ℤ :=
  let ξ (i : Fin 3) : ℤ := if r i then 1 else -1
  ∑ i, ∑ j, (ξ i * ξ j - if i = j then 1 else 0) * coeff i j

-- Only the two symmetric sums of size four survive.
#eval (List.range 8).map fun n ↦ centeredValue (fun i ↦ n.testBit i.val)

example : ∑ r : Fin 3 → Bool, centeredValue r ^ 2 = 8 * (4 ^ 2 + 4 ^ 2) := by
  decide +kernel

-- The factor two is needed already for one unordered pair.
example : ∑ r : Fin 2 → Bool, centered (fun i j ↦ if i = j then 0 else 1) r ^ 2 =
    (Fintype.card (Fin 2 → Bool) : ℝ) * (2 * 2) := by
  have h (r : Fin 2 → Bool) :
      centered (fun i j ↦ if i = j then 0 else 1) r ^ 2 = 4 := by
    cases h₀ : r 0 <;> cases h₁ : r 1 <;>
      norm_num [centered, pair, sign, Fin.sum_univ_two, h₀, h₁]
  norm_num [h]

-- Six positions, two letters of one colour and one of a second.
-- Keep the common factor 1/2 outside the reduced matrix entries.
private abbrev Word := List Nat

private def swapLetters (w : Word) : Word :=
  w.map fun i ↦ if i = 2 then 2 else 1 - i

private def splitWord (cut : Nat) (w : Word) : Word × Word :=
  let part := w.zipIdx.partition fun p ↦ cut.testBit p.2
  (part.1.map Prod.fst, part.2.map Prod.fst)

private def reducePair (p q : List (Word × Word)) : List (Word × Word) :=
  (p.flatMap fun x ↦ q.filterMap fun y ↦
    if x.1 = y.1 then some (x.2, y.2) else none)

private def dotCounts (p q : List (Word × Word)) : Nat :=
  (p.map fun x ↦ q.count x).sum

private def checkUnit (p q : List (Word × Word)) : Bool :=
  let surv := reducePair p q
  let cross := reducePair (p.map Prod.swap) (q.map Prod.swap)
  let marg (r) := reducePair r r
  surv.all (fun (x, y) ↦
    [0, 1, 2].all (fun i ↦ x.count i == y.count i) &&
    surv.count (swapLetters x, swapLetters y) == surv.count (x, y)) &&
    dotCounts cross cross == dotCounts (marg p) (marg q)

-- The two possible permutations restrict to uniform injections on any
-- observed support. Test closure with multiplicities and the purity identity.
private def countChecks : Nat := Id.run do
  let words := ([0, 0, 1, 1, 2, 2] : Word).permutations.eraseDups
  let reps := words.filter fun w ↦ w < swapLetters w
  let mut count := 0
  for cut in [:64] do
    let columns := reps.map fun w ↦ [w, swapLetters w].map (splitWord cut)
    for p in columns do
      for q in columns do
        if checkUnit p q then count := count + 1
  return count

#eval show IO Unit from do
  let n := countChecks
  unless n = 64 * 45 ^ 2 do throw <| IO.userError s!"Only {n} matrix units passed"
  IO.println s!"{n} matrix units passed"
