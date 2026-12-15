/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.RouteSpectrum

open TDCSG.Physics TDCSG.Physics.SpinMask TDCSG.Physics.LiftSpan
open TDCSG.Physics.RouteSpectrum TDCSG.Physics.RouteSpectrum.Hinge

#print axioms cover_iff
#print axioms cover_all_iff
#print axioms accepts_iff
#print axioms covers_iff
#print axioms odd_girth_iff
#print axioms cycle_iff
#print axioms equality_price
#print axioms majority
#print axioms uniform_unique
#print axioms binomial_minimum
#print axioms majority_unbounded
#print axioms unmarked_action
#print axioms unmarked_slot
#print axioms card_arrivals
#print axioms three_per_swap
#print axioms switches_suffice
#print axioms eval_position
#print axioms eleven
#print axioms triple
#print axioms route_eq
#print axioms tied_of_shortest
#print axioms route_iff
#print axioms exclusive
#print axioms covers
#print axioms optimal
#print axioms ten
#print axioms twelve
#print axioms spelling_optimal

namespace TDCSG.Checks.RouteSpectrum

-- Omitting any one comparison breaks the pentagon. The hexagon fails even with all six.
theorem pentagon (A : Finset (ZMod 5)) :
    (∀ x : ZMod 5 → ZMod 2, ∃ j ∈ A, x j = x (j + 1)) ↔ A = Finset.univ := by
  rw [cycle_iff, and_iff_right (by decide)]
theorem hexagon : ¬ ∀ x : ZMod 6 → ZMod 2, ∃ j ∈ Finset.univ, x j = x (j + 1) := by
  rw [cycle_iff]
  decide

-- A nonzero affine offset can make two parallel tests sufficient.
theorem parallel_affine : ∀ x : ZMod 2, ∃ j ∈ (Finset.univ : Finset (ZMod 2)),
    (LinearMap.id : Module.Dual (ZMod 2) (ZMod 2)) x = j := by
  rw [cover_iff (fun _ : ZMod 2 ↦ LinearMap.id) (fun j ↦ j)]
  refine ⟨Finset.univ, Finset.Subset.refl _, ?_, by decide +kernel⟩
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  revert x
  decide +kernel

-- The three equalities from the two squares still have odd girth three on the even masks.
theorem square_girth : ∃ i, ∃ p : (graph ![2, 1, 1] ![3, 3, 2]
    (Finset.univ : Finset (Fin 3)) : SimpleGraph Square.Site).Walk i i,
    p.IsCycle ∧ Odd p.length ∧ p.length ≤ 3 := by
  rw [← equality_price Square.register (Square.route 0) Square.route _ _ _ (by decide)]
  · refine ⟨Finset.univ, Finset.Subset.refl _, by decide, ?_⟩
    intro S h
    exact (Square.cover_iff Finset.univ).mpr rfl S
      ((h.resolve_left (by decide)).resolve_left (by decide))
  · simp only [Square.route_iff, Nat.even_iff]
    decide +kernel

-- Run the common certificate on ten different sets of transported disk tests.
theorem active_certificates : ∀ c : ↥(Finset.univ : Finset (Fin 10)) → Site → ZMod 2,
    (∀ j : (Finset.univ : Finset (Fin 10)),
      Compatible (columns 4 6 (3 / 2) register.site (route j)) (c j)) →
    ∃ T : Finset ↥(Finset.univ : Finset (Fin 10)),
      ∑ j ∈ T, (reading (c j)).domRestrict (eligible 4 6 Site) = 0 ∧ Odd T.card := by
  have ht (j : Fin 10) : register.relativeSign (route j) (route 0) ∅ := by
    intro i v
    simp only [route_eq, Finset.notMem_empty, ite_false]
  intro c hc
  obtain ⟨T, he, hs⟩ := (covers_iff register ht Finset.univ).mp covers c hc
  refine ⟨T, he, ?_⟩
  simp only [reading_bits, Finset.sum_empty, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, hs]
  decide

-- The physical target has 256 lifts and two independent cost minima.
theorem cardinality : Nat.card (register.RegisteredLifts (Equiv.swap 0 1 * Equiv.swap 2 3)) = 256 := by
  rw [register.card_registeredLifts]
  · decide +kernel
  refine ⟨route 0, fun i ↦ ?_⟩
  change (eval 4 6 (3 / 2) _).1 (site i) = site _
  rw [eval_position, run_route]
  congr 1
  revert i
  decide +kernel

theorem physical_costs (w : Word) (hw : ∀ i, (eval 4 6 (3 / 2) w).1 (site i) = site (target i)) :
    11 ≤ w.length ∧ (Square.Letters w → 12 ≤ w.length) := by
  have hp : run w = target := funext fun i ↦
    site_injective ((eval_position _ _).symm.trans (hw i))
  exact ⟨eleven hp, fun h ↦ twelve h hp⟩

-- Every one of the ten displayed routes has an exclusive even mask.
theorem private_masks (i j : Fin 10) :
    (∃ u, Edited 4 6 u (route j) ∧ register.relativeSign u (route 0) (witness i)) ↔ i = j := by
  rw [route_iff, (exclusive i j).2, and_iff_right (exclusive i j).1]

#print axioms pentagon
#print axioms hexagon
#print axioms parallel_affine
#print axioms square_girth
#print axioms active_certificates
#print axioms cardinality
#print axioms physical_costs
#print axioms private_masks

/-- Choose a subset in increasing order. -/
private def choices : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _+1, [] => []
  | m+1, j :: t => (choices m t).map (j :: ·) ++ choices (m+1) t

/-- Consecutive pairs of swaps each use two temporary right inputs. -/
private def recipe (m : ℕ) (t : List ℕ) : Word := Id.run do
  let xs := (0 :: ((List.range' 2 (m - 2)).map (2 * ·)) ++ [2]).toArray
  let ys := t.toArray
  let mut w : Word := []
  let mut prev := (0 : ℤ)
  for j in [0:m/2] do
    let a : ℤ := (xs[2*j]! : ℕ)
    let b : ℤ := (xs[2*j+1]! : ℕ)
    let h : ℤ := (ys[2*j]! : ℕ)
    let k : ℤ := (ys[2*j+1]! : ℕ)
    for (x,r) in [(a,-h), (b,h-k), (3-a,k), (3-b,-h), (a,h-k), (b,k)] do
      if !w.isEmpty then w := (false, prev-x) :: w
      w := (true, r) :: w
      prev := x
  return w

/-- Track each input, its two signed turn totals and any joint visits between blocks. -/
private def trace (m : ℕ) (w : Word) (i : ℕ) : ℕ × ℤ × ℤ × Bool := Id.run do
  let mut p := i
  let mut a := 0
  let mut b := 0
  let mut used := false
  let n := 2 * m
  for ((right, k), j) in w.reverse.zipIdx do
    if right then
      if p == 0 || n ≤ p then
        b := b + k
        let x := if p == 0 then 0 else p + 1 - n
        let y := (((x : ℤ) + k) % (n + 2 : ℕ)).toNat
        p := if y == 0 then 0 else y + n - 1
    else if p < n then
      a := a + k
      p := (((p : ℤ) + k) % (n : ℤ)).toNat
    if j + 1 < w.length && p == 0 then used := true
  return (p, a, b, used)

private def check (m : ℕ) : IO Unit := do
  let n := 2 * m
  let sets := choices m (List.range' 1 (2*m+1))
  let ref := recipe m (List.range' 1 m)
  unless sets.length == (2*m+1).choose m do throw (IO.userError "Subset count")
  for t in sets do
    let w := recipe m t
    unless w.length == 6*m-1 do throw (IO.userError "Block count")
    for i in [0:4*m+1] do
      let (p,a,b,u) := trace m w i
      let dest := if i < n then (n + 1 - i) % n else i
      let exp := if i < n then (trace m ref i).2.1 else 0
      unless p == dest && a == exp && b == 0 && u == (i < n || t.contains (i+1-n)) do
        throw (IO.userError s!"Failed m={m} pair set {t} on input {i} with {p}, {a}, {b}, {u}")
  IO.println s!"m={m}, {4*m+1} sites, {6*m-1} blocks, {sets.length} choices verified"

-- Executable checks of the written construction, independent of the kernel theorems above.
#eval check 2
#eval check 4
#eval check 6

end TDCSG.Checks.RouteSpectrum
