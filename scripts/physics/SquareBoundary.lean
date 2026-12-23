/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.SquareBoundary

/-!
# Signed square capacity, radial obstruction and inverse dimensions

Run with `lake env lean scripts/physics/SquareBoundary.lean`. The last block is an independent
finite experiment for the other erased subgroups.
-/

open TDCSG.Physics.ActionReadout.Square
open Census.Boundary Filter Topology

#print axioms isGreatest_capacity
#print axioms Census.Boundary.fourier
#print axioms inside_normalized
#print axioms support_attained
#print axioms expansion
#print axioms original
#print axioms analytic_off
#print axioms residue
#print axioms radial_limit
#print axioms mode_ne
#print axioms natural_boundary
#print axioms natural_boundary_subtracted
#print axioms Dirichlet.uniform
#print axioms Dirichlet.hasSum
#print axioms Dirichlet.meromorphic
#print axioms Dirichlet.pole_iff
#print axioms Dirichlet.analytic_off
#print axioms Dirichlet.residue
#print axioms Dirichlet.natural_line

example : capacity projective 9 = 52 :=
  (isGreatest_capacity projective 9).unique projective_nine

example (k : ℕ) :
    ∃ c : ℕ, IsGreatest {m | Achievable projective k m} c ∧
      |(c : ℝ) - 6 ^ k / 61440 - rho ^ k * signal k / 30720| ≤ 2 * (4 : ℝ) ^ k :=
  ⟨_, isGreatest_capacity projective k, expansion k⟩

example (z : ℂ) (h : ‖z‖ = 1 / Real.sqrt 20) (F : ℂ → ℂ) (hm : MeromorphicAt F z) :
    ¬ F =ᶠ[𝓝[{u | rho * ‖u‖ < 1}] z] chart := by
  apply natural_boundary _ hm
  rw [h]
  exact mul_div_cancel₀ _ rho_pos.ne'

example (s : ℂ) (hs : 0 < s.re) :
    HasSum (fun k : ℕ ↦ (capacity projective (k + 9) : ℂ) ^ (-s))
      (Dirichlet.continuation s) :=
  Dirichlet.hasSum hs

example (s : ℂ) (hs : s.re = Real.log (Real.sqrt 20 / 6) / Real.log 6)
    (F : ℂ → ℂ) (hf : MeromorphicAt F s) :
    ¬ F =ᶠ[𝓝[{z | Dirichlet.line < z.re}] s] Dirichlet.continuation :=
  Dirichlet.natural_line hs hf

example (k : ℕ) : 1 ≤ capacity projective k ↔ 9 ≤ k := by
  rw [← achievable_iff_le, projective_identification]

example : Tendsto (fun s ↦ s * Dirichlet.continuation s) (𝓝[≠] (0 : ℂ))
    (𝓝 (1 / (Real.log 6 : ℂ))) := by
  simpa [Dirichlet.point, Dirichlet.scale] using (Dirichlet.residue 0).1

example (j : ℤ) : ¬ AnalyticAt ℂ Dirichlet.continuation (Dirichlet.point j) := by
  intro ha
  have h := ((tendsto_id.sub_const (Dirichlet.point j)).mul ha.continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := {Dirichlet.point j}ᶜ))
  apply (Dirichlet.residue j).2
  simpa using tendsto_nhds_unique (Dirichlet.residue j).1 h

example : ¬ AnalyticAt ℂ chart (1 / 6) := by
  intro ha
  have h := ((tendsto_id.sub_const (1 / 6 : ℂ)).mul ha.continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := {(1 / 6 : ℂ)}ᶜ))
  have hc := tendsto_nhds_unique residue h
  norm_num at hc

namespace Intermediate

open TDCSG.Smoothing.SquareLift

/-- Closure of the two actual forward letters. -/
def permutations : Array (Array Site) := Id.run do
  let mut group := #[Array.ofFn (fun i : Fin 6 ↦ i)]
  for j in [0:120] do
    if h : j < group.size then
      let q := group[j]
      for g in [A, B] do
        let p := q.map (move g)
        unless group.contains p do group := group.push p
  return group

def tuples : Array (Array Nat) := (Array.range 1024).map fun n ↦
  (Array.range 6).map fun i ↦ (4 * n / 4 ^ i) % 4

def oddSites (r : Array Nat) := (r.filter (· % 2 == 1)).size

def score (r : Array Nat) : Int × Int := Id.run do
  let mut bins := #[0, 0, 0, 0]
  for i in [0:6] do
    for j in [0:i] do
      let b := (24 + r[i]! + r[j]! - r.sum) % 4
      bins := bins.modify b (· + 1)
  return (Int.ofNat bins[0]! - bins[2]!, Int.ofNat bins[1]! - bins[3]!)

/-- Full character equality uses a constant shift modulo four. -/
def freeCharacters (G : Array (Array Site)) := tuples.filter fun r ↦
  (G.filter fun p ↦ (Array.range 6).all fun i ↦
    (r[i]! + r[p[0]!.val]!) % 4 == r[p[i]!.val]!).size == 1

def check (name : String) (s : Array (Array Nat)) (n : Nat) (points : List (Int × Int)) :
    IO Unit := do
  let actual := (s.map score).toList.eraseDups
  unless s.size == n && actual.length == points.length && points.all actual.contains do
    throw (IO.userError s!"{name} failed with {s.size} tuples and points {actual}")
  IO.println s!"{name} checked {n} characters"

def checks : IO Unit := do
  let G := permutations
  unless G.size == 120 do throw (IO.userError "incorrect planar order")
  let free := freeCharacters G
  for k in [0:4] do
    let t := tuples.filter fun r ↦ r.sum % 2 == k % 2
    let v := t.filter fun r ↦ min (oddSites r) (6 - oddSites r) == 2 + k % 2
    if k % 2 == 0 then
      let u := v.filter fun r ↦
        (if r.sum % 4 == k then oddSites r else 6 - oddSites r) == 2 + k
      let w := v.filter fun r ↦ !u.contains r
      check "Order 64, first even restriction" u 240 [(7,0),(-1,4),(-1,-4),(-1,0)]
      check "Order 64, second even restriction" w 240 [(-5,8),(-5,-8),(-1,0),(3,0)]
      check "Signs, even" v 480 [(7,0),(-1,4),(-1,-4),(-1,0),(-5,8),(-5,-8),(3,0)]
    else
      check "Both intermediate groups, odd" v 320 [(-9,0),(3,4),(3,-4),(-1,0)]
    check "Trivial stabilizer, planar" (free.filter fun r ↦ r.sum % 2 == k % 2) 120 [(-1,0)]

#eval checks

end Intermediate
