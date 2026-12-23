/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.RealJet

/-!
# Replay of the sixfold entry and finite-jet tests

The two character multipliers reconstruct the measured entries independently of the
polynomials in the library. The integral check uses the logarithmic variable.
-/

open TDCSG.Continuation.RealJet TDCSG.Continuation.StrideMellin

example (a b : ZMod 6 → ℂ)
    (h : ∀ j < 11, iteratedDeriv j (series a) (1 / 2 : ℂ) =
      iteratedDeriv j (series b) (1 / 2 : ℂ)) : a = b := by
  apply positive (σ := 1 / 2) (by norm_num) (by norm_num)
  simpa using h

example (a b : ZMod 6 → ℂ)
    (h : ∀ j < 6, iteratedDeriv j (regular a) 1 = iteratedDeriv j (regular b) 1) :
    a = b := at_one h

example (a b : ZMod 2 → ℂ) (h : (numerator a).eval 1 = (numerator b).eval 1)
    (hl : a 0 = b 0) : a = b :=
  fixed_last (σ := 2) (by norm_num) (by norm_num) h hl (by simp)

example : firstSix ≠ secondSix := six_binary.1

#print axioms sign_test
#print axioms mellin_moment
#print axioms Bounds.unique
#print axioms ray_mellin
#print axioms above_one
#print axioms centered
#print axioms fixed_mean
#print axioms fixed_last
#print axioms laurent_difference
#print axioms at_one
#print axioms dyadic_injective_zero
#print axioms strip_mellin
#print axioms positive
#print axioms simple
#print axioms six_binary
#print axioms six_simple
#print axioms TDCSG.Continuation.RationalRow.kernel_eq_iff

-- Principal and sign eigenvalues of each stride.
private def lines (second : Bool) (j : Nat) : Int × Int :=
  let p := if j % (if second then 2 else 3) == 0 then 0 else 1
  let s := if !second && j % 2 == 0 then 0
    else if j % 3 == 0 then 0 else if j % 3 == 1 then 1 else -1
  (p, s)

private def laws (second : Bool) : Bool := Id.run do
  if lines second 1 != (1, 1) || lines second 5 != (1, -1) then return false
  for i in [:6] do
    for j in [:6] do
      let (p, s) := lines second i
      let (q, t) := lines second j
      if lines second (i*j%6) != (p*q, s*t) then return false
  return true

private def block (second : Bool) : List Int :=
  (List.range 6).map fun i ↦ let (p, s) := lines second (i+1); p-s

#guard laws false && laws true
#guard block false == [0, 1, 0, 1, 2, 0]
#guard block true == [0, 1, 1, -1, 2, 0]
#guard [false, true].all fun b ↦ (block b).foldl (fun m x ↦ 2*m+x) 0 * 21 == 4*2*63

-- Approximate the Dirichlet zero by direct truncation, then verify the sign of the
-- first derivative independently using the Mellin kernel on a log-spaced mesh.
private def direct (s : Float) : Float := Id.run do
  let mut v := 0.0
  for n in [:4096] do
    let x := 6*n.toFloat
    v := v + 0.5 * (x+3)^(-s) - (x+4)^(-s)
  return v

private def integrals (s : Float) : Float × Float := Id.run do
  let mut a := 0.0
  let mut b := 0.0
  for i in [:6000] do
    let x := i.toFloat / 200 - 25
    let q := (-x.exp).exp
    let f := (s*x).exp * q^3 * (1-2*q) / (2*(1-q^6))
    a := a + f
    b := b + x*f
  return (a / 200, b / 200)

private def audit : IO Unit := do
  let mut lo := 2.0
  let mut hi := 3.0
  for _ in [:38] do
    let mid := (lo+hi)/2
    if direct mid < 0 then lo := mid else hi := mid
  let (v, d) := integrals lo
  unless direct 2 < 0 && direct 3 > 0 && v.abs < 1e-7 && d > 0.001 do
    throw (IO.userError "The series and Mellin controls disagree")
  IO.println s!"s ≈ {lo}, Mellin residual × 10^9 ≈ {v * 1e9}, derivative ≈ {d}"

#eval audit

-- Exact integer check of the weighted falling factorials in the written proof.
-- The kth row is multiplied by the positive factor 10^k * b^(D-1).
private def checkWeights (n m a b r : Nat) : IO Nat := do
  let g := n.gcd m
  let d := n+m-g
  let mut row : Array Int := #[]
  for j in [:d] do
    let c := (List.range (m/g)).countP fun i ↦ g*i ≤ j && j < g*i+n
    row := row.push (Int.ofNat (c * a^j * b^(d-1-j)))
  for k in [:d] do
    for j in [:d] do
      let factor := Int.ofNat (10*j+r) - Int.ofNat (10*k)
      row := row.modify j (· * factor)
    unless row.sum > 0 do
      throw (IO.userError s!"weighted derivative fails at {(n,m,a,b,r,k+1)}")
  return d

private def auditWeights : IO Unit := do
  let mut count := 0
  for n in [1:13] do
    for m in [1:n+1] do
      for (a,b) in [(101,100), (2,1)] do
        for r in [1,5,9] do
          count := count + (← checkWeights n m a b r)
  IO.println s!"{count} strictly positive weighted derivatives"

#eval auditWeights
