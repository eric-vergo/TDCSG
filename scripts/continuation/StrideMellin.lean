/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.StrideMellin

/-!
# Downstream checks of the subtracted integral

The two ramified examples at level twelve test the determinant itself.
The numerical controls compare log-scale quadrature of the finite cotangents
with sums over positive integers for both parity components at three halves.
-/

open TDCSG.Continuation.StrideMellin TDCSG.Continuation.StableStride

section

private theorem stable_of_square {n : ZMod 12} (h : n * n * (n * n) = n * n) :
    stable n = n * n := by
  rw [← stable_sq, ← stable_mul]
  exact IsIdempotentElem.pow_eq h (depth_pos _).ne'

private theorem period_two : period (2 : ZMod 12) = 3 := by
  rw [period, stable_of_square (by decide), addOrderOf_eq_iff (by decide : 0 < 3)]
  decide

private theorem period_three : period (3 : ZMod 12) = 4 := by
  rw [period, stable_of_square (by decide), addOrderOf_eq_iff (by decide : 0 < 4)]
  decide

example (z : ℂ) : LinearMap.det (1 - z • action (ZMod 12) 2) = 1 - z ^ 2 := by
  have h := local_factor (2 : ZMod 12) z
  dsimp only at h
  have hx : orderOf (ZMod.castHom (period_dvd (2 : ZMod 12))
      (ZMod (period (2 : ZMod 12))) 2) = 2 := by
    rw [map_ofNat, period_two, orderOf_eq_iff (by decide : 0 < 2)]
    decide
  rw [hx, period_two, show Nat.totient 3 / 2 = 1 by decide, pow_one] at h
  exact h

example (z : ℂ) : LinearMap.det (1 - z • action (ZMod 12) 3) = 1 - z ^ 2 := by
  have h := local_factor (3 : ZMod 12) z
  dsimp only at h
  have hx : orderOf (ZMod.castHom (period_dvd (3 : ZMod 12))
      (ZMod (period (3 : ZMod 12))) 3) = 2 := by
    rw [map_ofNat, period_three, orderOf_eq_iff (by decide : 0 < 2)]
    decide
  rw [hx, period_three, show Nat.totient 4 / 2 = 1 by decide, pow_one] at h
  exact h

example (z : ℂ) : LinearMap.det (1 - z • zeroExtension 12 2) = 1 :=
  local_zero (by decide) z

example : (action_extends (ZMod 6)).eigen 1 2 = 1 ∧ (zero_extends 6).eigen 1 2 = 0 := by
  refine ⟨principal _, ?_⟩
  rw [zero_eigen]
  exact MulChar.map_nonunit _ (by decide)

-- The odd row lifted from three to six sees the sign again at the lost prime.
example (χ : DirichletCharacter ℂ 3) (hχ : χ (-1) = -1) :
    let ψ := χ.changeLevel (by decide : 3 ∣ 6)
    (action_extends (ZMod 6)).eigen ψ 2 = -1 ∧ (zero_extends 6).eigen ψ 2 = 0 := by
  dsimp only
  constructor
  · have h := action_eigen (χ.changeLevel (by decide : 3 ∣ 6)) 2
    have h' := DirichletCharacter.primitiveCharacter_changeLevel_apply (by decide : 3 ∣ 6) χ 2
    have hc : IsCoprime (2 : ℤ) (3 : ℕ) := ⟨-1, 1, by norm_num⟩
    rw [χ.primitiveCharacter_apply_of_isCoprime hc] at h'
    push_cast at h h'
    rw [h, h', show (2 : ZMod 3) = -1 by decide, hχ]
  rw [zero_eigen]
  exact MulChar.map_nonunit _ (by decide)

example {s : ℂ} (hs : 1 < s.re) (ht : s.re < 2) :
    HasMellin (corrected (fun _ : ZMod 1 ↦ 1)) (1 - s)
      (Complex.I * Real.pi / Complex.sin (Real.pi * (s / 2)) *
        series (fun _ : ZMod 1 ↦ 1) s) := by
  convert corrected_mellin (fun _ : ZMod 1 ↦ 1) hs ht using 1
  ring

end

#print axioms summable_signed
#print axioms signed_sum
#print axioms paired_sum
#print axioms dilates_mellin
#print axioms corrected_mellin
#print axioms calibration
#print axioms maximal_calibration
#print axioms matrix_hasSum
#print axioms matrix_mellin
#print axioms matrix_wave
#print axioms analytic_eigen
#print axioms matrix_residue
#print axioms matrix_analytic
#print axioms continued_wave
#print axioms determinant_residue
#print axioms maximal_residue
#print axioms zero_residue
#print axioms det_maximal
#print axioms det_zero
#print axioms local_prod
#print axioms local_factor
#print axioms local_zero
#print axioms euler_product
#print axioms glued_left
#print axioms glued_entire
#print axioms glued_eq_series
#print axioms ordinary_eq_series
#print axioms entire_equation

private def piVal : Float := 3.141592653589793

-- Real and imaginary parts of the corrected site cotangent before scaling by π/N.
private def site (n j : Nat) (u : Float) : Float × Float := Id.run do
  let θ := piVal * j.toFloat / n.toFloat
  let v := piVal * u / n.toFloat
  if j == 0 then
    if v > 25 then return (0, 1 - 1/v)
    if v < 0.001 then return (0, v/3 - v*v*v/45)
    return (0, 1 + 2 / ((2*v).exp - 1) - 1/v)
  let b := θ.cos / θ.sin
  if v > 25 then return (-b, 1)
  let sh := (v.exp - (-v).exp)/2
  let ch := (v.exp + (-v).exp)/2
  let d := θ.sin*θ.sin + sh*sh
  return (-b*sh*sh/d, sh*ch/d)

private def integralTest (a : Array Float) : Float × Float := Id.run do
  let mut re := 0.0
  let mut im := 0.0
  for k in [:2560] do
    let t := (k.toFloat + 0.5)/32 - 40
    let u := t.exp
    let w := piVal / (32*a.size.toFloat*u.sqrt)
    for j in [:a.size] do
      let (r,i) := site a.size j u
      re := re + a[j]!*r*w
      im := im + a[j]!*i*w
  return (re,im)

-- Midpoint integral tail for each residue separately.
private def dirichletTest (a : Array Float) (reflect : Bool) : Float := Id.run do
  let m := a.size * 2000
  let mut acc := 0.0
  for k in [:m] do
    let j := (k+1) % a.size
    let x := (k+1).toFloat
    acc := acc + a[if reflect then (a.size-j)%a.size else j]! / (x*x.sqrt)
  for k in [:a.size] do
    let j := (k+1) % a.size
    let x := (m+k+1).toFloat - a.size.toFloat / 2
    acc := acc + 2*a[if reflect then (a.size-j)%a.size else j]! / (a.size.toFloat * x.sqrt)
  return acc

-- Average over units satisfying the stabilized endpoint test for input one.
private def entry (n y : Nat) (zero : Bool) : Array Float := Id.run do
  let units := (List.range n).filter fun a ↦ a.gcd n == 1
  return ((List.range n).map fun j ↦
    let d := j^n % n
    let row := units.filter fun a ↦ a*d%n == j*d%n
    if (zero && j.gcd n != 1) || !row.contains y then 0.0 else 1 / row.length.toFloat).toArray

private def audit : IO Unit := do
  let mut tests := 0
  let mut worst := 0.0
  for n in [1,3,4,5,6,8,10,12,15,20] do
    for y in List.range n do
      if y.gcd n != 1 then continue
      for zero in [false,true] do
        let a := entry n y zero
        let (r,i) := integralTest a
        let p := dirichletTest a false
        let q := dirichletTest a true
        let c := piVal / Float.sqrt 2
        let error := max (r + c*(p-q)).abs (i - c*(p+q)).abs
        unless error < 0.0000001 do
          throw <| IO.userError s!"mismatch at {(n,y,zero)}"
        tests := tests + 1
        worst := max error worst
  IO.println s!"{tests} cases, maximum absolute component error × 10^9 = {worst * 1e9}"

#eval audit

-- The first possible collision of stochastic alternatives is at level 24.
private def cyclicUnits (d : Nat) : Bool := Id.run do
  let units := (List.range d).filter fun a ↦ a.gcd d == 1
  return units.any fun u ↦
    ((List.range units.length).map fun k ↦ u^k%d).eraseDups.length == units.length

private def allPrimeImagesCyclic (n : Nat) : Bool :=
  n.primeFactorsList.all fun p ↦ cyclicUnits (n / Nat.gcd n (p^n))

#guard ((List.range 23).map (· + 1)).all allPrimeImagesCyclic
#guard !allPrimeImagesCyclic 24

private def sign24 (eight : Bool) (j : Nat) : Bool :=
  if eight then j%8 == 1 || j%8 == 7 else j%4 == 1

private def support24 (eight : Bool) (j : Nat) : List Nat := Id.run do
  let units := (List.range 24).filter fun a ↦ a.gcd 24 == 1
  if j%2 == 0 then return units
  if j%3 != 0 then return [j%24]
  return units.filter fun u ↦ sign24 eight u == sign24 eight j

-- Compare convolution of the two uniform row laws to the law at the product.
private def check24 (eight : Bool) : Bool := Id.run do
  for i in [:24] do
    let a := support24 eight i
    if a.length != (support24 (!eight) i).length || a.isEmpty then return false
    for j in [:24] do
      let b := support24 eight j
      let c := support24 eight (i*j)
      let ab := a.flatMap fun x ↦ b.map fun y ↦ x*y%24
      if c.any (fun z ↦ ab.count z * c.length != ab.length) then return false
  return true

#guard check24 true && check24 false
#guard support24 true 3 != support24 false 3
#guard !sign24 true 3 && !sign24 false 3

-- Over complex amplitudes the lost prime itself must generate the surviving units.
private def allPrimeGenerators (n : Nat) : Bool :=
  n.primeFactorsList.all fun p ↦
    let d := n / Nat.gcd n (p^n)
    let count := (List.range d).countP fun a ↦ a.gcd d == 1
    ((List.range count).map fun k ↦ p^k%d).eraseDups.length == count

#guard ((List.range 13).map (· + 1)).all allPrimeGenerators
#guard !allPrimeGenerators 14 && allPrimeImagesCyclic 14
