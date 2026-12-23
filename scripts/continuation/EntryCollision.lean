/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Continuation.EntryCollision

open TDCSG.Continuation.EntryCollision

example : Collision 3783 2428 (1 / 2) := collision_3783
example : Collision 2716 101 (1 / 2) := collision_2716

#print axioms Law.coordinate
#print axioms Split.extends_units
#print axioms difference
#print axioms collision_of_shift
#print axioms collision_3783
#print axioms collision_2716
#print axioms paired_gap
#print axioms operator_gap

-- Count output labels in each retained fibre. Return the mass times the unit count.
private def count (d p r g w j : ℕ) : ℕ :=
  let f (a : ℕ) := if j % a = w % a then a - 1 else 0
  let D := if j.gcd d ≠ 1 || j % g = 0 then 1 else if j % d = w % d then 2 else 0
  D * (if j % p = 0 then 1 else f p) * (if j % r = 0 then 1 else f r)

private def audit (d p r w : ℕ) : List (ℕ × ℤ) × ℕ × ℕ × ℤ := Id.run do
  let N := d * p * r
  let mut out := []
  let mut s := 0
  let mut t := 0
  let mut acc : ℤ := 0
  for j in [1:N+1] do
    let a := count d p r r w j
    let b := count d p r p w j
    s := s + a
    t := t + b
    acc := 2 * acc + a - b
    if a ≠ b then out := (j, (a : ℤ) - b) :: out
  return (out.reverse, s, t, acc)

#guard audit 3 13 97 2428 == ([(1843,-12),(1846,96),(3104,12),(3107,-96)],3783,3783,0)
#guard audit 4 7 97 101 == ([(1067,6),(1071,-96),(2425,-6),(2429,96)],2716,2716,0)
#guard (audit 4 7 97 1).2.2.2 != 0

-- Enumerate the shift construction with d ≥ 3, k ≤ 11 and dpr ≤ 3783.
private def candidates : List (ℕ × ℕ × ℕ × ℕ) := Id.run do
  let mut out := []
  for k in [3:12] do
    for d in [3:k+1] do
      if k % d ≠ 0 then continue
      for p in [2:3783 / d + 1] do
        let r := 2^k * (p - 1) + 1
        if d * p * r > 3783 then break
        if p.Prime && r.Prime && (d * k).gcd (p * r) = 1 then
          out := (d,p,r,k) :: out
  return out.reverse

#eval candidates
#guard candidates == [(3,13,97,3),(4,7,97,4)]

-- At twelve the common denominator for normalized dyadic entries is 4095.
private def weight (c : ℕ → ℤ) : ℤ :=
  (List.range 12).foldl (fun t n ↦ 2 * t + c (n + 1)) 0

private def sign (m n : ℕ) : ℤ :=
  if n % m = 1 then 1 else if n % m = m - 1 then -1 else 0

private def four (keep : Bool) : List ℤ :=
  [weight (fun _ ↦ 1), weight (sign 3),
   weight (fun n ↦ if keep || n % 3 ≠ 0 then sign 4 n else 0),
   weight (fun n ↦ sign 3 n * sign 4 n)]

private def distance (x y : List ℤ) :=
  (x.zipWith (fun a b ↦ (a - b).natAbs) y).foldl max 0

#guard four true == [4095,1170,1638,1890]
#guard four false == [4095,1170,2142,1890]
#guard distance (four true) (four false) == 504
#guard ((four false).permutations.map (distance (four true))).min? == some 252

-- Floating-point controls only. Each interior vertex corresponds to χ₄ times
-- a nontrivial character taking generator g modulo ℓ to exp(2πik/(ℓ−1)).
private def path (l g : ℕ) (ks : List ℕ) : Float := Id.run do
  let mut log := Array.replicate l 0
  let mut u := 1
  for i in [0:l-1] do
    log := log.set! u i
    u := u * g % l
  let mut prev := (0.0, 0.0)
  let mut cost := 0.0
  for k in ks do
    let mut x := 0.0
    let mut y := 0.0
    for i in [1:61:2] do
      if k ≠ 0 && i % 7 = 0 then continue
      let a := 6.283185307179586 * ((k * log[i]!) % (l-1)).toFloat / (l-1).toFloat
      let v := (sign 4 i).toFloat / (2^i : ℕ).toFloat
      x := x + v * a.cos
      y := y + v * a.sin
    if k ≠ 0 then
      let dx := x - prev.1
      let dy := y - prev.2
      cost := max cost (dx * dx + dy * dy).sqrt
    prev := (x,y)
  return cost

#eval path 101 2 [0,100]
#eval path 1009 11 [0,860,356,1008]
#eval path 10007 5 [0,8716,8931,860,430,10006]


-- Each complete series is trapped between its first difference and its first term.
private def bracket (j a k s : ℕ) : Bool :=
  let t := s + 1
  2^k * j^s * ((j+k+a)^s - (j+k)^s) > (j+k)^s * (j+k+a)^s &&
    2^k * j^t * (j+a)^t < (j+k)^t * ((j+a)^t - j^t)

#guard bracket 1843 1261 3 1278
#guard bracket 1067 1358 4 740

-- Integer counts for the two determinant ties. Divide by m(2^N−1).
private def detector (N : ℕ) (f : ℕ → ℤ) : ℤ :=
  (List.range N).foldl (fun t n ↦ 2 * t + f (n + 1)) 0

private def fourteen (principal : Bool) (j : ℕ) : ℤ :=
  if j % 7 = 0 then 0
  else if j % 2 ≠ 0 then if j = 1 then 6 else 0
  else if principal || [1,2,4].contains (j % 7) then 1 else -1

private def twentyFour (modFour : Bool) (j : ℕ) : ℤ :=
  if j % 2 = 0 then 1
  else if j % 3 ≠ 0 then if j = 5 then 8 else 0
  else if (if modFour then j % 4 == 1 else [3,5].contains (j % 8)) then 2 else 0

#guard detector 14 (fourteen true) == 3034 * 18
#guard detector 14 (fourteen false) == 9010 * 6
#guard detector 24 (twentyFour true) == 3284087 * 3
#guard detector 24 (twentyFour false) == 4660343 * 3
