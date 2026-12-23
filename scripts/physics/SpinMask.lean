/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import Std
import TDCSG.Physics.SpinMaskCompiler

/-!
# Numerical replay of the actual signed disk words

Run `lake env lean --run scripts/physics/SpinMask.lean`. The floating-point evaluator tests the
actual centres and disk memberships at every intermediate signed step. It rejects all
rim tests in these strict examples and separately checks the finite permutation image.
-/

open TDCSG.Physics.SpinMask

-- Exact downstream checks, separate from the numerical replay below.
example : ∃ P : Register 6 2, ∀ S : Finset (ZMod 6), ∃ w, LocalMask P 3 w (· ∈ S) :=
  exists_masks (by norm_num) (by norm_num) (by norm_num)

example : ∃ P : Contact 5 4 (3 / 2), ∀ σ : Equiv.Perm (NonzeroLabel 5), ∃ w,
    P.Realizes w (spareExtension σ) ∧
    ((eval 5 4 (3 / 2) w).1 (P.site 0) ∈ TDCSG.leftDisk (3 / 2) ↔ Equiv.Perm.sign σ = 1) :=
  compile_below_two (by norm_num) (by norm_num) (by norm_num)

example {r v : ℝ} (hr : r < 2) (hv : |v| < r)
    (hz : TDCSG.leftCenter + (v : ℂ) ∈ TDCSG.rightDisk r) :
    r < dist (TDCSG.permB 4 r (TDCSG.leftCenter + v)) TDCSG.leftCenter ∧
    r < dist ((TDCSG.permB 4 r)⁻¹ (TDCSG.leftCenter + v)) TDCSG.leftCenter := by
  have hcos : Real.cos (2 * Real.pi * (1 : ℕ) / (4 : ℕ)) ≤ 0 := by
    rw [show 2 * Real.pi * (1 : ℕ) / (4 : ℕ) = Real.pi / 2 by norm_num; ring,
      Real.cos_pi_div_two]
  simpa only [pow_one] using radial_exit_signed_of_nonpos (M := 4) (by norm_num)
    hr (k := 1) (by norm_num) hv hcos hz

#print axioms positive_completion
#print axioms exists_masks
#print axioms two_exit_register
#print axioms radial_exit_signed_of_nonpos
#print axioms conjugated_apply_image
#print axioms complement_exit_register
#print axioms Contact.cycle_action
#print axioms Contact.compile
#print axioms Contact.spare_read
#print axioms forced_spare_sign

namespace SpinMaskReplay

abbrev Point := Float × Float
abbrev Block := Bool × Int
abbrev Word := List Block
abbrev State := Point × Float

private def pi : Float := 3.141592653589793
private def eps : Float := 0.0000001

private def normSq (z : Point) : Float := z.1*z.1 + z.2*z.2

private def distSq (z : Point) (right : Bool) : Float :=
  normSq (z.1 - (if right then 1 else -1), z.2)

private def inDisk (r : Float) (right : Bool) (z : Point) : Bool :=
  distSq z right < r*r

private def near (z w : Point) : Bool :=
  normSq (z.1 - w.1, z.2 - w.2) < eps*eps

private def phaseNear (a b : Float) : Bool :=
  near (a.cos, a.sin) (b.cos, b.sin)

private def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def step (n m : Nat) (r : Float) (b : Block) (s : State) : IO State := do
  let c : Float := if b.1 then 1 else -1
  let order := if b.1 then m else n
  let angle := -2*pi*(b.2.toFloat)/order.toFloat
  let z := s.1
  check ((distSq z b.1 - r*r).abs > eps) s!"Rim test at {z}, {r}, {b}"
  if inDisk r b.1 z then
    let u := z.1-c
    return ((c + angle.cos*u - angle.sin*z.2, angle.sin*u + angle.cos*z.2), s.2 + angle/2)
  else
    return s

private def apply (n m : Nat) (r : Float) (w : Word) (s : State) : IO State :=
  w.reverse.foldlM (fun x b ↦ step n m r b x) s

private def undo (w : Word) : Word := w.reverse.map fun (b,k) ↦ (b,-k)

private def test (right : Bool) (order : Nat) (access : Word) : Word :=
  undo access ++ [(right, (order : Int))] ++ access

private def D (k : Nat) : Word := [(true, k)]
private def A (i : Int) : Word := [(false, i)]
private def C (k : Nat) : Word := D k ++ A 1 ++ undo (D k)

private def cycleWord (k i : Nat) : Word :=
  D k ++ A i ++ undo (D k) ++ A (-(i : Int))

private def doubleSwap (k i j : Nat) : Word :=
  undo (cycleWord k i) ++ cycleWord k j ++ undo (cycleWord k i)

private def frame (n : Nat) (v phase : Float) (i : Nat) : State :=
  let a := -2*pi*i.toFloat/n.toFloat
  ((-1 + v*(phase+a).cos, v*(phase+a).sin), a/2)

private def maskWord (n m : Nat) (r : Float) (bits : Nat) : Word := Id.run do
  let mut w := []
  for i in [:n] do
    if bits.testBit i then
      let target := if r == 2 then n-1 else 0
      let shift := (target+n-i)%n
      let bit := if r == 2 then (A n ++ test false n (C (m/2) ++ A shift))
        else if r < 2 then test true m (A shift) else A n ++ test true m (A shift)
      w := bit ++ w
  return w

private def checkMasks (n m : Nat) (r v phase : Float) : IO Unit := do
  for bits in [:2^n] do
    for i in [:n] do
      let s := frame n v phase i
      let y ← apply n m r (maskWord n m r bits) s
      check (near y.1 s.1 && phaseNear y.2 (s.2 + if bits.testBit i then pi else 0))
        s!"Wrong mask at ({n}, {m}, {r}), pattern {bits}, site {i}"
  IO.println s!"All {2^n} local spin masks verified for ({n}, {m}, {r})."

private def leftRegister (n : Nat) (v phase : Float) : Array State :=
  (Array.range n).map (frame n v phase)

private def checkContact (n m k : Nat) (r v : Float) (arithmetic : Bool) : IO Unit := do
  let P := leftRegister n v 0
  let y ← apply n m r (D k) P[0]!
  let Q := P.push y
  for i in [1:n] do
    for j in [:n+1] do
      let out ← apply n m r (cycleWord k i) Q[j]!
      let t := if j == 0 then n else if j == n then i else if j == i then 0 else j
      check (near out.1 Q[t]!.1 && phaseNear out.2 Q[t]!.2)
        s!"Signed cycle mismatch, ({n}, {m}, {r}), cycle {i}, input {j}"
    let replacement := D k ++ A i ++ undo (D k) ++ A (n-i : Nat)
    let bad ← apply n m r replacement Q[0]!
    check (near bad.1 y.1 && phaseNear bad.2 (y.2 + pi)) "Positive-completion control"
  for i in [1:n] do
    for j in [i+1:n] do
      for l in [:n+1] do
        let out ← apply n m r (doubleSwap k i j) Q[l]!
        let t := if l == 0 then n else if l == n then 0
          else if l == i then j else if l == j then i else l
        check (near out.1 Q[t]!.1 && phaseNear out.2 Q[t]!.2) "Double-swap parity control"
  if arithmetic then
    let mut readings : Array Int := #[0]
    for u in [1:n] do
      let mut current : Array Nat := Array.range n
      let mut w : Word := []
      for j in [1:n] do
        let target := u*j%n
        let i := current[j]!
        if i != target then
          current := current.map fun a ↦ if a == i then target else if a == target then i else a
          w := doubleSwap k i target ++ w
      for j in [1:n] do
        let out ← apply n m r w P[j]!
        check (near out.1 P[u*j%n]!.1 && phaseNear out.2 P[u*j%n]!.2) "Unit multiplier"
      let spare ← apply n m r w P[0]!
      let sign : Int := if inDisk r false spare.1 then 1 else -1
      let expected : Int := if (Array.range n).any (fun j ↦ j*j%n == u) then 1 else -1
      check (sign == expected) "Legendre spare sign"
      readings := readings.push sign
    IO.println s!"Order {n} spare readout {readings}."
  IO.println s!"Signed cycles and double swaps verified for ({n}, {m}, {r}, k={k})."

private def permutation (n m : Nat) (r : Float) (Q : Array State) (w : Word) :
    IO (Array Nat) := do
  let mut out := #[]
  for x in Q do
    let y ← apply n m r w x
    let some i := Q.findIdx? (fun z ↦ near z.1 y.1)
      | throw (IO.userError s!"Escaped the register: {y.1}")
    out := out.push i
  check (out.toList.eraseDups.length == Q.size) "Register permutation is not injective"
  return out

private def checkTwo (n m b : Nat) (word : String) : IO Unit := do
  let P := leftRegister n 0.1 ((b-1 : Nat).toFloat*pi/n.toFloat)
  for i in [:n] do
    check (inDisk 2 true P[i]!.1 == (i < b)) "Unexpected contact block"
  let Y ← (P.extract 0 b).mapM (apply n m 2 (D (m/2)))
  let Q := P ++ Y
  let w := word.toList.reverse.flatMap (fun c ↦ if c == 'A' then A 1 else C (m/2))
  let s ← permutation n m 2 Q w
  check (((Array.range Q.size).filter (fun i ↦ s[i]! != i)).size == 3) "Missing three-cycle"
  IO.println s!"Actual radius-two three-cycle verified for ({n}, {m}, b={b})."

private def checkFourException : IO Unit := do
  let P := leftRegister 4 0.1 (pi/4)
  let Y ← (P.extract 0 2).mapM (apply 4 2 2 (D 1))
  let Q := P ++ Y
  let a ← permutation 4 2 2 Q (A 1)
  let c ← permutation 4 2 2 Q (C 1)
  let id := Array.range Q.size
  let mut seen : Std.HashSet (Array Nat) := {id}
  let mut queue := #[id]
  let mut head := 0
  while head < queue.size do
    let p := queue[head]!
    for g in [a,c] do
      let word := p.map (g[·]!)
      if !seen.contains word then
        seen := seen.insert word
        queue := queue.push word
    head := head + 1
  check (queue.size == 120 && queue.all (fun p ↦
    (id.filter (fun i ↦ p[i]! != i)).size != 3)) "Width-two fourfold control"
  IO.println "The fourfold width-two register generates 120 permutations and no three-cycle."

private def checkBeyond (n m : Nat) (r v : Float) : IO Unit := do
  let P := leftRegister n v 0
  let mut Y : Array State := #[]
  for i in [:n] do
    check (inDisk r true P[i]!.1 == (i != 0)) "Complementary singleton"
    if i != 0 then
      let y ← apply n m r (D (m/2)) P[i]!
      let y' ← apply n m r (undo (D (m/2))) P[i]!
      check (!inDisk r false y.1 && !inDisk r false y'.1) "Half-order exit beyond two"
      Y := Y.push y
  let Q := P ++ Y
  let s ← permutation n m r Q (A 1 ++ C (m/2) ++ A (-1) ++ undo (C (m/2)))
  check (((Array.range Q.size).filter (fun i ↦ s[i]! != i)).size == 3)
    "Complementary singleton yields one-point commutator"
  IO.println s!"Beyond-two one-point compiler verified for ({n}, {m}, {r})."

def run : IO Unit := do
  checkMasks 2 3 1.5 0.51 0
  checkMasks 6 3 2 0.1 (pi/3)
  checkMasks 6 2 2 0.1 (pi/3)
  checkMasks 6 3 7 (-5.001) 0
  checkContact 5 4 1 1.5 0.51 true
  checkContact 7 3 1 1.8 0.201 true
  for (n,b,w) in [(2,1,"AC"), (3,1,"A"), (4,1,"AAAC"), (5,2,"AACAAC"),
      (6,3,"AAAACAACAACAAC"), (7,3,"AAAAAACAAACCAAAC")] do
    checkTwo n 3 b w
  checkFourException
  checkBeyond 3 2 3.4 (-1.401)
  checkBeyond 6 3 2.79 (-0.7901)

end SpinMaskReplay

def main : IO Unit := SpinMaskReplay.run
