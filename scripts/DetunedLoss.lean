/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing
import TDCSG.Walls.DeletedPulseSharp

open TDCSG.Smoothing.DetunedLoss TDCSG.Walls.DeletedPulse

example : lost (-8 / 225) 36 3 ∧ ¬ lost (-8 / 225) 37 3 :=
  ⟨negative_collision, mt (negative_iff (L := 37) (by decide)).mp (by decide)⟩

example : lost (8 / 175) 33 3 ∧ ¬ lost (8 / 175) 34 3 :=
  ⟨positive_collision, mt (positive_iff (L := 34) (by decide)).mp (by decide)⟩

example : lost 0 36 3 ∧ ¬ lost 0 37 3 :=
  ⟨(zero_iff (L := 36) (by decide)).mpr (by decide),
    mt (zero_iff (L := 37) (by decide)).mp (by decide)⟩

-- At a coincident rise and fall both ticks hit. Either neighbor loses one of them.
example : row 8 9 224 0 0 ∧ row 8 9 224 0 27 ∧
    ¬ row 8 9 224 3599 0 ∧ ¬ row 8 9 224 1 27 := by decide

example : row 8 7 176 1008 0 ∧ row 8 7 176 1008 21 ∧
    ¬ row 8 7 176 1007 21 ∧ ¬ row 8 7 176 1009 0 := by decide

-- Repeating the initial eight-tick block would give the wrong bit at tick eight.
example : row 4 9 224 0 0 ∧ ¬ row 4 9 224 0 8 ∧
    row 4 7 176 504 0 ∧ ¬ row 4 7 176 504 8 := by decide

-- Compare with the radius-two order bank at the same nominal length and loss model.
theorem positive_gap {L : ℕ} (hL : 0 < L) :
    ¬ lost (8 / 175) L 3 ∧ ¬ Identifies 8 3 L ↔ 34 ≤ L ∧ L ≤ 37 := by
  rw [positive_iff hL, eight_iff (by decide)]
  norm_num [eight]
  omega

theorem negative_gap {L : ℕ} (hL : 0 < L) :
    ¬ lost (-8 / 225) L 3 ∧ ¬ Identifies 8 3 L ↔ L = 37 := by
  rw [negative_iff hL, eight_iff (by decide)]
  norm_num [eight]
  omega

-- Enumerate every edge and the next half-step, even when the record is unchanged.
private def samples (p b a L : ℕ) : List ℕ :=
  let M := 50 * p * b
  let gates := (List.range M).filter fun u ↦ (List.range L).any fun i ↦
    let r := (u + 2 * i * a) % M
    r == 0 || r == 18 * p * b
  gates.flatMap fun u ↦ [u, u + 1]

private def mismatches (L : ℕ) (x y : ℕ → Bool) : List ℕ :=
  (List.range L).filter fun i ↦ x i != y i

-- Retain surviving positions and the two corresponding original tick labels.
private def witness (b a L u v d e : ℕ) : List (ℕ × ℕ × ℕ) :=
  let x := dropTick d (row 4 b a u)
  let y := dropTick e (row 8 b a v)
  (mismatches (L - 1) x y).map fun i ↦ (i, tick d i, tick e i)

example : witness 9 224 36 904 2705 7 2 =
    [(11, 12, 12), (14, 15, 15), (19, 20, 20), (22, 23, 23), (27, 28, 28), (30, 31, 31)] := by
  decide +kernel

example : witness 7 176 33 848 2401 14 10 =
    [(6, 6, 6), (18, 19, 19), (21, 22, 22), (24, 25, 25), (26, 27, 27), (29, 30, 30)] := by
  decide +kernel

private def sweep (b a L : ℕ) (expected : Bool) : IO Unit := do
  let xs := samples 4 b a L
  let ys := samples 8 b a L
  let mut ok := true
  let mut intact := L
  for u in xs do
    for v in ys do
      let x := row 4 b a u
      let y := row 8 b a v
      intact := min intact (mismatches L x y).length
      if scan 6 x y (L - 1) 0 0 0 0 ≤ 6 then ok := false
  unless (expected || intact == 8) && ok == expected && ok == separates b a L 3 do
    throw <| IO.userError s!"inconsistent sweep at rate {a}/{25*b}, length {L}"
  IO.println s!"{a}/{25*b} L={L} samples={xs.length}×{ys.length} intact={intact} separates={ok}"

def main : IO Unit := do
  for (b, a, N) in [(9, 224, 37), (7, 176, 34), (1, 25, 37)] do
    sweep b a (N - 1) false
    sweep b a N true

#print axioms cover
#print axioms realize
#print axioms separates_iff
#print axioms negative_iff
#print axioms positive_iff
#print axioms zero_iff
#print axioms positive_gap
#print axioms negative_gap
