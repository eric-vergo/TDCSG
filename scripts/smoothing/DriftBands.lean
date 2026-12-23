/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Smoothing

open TDCSG.Smoothing.DetunedLoss TDCSG.Smoothing.DriftBands TDCSG.Smoothing.DriftIndices
open TDCSG.Walls.DeletedPulse

-- At the two sides of resonance the answers differ from one another and from zero.
example {δ : ℝ} (a : -24 / 875 < δ) (b : δ < 24 / 725) {L : ℕ} (hL : 0 < L) :
    lost δ L 3 ↔ L < (if δ < 0 then 40 else if δ = 0 then 37 else 39) := by
  rw [classification (by rw [abs_le]; constructor <;> linarith) hL, threshold]
  split_ifs <;> first | rfl | linarith

example {δ : ℝ} (a : -24 / 475 < δ) (b : δ ≤ -8 / 225) {L : ℕ} (hL : 0 < L) :
    lost δ L 3 ↔ L < 37 := by
  rw [classification (by rw [abs_le]; constructor <;> linarith) hL, threshold]
  split_ifs <;> first | rfl | linarith

example {δ : ℝ} (a : 8 / 175 ≤ δ) (b : δ < 24 / 325) {L : ℕ} (hL : 0 < L) :
    lost δ L 3 ↔ L < 34 := by
  rw [classification (by rw [abs_le]; constructor <;> linarith) hL, threshold]
  split_ifs <;> first | rfl | linarith

example : threshold (1 / 50) = threshold (24 / 925) ∧
    (¬ ∃ x, long (1 / 50) x 0 = true ∧ long (1 / 50) x 37 = true) ∧
    (∃ x, long (24 / 925) x 0 = true ∧ long (24 / 925) x 37 = true) := by
  rw [long_pair (by norm_num) (by norm_num), long_pair (by norm_num) (by norm_num)]
  norm_num [threshold]

-- The new pair becomes visible exactly when original tick 37 enters the record.
example {L : ℕ} (hL : L ≤ 40) :
    SameWords (1 / 50) (24 / 925) L 4 ∧ SameWords (1 / 50) (24 / 925) L 8 ↔ L ≤ 37 := by
  rw [full_iff hL (by norm_num) (by norm_num)]
  norm_num [Matches]

example : lost 0 36 3 ∧ ¬ lost 0 37 3 := by
  rw [classification (by norm_num) (by decide), classification (by norm_num) (by decide)]
  norm_num [threshold]

-- Enumerate candidate collisions of two edges with distinct original tick labels.
private def events : List ℚ :=
  ([4, 8] : List ℚ).flatMap fun p ↦ (List.range 39).flatMap fun j ↦
    ([-9, 0, 9] : List ℚ).flatMap fun s ↦ (List.range 12).filterMap fun k ↦
      let δ := 8 * (p * (25 * k + s) / (25 * (j + 1 : ℚ)) - 1)
      if |δ| ≤ 1 / 10 then some δ else none

private def points : List ℚ :=
  let edges := ((-1 / 10 :: 1 / 10 :: events).eraseDups.mergeSort (· ≤ ·))
  let mids := (edges.zip (edges.drop 1)).map fun z ↦ (z.1 + z.2) / 2
  (edges ++ mids).mergeSort (· ≤ ·)

-- At the last collision retain both original tick labels beside the survivor index.
private def changes (a u v d e L : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (L - 1)).filterMap fun j ↦
    if row 4 16 a u (tick d j) != row 8 16 a v (tick e j)
      then some (j, tick d j, tick e j) else none

example : changes 399 1604 5577 7 10 39 =
    [(14, 15, 15), (17, 18, 18), (22, 23, 23), (25, 26, 26), (30, 31, 31),
      (33, 34, 34)] := by decide +kernel

example : changes 401 1939 5497 14 10 38 =
    [(6, 6, 6), (18, 19, 19), (21, 22, 22), (26, 27, 27), (29, 30, 30),
      (34, 35, 35)] := by decide +kernel

def main : IO Unit := do
  let expected := [30, 30, 30, 30, 30, 33, 33, 37, 37, 38, 38, 40, 37,
    39, 39, 39, 37, 37, 34, 34, 31, 31, 31, 31, 31]
  unless points.length == expected.length do
    throw <| IO.userError "unexpected event count"
  for (δ, n) in points.zip expected do
    let r := 25 * (1 + δ / 8)
    let ok := fun L ↦ separates r.den r.num.toNat L 3
    unless ok n && !(ok (n - 1)) do
      throw <| IO.userError s!"cutoff failed at {δ}"
    IO.println s!"δ={δ} nominal={n} received={n - 1}"
  IO.println s!"-1/50 losses 7,10  {changes 399 1604 5577 7 10 39}"
  IO.println s!" 1/50 losses 14,10 {changes 401 1939 5497 14 10 38}"

#print axioms words_iff
#print axioms lost_iff
#print axioms Matches.sameCuts
#print axioms pair_iff
#print axioms full_iff
#print axioms classification
#print axioms long_pair
