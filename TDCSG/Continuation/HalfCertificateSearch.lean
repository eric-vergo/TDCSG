/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Data.List.Basic

/-!
# Exhaustion of the early prime assignments for integral traces
-/

@[expose] public section

namespace TDCSG.Continuation.RealThermal.Half

/-- Exponents in the twelfth roots, with code twelve reserved for zero. -/
abbrev Pair := ℕ × ℕ

def mul (x y : ℕ) : ℕ := if x == 12 || y == 12 then 12 else (x + y) % 12

/-- Twice the real part plus two, on fourth and sixth roots and zero. -/
def digit (x : ℕ) : ℕ :=
  if x == 0 then 4 else if x == 6 then 0 else
    if x == 2 || x == 10 then 3 else if x == 4 || x == 8 then 1 else 2

/-- At two we can conjugate a row. After twelve only the trace of a new prime matters. -/
def options (quartic : Bool) (n : ℕ) : List ℕ :=
  if n == 2 || 12 < n then
    if quartic then [0, 3, 6, 12] else [0, 2, 4, 6, 12]
  else
    if quartic then [0, 3, 6, 9, 12] else [0, 2, 4, 6, 8, 10, 12]

/-- The history runs backwards from index `n - 1`. -/
def choices (u v : Bool) (p n : ℕ) (h : List Pair) : List Pair :=
  if n == p then
    (options u n).flatMap fun x ↦ (options v n).map fun y ↦ (x, y)
  else
    let a := h[n - 1 - p]!
    let b := h[n - 1 - n / p]!
    [(mul a.1 b.1, mul a.2 b.2)]

/-- Each entry gives a divisor, the index itself for a free choice. -/
def schedule (opp : Bool) : List ℕ :=
  if opp then [2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 13, 2, 3, 2, 17, 2, 19, 2, 3, 2, 23, 2]
  else [2, 3, 2, 5, 2, 7, 2, 3, 2]

/-- Both signed carries are offset by four. The output is true if every assignment
fails a necessary test. -/
def search (opp u v : Bool) (n f r : ℕ) (d : Bool) (h : List Pair) : List ℕ → Bool
  | [] => false
  | p :: ps =>
    (choices u v p n h).all fun xy ↦
      let a := digit xy.1
      let b := digit xy.2
      let i := 2 * f + a
      let j := r + a + (if opp then b else 4 - b)
      let differs := d || a != b
      (n == 2 && xy.1 == 12 && xy.2 == 12) ||
        i ≤ 4 + b || 12 + b ≤ i || j % 2 != 0 || (!opp && n == 6 && !differs) ||
          search opp u v (n + 1) (i - (4 + b)) (j / 2) differs (xy :: h) ps

def check (opp u v : Bool) : Bool :=
  search opp u v 2 4 (if opp then 6 else 4) false [] (schedule opp)

set_option maxHeartbeats 2500000 in
-- The kernel reduces the full search tree for each of the eight pairs of alphabets and signs.
/-- Equal signs force agreement through six. Opposite signs leave no assignment. -/
theorem exhaust (opp u v : Bool) : check opp u v = true := by
  cases opp <;> cases u <;> cases v <;> decide +kernel

end TDCSG.Continuation.RealThermal.Half
