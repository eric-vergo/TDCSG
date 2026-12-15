/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.HalfCertificateCount

/-!
# A two-coordinate search for opposite parities
-/

@[expose] public section

namespace TDCSG.Continuation.RealThermal.Half.Twelfth

/-- Residues of the two shifted trace sums modulo four. -/
def sig (a : Pair) : ℕ :=
  (digit a.1 + digit a.2) % 4 * 4 + (radical a.1 + radical a.2) % 4

def pairs (late : Bool) (n : ℕ) := phasePairs.filter fun a ↦
  sig a == n && (!late || (a.1 ≤ 6 && a.2 ≤ 6))

/-- Lookup by residue, collapsing equal traces once no future factor uses this prime. -/
def table : Bool → ℕ → List Pair
  | false, 0 => [(0, 0), (0, 6), (1, 5), (1, 7), (2, 4), (2, 8), (3, 3), (3, 9), (3, 12), (4, 2),
    (4, 10), (5, 1), (5, 11), (6, 0), (6, 6), (7, 1), (7, 11), (8, 2), (8, 10), (9, 3), (9, 9),
    (9, 12), (10, 4), (10, 8), (11, 5), (11, 7), (12, 3), (12, 9), (12, 12)]
  | false, 1 => [(1, 3), (1, 9), (1, 12), (3, 1), (3, 11), (9, 1), (9, 11), (11, 3), (11, 9),
    (11, 12), (12, 1), (12, 11)]
  | false, 2 => [(1, 1), (1, 11), (5, 5), (5, 7), (7, 5), (7, 7), (11, 1), (11, 11)]
  | false, 3 => [(3, 5), (3, 7), (5, 3), (5, 9), (5, 12), (7, 3), (7, 9), (7, 12), (9, 5),
    (9, 7), (12, 5), (12, 7)]
  | false, 4 => [(0, 4), (0, 8), (2, 3), (2, 9), (2, 12), (3, 2), (3, 10), (4, 0), (4, 6),
    (6, 4), (6, 8), (8, 0), (8, 6), (9, 2), (9, 10), (10, 3), (10, 9), (10, 12), (12, 2), (12, 10)]
  | false, 5 => [(1, 2), (1, 10), (2, 1), (2, 11), (10, 1), (10, 11), (11, 2), (11, 10)]
  | false, 6 => []
  | false, 7 => [(2, 5), (2, 7), (5, 2), (5, 10), (7, 2), (7, 10), (10, 5), (10, 7)]
  | false, 8 => [(0, 3), (0, 9), (0, 12), (2, 2), (2, 10), (3, 0), (3, 6), (4, 4), (4, 8),
    (6, 3), (6, 9), (6, 12), (8, 4), (8, 8), (9, 0), (9, 6), (10, 2), (10, 10), (12, 0), (12, 6)]
  | false, 9 => [(0, 1), (0, 11), (1, 0), (1, 6), (6, 1), (6, 11), (11, 0), (11, 6)]
  | false, 10 => []
  | false, 11 => [(0, 5), (0, 7), (5, 0), (5, 6), (6, 5), (6, 7), (7, 0), (7, 6)]
  | false, 12 => [(0, 2), (0, 10), (2, 0), (2, 6), (3, 4), (3, 8), (4, 3), (4, 9), (4, 12),
    (6, 2), (6, 10), (8, 3), (8, 9), (8, 12), (9, 4), (9, 8), (10, 0), (10, 6), (12, 4), (12, 8)]
  | false, 13 => [(1, 4), (1, 8), (4, 1), (4, 11), (8, 1), (8, 11), (11, 4), (11, 8)]
  | false, 14 => []
  | false, 15 => [(4, 5), (4, 7), (5, 4), (5, 8), (7, 4), (7, 8), (8, 5), (8, 7)]
  | true, 0 => [(0, 0), (0, 6), (1, 5), (2, 4), (3, 3), (4, 2), (5, 1), (6, 0), (6, 6)]
  | true, 1 => [(1, 3), (3, 1)]
  | true, 2 => [(1, 1), (5, 5)]
  | true, 3 => [(3, 5), (5, 3)]
  | true, 4 => [(0, 4), (2, 3), (3, 2), (4, 0), (4, 6), (6, 4)]
  | true, 5 => [(1, 2), (2, 1)]
  | true, 6 => []
  | true, 7 => [(2, 5), (5, 2)]
  | true, 8 => [(0, 3), (2, 2), (3, 0), (3, 6), (4, 4), (6, 3)]
  | true, 9 => [(0, 1), (1, 0), (1, 6), (6, 1)]
  | true, 10 => []
  | true, 11 => [(0, 5), (5, 0), (5, 6), (6, 5)]
  | true, 12 => [(0, 2), (2, 0), (2, 6), (3, 4), (4, 3), (6, 2)]
  | true, 13 => [(1, 4), (4, 1)]
  | true, 14 => []
  | true, 15 => [(4, 5), (5, 4)]
  | _, _ => []

theorem table_eq : ∀ (late : Bool) (n : Fin 16), table late n = pairs late n := by
  decide +kernel

def evenPair (n : ℕ) (h : List Pair) : Pair :=
  let x := h[n - 1 - 2]!
  let y := h[n - 1 - (n + 1) / 2]!
  (mul x.1 y.1, mul x.2 y.2)

def need (r t : ℕ) := (4 - (r + 2 * t) % 4) % 4

/-- An odd entry and its known even successor are processed in one step.
Two reflected divisions fix the residue of the odd sum. -/
def search (n f g r s : ℕ) (h : List Pair) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let b := evenPair n h
    let t := digit b.1 + digit b.2
    let u := radical b.1 + radical b.2
    let j := need r t * 4 + need s u
    let c := if n % 3 == 0 && n != 3 then
      (choices false false 3 n h).filter (fun a ↦ sig a == j)
      else table (decide (12 < n)) j
    c.all fun a ↦
      let i := 4 * f + 2 * digit a.1 + digit b.1 - (12 + 2 * digit a.2 + digit b.2)
      let k := 4 * g + 2 * radical a.1 + radical b.1 - (12 + 2 * radical a.2 + radical b.2)
      i == 0 || 8 ≤ i || k < 3 || 5 < k ||
        search (n + 2) i k ((r + digit a.1 + digit a.2 + 2 * t) / 4)
          ((s + radical a.1 + radical a.2 + 2 * u) / 4) (b :: a :: h) fuel

def start (a : Pair) : Bool :=
  let i := 4 + digit a.1 - digit a.2
  let k := 4 + radical a.1 - radical a.2
  let r := 6 + digit a.1 + digit a.2
  let s := 4 + radical a.1 + radical a.2
  i == 0 || 8 ≤ i || k < 3 || 5 < k || r % 2 != 0 || s % 2 != 0 ||
    search 3 i k (r / 2) (s / 2) [a] 11

/-- Conjugate each row independently at two. -/
def initial := [0, 1, 2, 3, 4, 5, 6, 12]

def checks (x : ℕ) := initial.all fun y ↦ (x == 12 && y == 12) || start (x, y)

set_option maxHeartbeats 500000 in
-- The kernel checks the eight possible initial phases against the paired search.
theorem exhaust {x : ℕ} (hx : x ∈ initial) : checks x = true := by
  simp only [initial, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end TDCSG.Continuation.RealThermal.Half.Twelfth
