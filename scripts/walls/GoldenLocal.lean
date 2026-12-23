/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Walls.GoldenLocalRadius
import TDCSG.Walls.PenroseDefect

open Set Metric TDCSG.Five TDCSG.Five.Label TDCSG.Five.GoldenPair
open TDCSG.Five.GoldenCorrelation TDCSG.Five.GoldenLocal

#print axioms same_patch_on_open
#print axioms window_collision
#print axioms side_collision
#print axioms visible_class
#print axioms internal_net
#print axioms internal_gap
#print axioms linear_radius

/-- An actual complete one-sided tiling in a fixed closed window exhibits collisions. -/
example (s : ℝ) :
    let W := closedBall (0 : ℂ) 20
    let Y := place 0 0 (goldenRoot 0 0) '' penroseSide 1
    ∃ x ∈ Y, ∃ y ∈ endpointWindow W \ Y,
      patch (endpointWindow W) s x = patch (endpointWindow W) s y := by
  have hd : proj (goldenRoot 0 0) ≠ 0 := norm_pos_iff.mp (by
    simpa [norm_proj_goldenRoot] using shortChord_pos)
  refine side_collision (isCompact_closedBall ..) ?_ Subset.rfl (map_zero _)
    (weight_goldenRoot 0 0) hd 1 ?_ s
  · rintro x ⟨i, a, ha, hp, hi⟩
    exact ⟨i, a, ha, hp, interior_subset hi⟩
  · obtain ⟨_, h⟩ := (commonWindow_side 1).differences one_mem_penroseSide_odd_sdiff_even.1
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, hi, _⟩ := h y hy
    let d := goldenRoot 0 0
    refine ⟨0, convolution d (a + basis 0), by simp [weight_convolution, d, weight_goldenRoot],
      ?_, mem_closedBall_zero_iff.mpr ?_⟩
    · simp only [place, endpointLabel, map_add, proj_convolution, ha, proj_basis, dir_zero,
        map_zero, d]
      ring
    · have hb : ‖internal a + internal (basis 0)‖ ≤ 5 :=
        (norm_add_le ..).trans (by simp [internal_basis]; linarith)
      have hl : longChord ≤ 2 := by nlinarith [longChord_sq, Real.goldenRatio_lt_two]
      simp only [endpointLabel, sub_self, zero_add, internal_add, internal_convolution, d]
      rw [← two_mul, norm_mul, Complex.norm_two, norm_mul, norm_internal_goldenRoot, pow_zero,
        mul_one]
      nlinarith [mul_le_mul hl hb (norm_nonneg _) (by norm_num)]

/-- The same disk exhibits the linear-radius converse on every crop. -/
example : ∃ C > (0 : ℝ), ∀ L : ℝ, 1 ≤ L → ∀ c : ℂ,
    let X := endpointWindow (closedBall (0 : ℂ) 20)
    InjOn (patch X (C * L)) (X ∩ closedBall c L) := by
  obtain ⟨C, hC, h⟩ := linear_radius (isCompact_closedBall (0 : ℂ) 20)
    (convex_closedBall ..) (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by norm_num)))
  refine ⟨C, hC, h _ ?_ Subset.rfl⟩
  rintro x ⟨i, a, ha, hp, hi⟩
  exact ⟨i, a, ha, hp, interior_subset hi⟩

namespace LocalCheck

open Cyc

deriving instance Hashable for Cyc

def origin : Cyc := ⟨0, 0, 0, 0⟩

/-- Twice the real part, in the basis 1, φ. -/
def re2 (q : Cyc) : Int × Int := (2 * q.c0 - q.c1, q.c1 - q.c2 - q.c3)

/-- In coordinates q = x/(1-ζ), the five classes are binary prefixes of ones. -/
def coarse (q : Cyc) : Nat :=
  let mask := (q.c0 % 2 + 2 * (q.c1 % 2) + 4 * (q.c2 % 2) + 8 * (q.c3 % 2)).toNat
  [0, 1, 3, 7, 15].idxOf mask

/-- Open decagon of circumradius 2φ, with a vertex on the positive real axis. -/
def inside (z : Cyc) : Bool := Id.run do
  let mut w := z - z.mulZetaInv.mulZetaInv
  for _ in [:5] do
    let (a, b) := re2 w
    if nonnegCheck (a-2) (b-6) || nonnegCheck (-a-2) (-b-6) then return false
    w := w.mulZetaInv
  return true

/-- Test a small or large signed pentagon at z/2 with an infinitesimal positive real shift. -/
def pentagonTest (z : Cyc) (sign : Int) (large : Bool) : Bool := Id.run do
  let mut w := z
  for j in [:5] do
    let (a, b) := re2 w
    let A := sign * a + if large then 2 else 0
    let B := sign * b + 2
    if A == 0 && B == 0 then
      if (j == 2 || j == 3) == (sign > 0) then return false
    else if !nonnegCheck A B then return false
    w := w.mulZetaInv
  return true

/-- The selected vertex label and the small-pentagon decision at a site in class one. -/
def decisions (q z : Cyc) : Bool × Bool :=
  let residue := ((q.c0 + q.c1 + q.c2 + q.c3 + 1) / 2) % 5
  let selected := residue != 0 &&
    pentagonTest z (if residue == 1 || residue == 3 then 1 else -1)
      (residue == 2 || residue == 3)
  (selected, pentagonTest z 1 false || pentagonTest z (-1) false)

/-- Enumerate possible coefficients in q = u + ζv, jointly with their conjugates. -/
def coefficients (L : Nat) : Array (Cyc × Cyc) := Id.run do
  let mut out := #[]
  let B := L / 2 + 3
  for i in [:2*B+1] do
    let b := (i : Int) - B
    for j in [:2*L+19] do
      let a := (j : Int) - L - 9
      if nonnegCheck (6-a-b) b && nonnegCheck (6+a+b) (-b) then
        out := out.push (linePt right a b, linePt right (a+b) (-b))
  return out

/-- Lexicographic coefficient order is invariant under common translation. -/
def crop (L : Nat) : Array (Cyc × Cyc) := Id.run do
  let cs := coefficients L
  let mut out := #[]
  for (u, u') in cs do
    for (v, v') in cs do
      let q := u + v.mulZeta
      if coarse q < 5 && memCheckAt (L*L : Int) 0 origin q then
        let z := u' + v'.mulZeta.mulZeta
        if inside z then out := out.push (q, z)
  return out

/-- Count the errors of the area-optimal internal decision and of the best patch lookup. -/
def census (L s : Nat) : IO Unit := do
  let xs := crop L
  let outer := if s == 0 then #[] else crop (L+s)
  let mut counts : Std.HashMap (Array Cyc) (Nat × Nat) := {}
  let mut targets := 0
  let mut errors := 0
  for (q, z) in xs do
    if coarse q != 1 then continue
    let (yes, pred) := decisions q z
    if yes then targets := targets + 1
    if yes != pred then errors := errors + 1
    let mut key := #[]
    for (w, _) in outer do
      if memCheckAt (s*s : Int) 0 q w then key := key.push (w-q)
    let (a, b) := counts.getD key (0, 0)
    counts := counts.insert key (if yes then (a+1, b) else (a, b+1))
  let best := counts.fold (fun acc _ p ↦ acc + min p.1 p.2) 0
  IO.println s!"{L} {s} {xs.size} {targets} {errors} {counts.size} {best}"

/-- Replay every active letter from zero at radius 25/8 in the q coordinate.
Compare the sixth golden zoom with the open limiting window. -/
def replay (L : Nat) : IO Unit := do
  let model := Std.HashSet.ofList ((crop L).toList.map Prod.fst)
  let mut seen : Std.HashSet Cyc := {origin}
  let mut layer := #[origin]
  let mut total := 1
  let mut common := 1
  for n in [1:70] do
    let mut next := #[]
    for q in layer do
      for c in [left, right] do
        if memCheckAt 625 0 origin ((8 : Int) • (q - q.mulZeta - c)) then
          for w in [q.mulZeta + c, (q-c).mulZetaInv] do
            if seen.contains w then continue
            seen := seen.insert w
            next := next.push w
            let site := linePt w 5 8
            if memCheckAt (L*L : Int) 0 origin site then
              total := total + 1
              if model.contains site then common := common + 1
    layer := next
    if n >= 67 then IO.println s!"depth {n} {seen.size} {total} {common} {model.size}"

end LocalCheck

def main : IO Unit := do
  for s in [0, 1, 2] do LocalCheck.census 8 s
  for L in [16, 32, 64] do LocalCheck.census L 0
  LocalCheck.replay 8
