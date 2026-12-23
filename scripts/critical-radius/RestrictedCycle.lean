/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.RestrictedCycleSeven
import TDCSG.CriticalRadius.RestrictedCycleTranscript

/-!
# Restricted boundary and mixed transcript checks

Run `lake env lean --run scripts/critical-radius/RestrictedCycle.lean` from the repository root.
Read the existing octal certificate and check the actual chronological directions.
-/

open TDCSG TDCSG.CriticalRadius TDCSG.CriticalRadius.RestrictedCycle
open TDCSG.Supercritical Complex Metric Set

namespace RestrictedCycleChecks

example : criticalRadius 7 < 1.623576155885 :=
  criticalRadius_le_restricted.trans_lt (by norm_num)

example : (orbit 7 7 1.6235761558844 1.6235761558844 0).Infinite := infinite_zero_seven

example (B : Set ℂ) (h : Transcripts 5 10 B) (p : ℂ) : ¬ B ⊆ closedBall p 1 := by
  have had : Admissible 5 10 := by unfold Admissible; decide
  exact fun hs ↦ (one_lt_firstRadius had).not_ge (h.first_le had hs)

example (p : ℂ) : ¬ Matches {0, 1} {p} 0 := by
  intro h
  obtain ⟨q, hq⟩ := h.enclose (r := 0) (p := p) (by simp)
  simp at hq
  exact zero_ne_one (hq.1.trans hq.2.symm)

-- Two successors of weight one quarter, independently varied at an exposed endpoint.
private noncomputable def sites (i : Bool) : Set ℂ :=
  if i then {0, 1 / 4, 1 / 2} else {0, 1}

private theorem terminal (K : IntermediateField ℚ ℂ) (i : Bool) (x : ℂ) (hx : x ∈ K) :
    ∃ (d : ℕ) (J : Fin d → Bool) (a : ℂ) (b : Fin d → ℝ) (y : Fin d → ℂ),
      a ∈ K ∧ (∀ j, (b j : ℂ) ∈ K ∧ 0 < b j ∧ y j ∈ sites (J j)) ∧
      (∑ j, b j) < 1 ∧ x = a + ∑ j, b j • y j ∧
      ∀ j, ∀ z ∈ sites (J j), x + b j • (z - y j) ∈ sites i := by
  exact ⟨0, Fin.elim0, x, Fin.elim0, Fin.elim0, by simp [hx]⟩

example (K : IntermediateField ℚ ℂ) : Cover K sites := by
  intro i v x hx
  have hm := hx.1
  cases i with
  | false =>
    apply terminal
    simp [sites] at hm
    rcases hm with rfl | rfl <;> simp
  | true =>
    simp [sites] at hm
    rcases hm with rfl | rfl | rfl
    · refine ⟨2, fun _ ↦ false, 0, fun _ ↦ 1 / 4, fun _ ↦ 0, K.zero_mem, ?_, ?_, ?_, ?_⟩
      · intro j
        exact ⟨by push_cast; exact K.div_mem K.one_mem (natCast_mem _ 4), by norm_num,
          by simp [sites]⟩
      · norm_num [Fin.sum_univ_two]
      · simp
      · intro j z hz
        simp [sites] at hz
        rcases hz with rfl | rfl <;> norm_num [sites, real_smul]
    · exact terminal K _ _ (K.inv_mem (natCast_mem _ 4))
    · exact terminal K _ _ (K.inv_mem (natCast_mem _ 2))

#print axioms Walk.append
#print axioms Walk.reverse
#print axioms Walk.rotate
#print axioms Walk.shift
#print axioms exists_replacements
#print axioms Replaces.walk
#print axioms replacements_seven
#print axioms chart_half
#print axioms chart_twice
#print axioms infinite_zero_seven
#print axioms criticalRadius_le_restricted
#print axioms Cover.mem_of_exposes
#print axioms Cover.mem_of_contact
#print axioms Cover.disk
#print axioms first_le_of_frames
#print axioms Cover.first
#print axioms algebraic_first
#print axioms Matches.enclose
#print axioms Matches.threshold_le
#print axioms Transcripts.first_le
#print axioms transcripts_of_frames
#print axioms Cover.first_of_transcripts

private def hex (s : String) : Nat :=
  (s.toList.drop 2).foldl (fun a c ↦ a * 16 + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0

private def decode (s : String) : Array ℕ := Id.run do
  let mut w := #[]
  for t in (s.splitOn ".block ").drop 1 do
    let n := ((t.splitOn " ")[0]!).toNat!
    let v := (((t.splitOn "(pack [")[1]!).splitOn "]")[0]!
    let code := (v.splitOn ",").foldr (fun u a ↦ hex u.trimAscii.toString + (a <<< 256)) 0
    for i in [:n] do
      w := w.push ((code >>> (3 * i)) % 8)
  return w

private def row (w : Array ℕ) (i : ℕ) : Array ℤ := Id.run do
  let mut a := (Array.replicate 7 (0 : ℤ)).set! i 1
  for j in [:w.size] do
    let k := w[j]!
    a := a.set! k (a[k]! + if j % 2 == 0 then -2 else 2)
  return a

private def factor : Array ℤ := #[0, 1097, -1829, 2133, -2133, 1829, -1097]

private def indices := (List.range 7).toArray

-- Coefficients of the multiplier times its conjugate in the cyclic group ring.
private def squareRow : Array ℤ := indices.map fun i ↦
  (indices.map fun j ↦ factor[j]! * factor[(j + 7 - i) % 7]!).toList.sum

private def pairBound (i : ℕ) : ℕ :=
  (indices.map fun j ↦ (squareRow[j]! - squareRow[(j + 7 - i) % 7]!).natAbs).toList.sum

#guard factor.toList.sum == 0
#guard squareRow == #[18196678, -16365029, 11278907, -4012217, -4012217, 11278907, -16365029]
#guard indices.map pairBound ==
  #[0, 154993534, 69123414, 124411286, 124411286, 69123414, 154993534]

/-- Check the first bridge and the lengths of all seven chronological replacements. -/
def replay : IO Unit := do
  let data ← IO.FS.readFile "TDCSG/CriticalRadius/SevenClosePair.lean"
  let parts := data.splitOn "private noncomputable opaque "
  let w := decode parts[1]!
  let v := decode parts[2]!
  unless w.size == 58470 && v.size == 59472 do throw <| IO.userError "length"
  let p := row w 6
  let q := row v 1
  let d := p.zipWith (· - ·) q
  unless d == #[-2194, 1829, -1036, 304, 304, -1036, 1829] do
    throw <| IO.userError "signed coefficients"
  let gap := indices.map fun j ↦ factor[(j + 6) % 7]! - factor[(j + 1) % 7]!
  unless gap == d && gap != (row (w.set! 0 1) 6).zipWith (· - ·) q do
    throw <| IO.userError "gap factorization"
  let bridge := (w ++ v.reverse).map fun i ↦ (1 + i) % 7
  unless bridge.extract 0 2 == #[1, 2] && bridge.back! == 2 do throw <| IO.userError "endpoints"
  unless (List.range 7).all (fun i ↦ (bridge.extract 2 (bridge.size - 1)).contains i) do
    throw <| IO.userError "interior"
  let lengths := (List.range 7).map fun i ↦ 2 * (3 * i + 7) * bridge.size + 1
  unless lengths == [1651189, 2358841, 3066493, 3774145, 4481797, 5189449, 5897101] do
    throw <| IO.userError "replacement sizes"
  unless (List.range 7).all (fun i ↦ (2 * (3 * i + 7) + i) % 7 == 0) do
    throw <| IO.userError "reversed direction"
  IO.println s!"Twice the endpoint gap has coefficients {d}"
  IO.println s!"First bridge has {bridge.size} switches and starts {bridge.extract 0 8}"
  IO.println s!"Odd palindromes have lengths {lengths}"
  IO.println s!"Even pair length bounds by index difference {indices.map pairBound}"

end RestrictedCycleChecks

def main : IO Unit := RestrictedCycleChecks.replay
