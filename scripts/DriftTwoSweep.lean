/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Smoothing.DetunedLossGrid
import Std.Data.TreeSet

/-!
# Exact rational census for unlocated deletions

Run with an optional maximum scheduled length. The executable enumerates
all intervals between coincidences of the labelled phase edges.
-/

open TDCSG.Smoothing.DetunedLoss (phases row)

private def probes (L : ℕ) : List ℚ :=
  let cuts := [4, 8].flatMap fun p : ℕ ↦
    ((List.range L).drop 1).flatMap fun n ↦
      (List.range (L + 1)).flatMap fun k ↦
        [-9 / 25, 0, 9 / 25].map fun e : ℚ ↦ 8 * (p * (k + e) / n - 1)
  let endpoints := (-1 / 10) :: (1 / 10) :: cuts.filter (fun d ↦ |d| ≤ 1 / 10)
  let breaks := (endpoints.mergeSort (· ≤ ·)).eraseDups
  breaks ++ (breaks.zip (breaks.drop 1)).map (fun (a, b) ↦ (a + b) / 2)

private def intact (L p : ℕ) (δ : ℚ) : Std.TreeSet ℕ := Id.run do
  let rate := 25 * (1 + δ / 8)
  let a := rate.num.toNat
  let b := rate.den
  let mut words := ∅
  for u in phases p b a L do
    let mut word := 0
    for i in [:L] do
      word := word + ((row p b a u i).toNat <<< i)
    words := words.insert word
  return words

private def deletes (L : ℕ) (words : Std.TreeSet ℕ) : Std.TreeSet ℕ := Id.run do
  let mut survivors := ∅
  for w in words do
    for i in [:L] do
      let low := w % (1 <<< i)
      let high := (w >>> (i + 1)) <<< i
      survivors := survivors.insert (low + high)
  return survivors

private def clock (L p : ℕ) (δ : ℚ) : List ℕ × List ℕ × List ℕ :=
  let w₀ := intact L p δ
  let w₁ := deletes L w₀
  let w₂ := deletes (L - 1) w₁
  (w₀.toList, w₁.toList, w₂.toList)

private def counts (L : ℕ) : ℕ × ℕ × ℕ := Id.run do
  let ds := probes L
  let mut words₀ := []
  let mut words₁ := []
  let mut words₂ := []
  for δ in ds do
    let (short₀, short₁, short₂) := clock L 4 δ
    let (long₀, long₁, long₂) := clock L 8 δ
    words₀ := (short₀, long₀) :: words₀
    words₁ := (short₁, long₁) :: words₁
    words₂ := (short₂, long₂) :: words₂
  return (words₀.eraseDups.length, words₁.eraseDups.length, words₂.eraseDups.length)

def main (args : List String) : IO Unit := do
  let limit := (args.head?.bind String.toNat?).getD 42
  let mut oneMergers := []
  let mut twoMergers := []
  for L in [2:limit + 1] do
    let (n₀, n₁, n₂) := counts L
    if n₁ < n₀ then oneMergers := L :: oneMergers
    if n₂ < n₀ then twoMergers := L :: twoMergers
    IO.println s!"{L}: {n₀}, {n₁}, {n₂}"
    if L == 40 && (n₀, n₁, n₂) != (13, 13, 13) then
      throw (IO.userError "unexpected 40-tick census")
    if L == 42 && (n₀, n₁, n₂) != (14, 14, 14) then
      throw (IO.userError "unexpected 42-tick census")
  let throughTestedLengths := (· ≤ min limit 64)
  if 40 ≤ limit &&
      (oneMergers.reverse.filter throughTestedLengths != [5] ||
        twoMergers.reverse.filter throughTestedLengths != [5, 6, 7]) then
    throw (IO.userError "unexpected merger lengths in the tested range")
  IO.println s!"one-deletion merging lengths: {oneMergers.reverse}"
  IO.println s!"two-deletion merging lengths: {twoMergers.reverse}"
