/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
import TDCSG.CriticalRadius.ReturnGapSeven
import TDCSG.CriticalRadius.ActiveTripleSeven

/-!
# Downstream checks and bridge replay

Run `lake env lean --run scripts/critical-radius/ReturnGap.lean`.
-/

open Complex Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Supercritical
open TDCSG.CriticalRadius.ProjectionHeight TDCSG.CriticalRadius.ActiveTriple
open TDCSG.CriticalRadius.ReducedPair TDCSG.CriticalRadius.ReturnGapSeven

namespace ReturnGapChecks

private theorem mixed : Admissible 7 14 := by unfold Admissible; decide

example {p : ℂ} (a : ActiveFrameRay 7 14 p (firstRadius 7 14)) {s k L : ℕ}
    (hobs : 14 * a.observedWords (k + 1) s L ≤ L) :
    1 ≤ (firstRadius 7 14 ^ 2 - threshold 7 14 k ^ 2) * (L : ℝ) ^ 4 := by
  have ht : 2 * ((Nat.lcm 7 14).totient / 2 - 1) = 4 := by decide
  simpa only [ht] using a.one_le_mul_lag_pow_of_observedWords mixed hobs

example {p : ℂ} (a : ActiveFrameRay 7 14 p (firstRadius 7 14)) (k : ℕ) :
    1 ≤ (firstRadius 7 14 ^ 2 - threshold 7 14 k ^ 2) * (14 * ((a.centerWords (k + 1)).card : ℝ)) ^ 4 := by
  have ht : 2 * ((Nat.lcm 7 14).totient / 2 - 1) = 4 := by decide
  have hN : Nat.lcm 7 14 = 14 := by decide
  have hg := a.one_le_mul_card_centerWords_pow mixed k
  rw [ht, hN] at hg
  exact hg

example (k : ℕ) : threshold 7 14 k < firstRadius 7 14 := by
  obtain ⟨_, ⟨a⟩⟩ := exists_activeFrameRay_firstRadius mixed
  exact a.threshold_lt_radius_of_return mixed k

-- A turn can change the frame while fixing the physical seed.
example : ∃ f g : ℂ × ℂ, Path 7 14 {leftCenter} 0 f ∧ Path 7 14 {leftCenter} 1 g ∧
    f ≠ g ∧ f.1 * leftCenter + f.2 = g.1 * leftCenter + g.2 := by
  let q := Letter.factor 7 .a
  have hq : q ≠ 1 := (isPrimitiveRoot_factor (n := 7) (by decide)).ne_one (by decide)
  have hzero : (leftCenter - 0) / (1 : ℂ) ∈ ({leftCenter} : Set ℂ) := by simp
  refine ⟨(1, 0), (q, leftCenter - q * leftCenter), .one, ?_, ?_, ?_⟩
  · simpa only [q, mul_one, zero_sub, mul_neg, ← sub_eq_add_neg] using
      (Path.one (m := 7) (n := 14) (A := {leftCenter})).step (j := 7)
        (Or.inl ⟨rfl, rfl⟩) hzero
  · exact fun h ↦ hq (congrArg Prod.fst h).symm
  · dsimp only
    ring

example {p : ℂ} {R r : ℝ} (a : ActiveFrameRay 7 14 p R) (u : Fin 3 → Fin 53)
    (hR : R ≤ 203 / 125) (hr : 0 ≤ r) (hu : (a.frame 0).1 = (a.frame 53).1)
    (hw : a.centerWord 53 0 = a.centerWord 53 53)
    (hd : (a.test 53 - a.test 0) / 2 = bridgeReturn)
    (hs : Supports (fun j ↦ a.test (u j)) r) : r < 39 / 25 := by
  exact radius_lt_of_bridgeReturn a u hR hr hu hw (congrArg norm hd)
    (by simpa only [Nat.zero_add] using hs)

example {p : ℂ} (a : ActiveFrameRay 7 14 p (firstRadius 7 14))
    {x : Triple} {s : ℕ → ℕ} (hx : Along a s x) (S : Bool → Set Triple)
    (hc : IsCompact (S true)) (hd : Discounts (cyclotomicField 14) S)
    (hs : Fits (S true) (firstRadius 7 14)) (f : ℂ ≃ᵢ ℂ) (hf : f ∘ x ∈ S true) :
    IsAlgebraic ℚ (firstRadius 7 14) :=
  (hx.field mixed hd hc hs f hf).2.2

example {M : Set Triple} (hr : Registered 7 7 M) :
    ¬ Fits M (firstRadius 182 189) := no_fit_of_seven (by decide) (by decide) hr

#print axioms ActiveFrameRay.cyclotomicSize_half_test_sub
#print axioms ActiveFrameRay.one_le_mul_switchCount_pow_of_return
#print axioms ActiveFrameRay.support_sq_add_return_sq_le
#print axioms ActiveFrameRay.exists_return_of_observedWords
#print axioms ActiveFrameRay.one_le_mul_lag_pow_of_observedWords
#print axioms ActiveFrameRay.one_le_mul_card_centerWords_pow
#print axioms ActiveFrameRay.threshold_lt_radius_of_return
#print axioms ActiveFrameRay.exists_closed_cover_centerWords
#print axioms word_bridge_return
#print axioms bridgeReturn_norm_lower
#print axioms radius_lt_of_bridgeReturn
#print axioms firstRadius_mixed_le_restricted
#print axioms no_seven_limit_in_bridge_window

private def readBridgePrefix : IO (Array ℕ) := do
  let data ← IO.FS.readFile "TDCSG/CriticalRadius/SevenClosePair.lean"
  let p := (data.splitOn "private noncomputable opaque ")[1]!
  let firstBlock := (p.splitOn ".block ")[1]!
  let firstLimb := ((((firstBlock.splitOn "(pack [")[1]!).splitOn ",")[0]!).trimAscii.toString
  let packed := (firstLimb.toList.drop 2).foldl
    (fun acc c ↦ acc * 16 + c.toNat - (if c.isDigit then 48 else 87)) 0
  return (List.range 80).toArray.map fun j ↦ ((packed >>> (3 * j)) % 8 + 1) % 7

private def turnCount (i prev next : ℕ) : ℕ :=
  ((next + 7 - prev) % 7) * (if i % 2 == 0 then 1 else 2)

-- The incoming slope at cut i is the inverse seventh root for digit i - 1.
-- Each right turn at order fourteen advances by half a seventh-root step.
private def lifted (digits : Array ℕ) (start : ℕ) : Array Bool := Id.run do
  let mut word := #[]
  for i in [start:digits.size] do
    for _ in [:turnCount i digits[i-1]! digits[i]!] do
      word := word.push (i % 2 == 1)
  return word

private def agreement (u v : Array Bool) : ℕ := Id.run do
  for i in [:min u.size v.size] do
    if u[i]! != v[i]! then return i
  return min u.size v.size

private def approximateHalfReturn (digits : Array ℕ) (embedding : ℕ) : Float := Id.run do
  let mut re := 0.0
  let mut im := 0.0
  for i in [:digits.size] do
    let t := 6.283185307179586 * (embedding * digits[i]!).toFloat / 7
    let s := if i % 2 == 0 then -1.0 else 1.0
    re := re + s * Float.cos t
    im := im + s * Float.sin t
  return Float.sqrt (re * re + im * im)

def replay : IO Unit := do
  let digits ← readBridgePrefix
  unless digits.extract 0 13 == #[1, 2, 3, 2, 1, 0, 6, 5, 4, 3, 1, 0, 6] do
    throw <| IO.userError "Unexpected bridge prefix"
  let shortReturn := digits.extract 5 11
  let lag := (List.range 6).foldl (fun len i ↦ len + turnCount (5 + i) digits[4+i]! digits[5+i]!) 0
  let repeated := agreement (lifted digits 5) (lifted digits 11)
  unless lag == 53 && repeated == 53 && digits[4]! == digits[10]! do
    throw <| IO.userError "The mixed lift did not reproduce the same-slope return"
  IO.println s!"Folded cuts 5 and 11 share their slope. Mixed elementary lag {lag}, common prefix {repeated}"
  IO.println s!"Approximate half-return moduli at the three embedding pairs {(#[1, 2, 3]).map (approximateHalfReturn shortReturn)}"

end ReturnGapChecks

def main : IO Unit := ReturnGapChecks.replay
