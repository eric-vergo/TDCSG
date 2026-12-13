/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Five.Chord
public import TDCSG.CriticalRadius.Five.Labels

/-!
# Fivefold orbit vertices and the centre graph

For every radius at least `√(79 - 46φ) < √(3 + φ)`, certify patches of both rhomb shapes with all vertices
in the physical orbit of zero. The side vectors are `2 (φ - 1)^k E exp(i π j / 5)`.
The certificates check each intermediate disk membership. Separately, in the two-layer graph of
pulled-back centres, every closed walk of four edges repeats opposite vertices.
-/

@[expose] public section

open Complex
open scoped Real goldenRatio

namespace TDCSG.Five

open Label

private theorem edge_weights {r : ℝ} {x : ℂ} {a b : Label} (h : CenterEdge r x a b) :
    weight a = 0 ∧ weight b = 1 := by
  obtain ⟨ha, ⟨j, rfl⟩, -⟩ := h
  exact ⟨ha, by simp [ha]⟩

private theorem edge_rectangle {r : ℝ} {x : ℂ} {a b c d : Label}
    (hab : CenterEdge r x a b) (hcb : CenterEdge r x c b)
    (hcd : CenterEdge r x c d) (had : CenterEdge r x a d) : a = c ∨ b = d := by
  obtain ⟨i, hi⟩ := hab.2.1
  obtain ⟨j, hj⟩ := hcb.2.1
  obtain ⟨k, hk⟩ := hcd.2.1
  obtain ⟨l, hl⟩ := had.2.1
  by_cases hij : i = j
  · subst j
    exact .inl (add_right_cancel (hi.symm.trans hj))
  by_cases hil : i = l
  · subst l
    exact .inr (hi.trans hl.symm)
  replace hi := congrFun hi i
  replace hj := congrFun hj i
  replace hk := congrFun hk i
  replace hl := congrFun hl i
  simp [basis_apply, hij, hil] at hi hj hk hl
  split at hk <;> omega

/-- A four-edge closed walk in the centre graph always has a repeated opposite vertex. -/
theorem centerGraph_no_four_cycle {r : ℝ} {x : ℂ} {a b c d : Label}
    (hab : (centerGraph r x).Adj a b) (hbc : (centerGraph r x).Adj b c)
    (hcd : (centerGraph r x).Adj c d) (hda : (centerGraph r x).Adj d a) :
    a = c ∨ b = d := by
  rw [centerGraph_adj] at hab hbc hcd hda
  rcases hab with h | h <;> rcases hbc with i | i <;> rcases hcd with j | j <;>
    rcases hda with k | k <;>
    first
    | exact edge_rectangle h i j k
    | exact (edge_rectangle i j k h).imp_right Eq.symm |>.symm
    | have := edge_weights h
      have := edge_weights i
      have := edge_weights j
      have := edge_weights k
      omega

namespace Rhomb

open Cyc

/-- Counterclockwise step between consecutive oriented edge directions. -/
noncomputable def turn : ℂ := -zeta ^ 3

theorem turn_eq_exp : turn = exp (π * I / 5) := by
  rw [turn, zeta, ← Complex.exp_nat_mul, show (3 : ℕ) * (2 * π * I / 5) =
    π * I + π * I / 5 by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- The side vector in direction `i` at scale `k`. -/
noncomputable def side (k i : ℕ) : ℂ :=
  2 * ((φ : ℂ) - 1) ^ k * embed pointE * turn ^ i

theorem side_add (k i j : ℕ) : side k (i + j) = side k i * exp (π * I / 5) ^ j := by
  rw [side, side, pow_add, turn_eq_exp, ← mul_assoc]

theorem norm_side (k i : ℕ) : ‖side k i‖ = 2 * (φ - 1) ^ k * ‖embed pointE‖ := by
  have ht : ‖turn‖ = 1 := by simp [turn, norm_pow, norm_zeta]
  rw [side, norm_mul, norm_pow, ht, one_pow, mul_one, norm_mul, norm_mul, norm_pow,
    Complex.norm_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio)]

theorem side_ne_zero (k i : ℕ) : side k i ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_side]
  have := sub_pos.mpr Real.one_lt_goldenRatio
  have := norm_pos_iff.mpr embed_pointE_ne_zero
  positivity

/-- A vertex has a physical word from zero with every letter inside the acting disk. -/
def Hit (r : ℝ) (z : ℂ) : Prop :=
  ∃ w : List Letter, WordValid 5 r w 0 0 ∧ applyWord 5 r w 0 = z

theorem Hit.mem_orbit {r : ℝ} {z : ℂ} (hz : Hit r z) : z ∈ orbit 5 5 r r 0 := by
  obtain ⟨w, -, rfl⟩ := hz
  exact applyWord_mem_orbit w (mem_orbit_self ..)

/-- Each pair gives a parallelogram with adjacent rays `i`, `j` from `c`. -/
def Patch (r : ℝ) (k : ℕ) (c : ℂ) (pairs : List (ℕ × ℕ)) : Prop :=
  Hit r c ∧ ∀ p ∈ pairs, Hit r (c + side k p.1) ∧ Hit r (c + side k p.2) ∧
    Hit r (c + side k p.1 + side k p.2)

private def shrink : ℕ → Cyc
  | 0 => (2 : ℤ) • pointE
  | k + 1 => mulPhi (shrink k) - shrink k

private def ray (k : ℕ) : ℕ → Cyc
  | 0 => shrink k
  | i + 1 => (-1 : ℤ) • mulZeta (mulZeta (mulZeta (ray k i)))

private theorem embed_ray (k i : ℕ) : embed (ray k i) = side k i := by
  induction i with
  | zero =>
    simp only [ray, side, pow_zero, mul_one]
    induction k with
    | zero => simp [shrink]
    | succ k ih => rw [shrink, embed_sub, embed_mulPhi, ih, pow_succ]; ring
  | succ i ih =>
    simp only [ray, embed_smul, embed_mulZeta, ih, side, turn, pow_succ]
    push_cast
    ring

private def origin : Cyc := ⟨0, 0, 0, 0⟩

/-- All six certificates work strictly below the critical radius. -/
theorem patch_radius_lt : √(79 - 46 * φ) < √(3 + φ) := by
  have h := nonneg_of_nonnegCheck (a := -7601) (b := 4700) (by decide)
  push_cast at h
  have hp := nonneg_of_nonnegCheck (a := 79) (b := -46) (by decide)
  push_cast at hp
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

private def model : Model := ⟨79, -46, mulZetaInv, mulZeta⟩

private theorem model_sound : model.IsSound 5 :=
  ⟨pentagon_isSound.embed_rot, pentagon_isSound.embed_rotInv⟩

private def check (v : Cyc) (w : List Letter) : Bool :=
  model.valid w origin origin && decide (model.run w origin = v)

private theorem hit_of_check {r : ℝ} (hr : √(79 - 46 * φ) ≤ r) {v : Cyc} {w : List Letter}
    (h : check v w = true) : Hit r (embed v) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hv := model_sound.wordValid_of_valid h.1 (r := r) (by simpa [model, sub_eq_add_neg] using hr)
  have ho : embed origin = 0 := by simp [origin, embed]
  have he := applyWord_segment hv (s := 0) (by simp)
  rw [← model_sound.embed_run, h.2] at he
  rw [ho] at hv
  exact ⟨w, hv, by simpa [ho] using he⟩

private abbrev Row := (ℕ × ℕ) × List Letter × List Letter × List Letter

private def verify (k : ℕ) (c : Cyc) (rows : List Row) : Bool :=
  rows.all fun ⟨(i, j), u, v, w⟩ =>
    check (c + ray k i) u && check (c + ray k j) v && check (c + ray k i + ray k j) w

private theorem patch_of_verify {r : ℝ} (hr : √(79 - 46 * φ) ≤ r) {k : ℕ} {c : Cyc}
    (wc : List Letter) (rows : List Row) (hc : check c wc = true)
    (h : verify k c rows = true) : Patch r k (embed c) (rows.map Prod.fst) := by
  refine ⟨hit_of_check hr hc, fun p hp => ?_⟩
  obtain ⟨⟨⟨i, j⟩, u, v, w⟩, hm, rfl⟩ := List.mem_map.mp hp
  have ha := List.all_eq_true.mp h _ hm
  simp only [Bool.and_eq_true] at ha
  simpa only [embed_add, embed_ray] using
    And.intro (hit_of_check hr ha.1.1) (And.intro (hit_of_check hr ha.1.2) (hit_of_check hr ha.2))

local notation "a" => Letter.a
local notation "b" => Letter.b
local notation "A" => Letter.aInv
local notation "B" => Letter.bInv

private def unmatchedRows : List Row := [
  ((4, 5), [B, A, B, A, A],
    [b, a, b, a, a],
    [b, a, b, A, B, A, B, A, B, A, b, A, A]),
  ((5, 8), [b, a, b, a, a],
    [b, a, b, A, B, A, B, A, B, A, B],
    [b, a, b, A, B, A, B, a]),
  ((8, 1), [b, a, b, A, B, A, B, A, B, A, B],
    [B, A, B, a, b, a, b, a, b, a, b],
    [b, a, b, A, B, A, B, A, B, A, A, B, A, b, b]),
  ((1, 4), [B, A, B, a, b, a, b, a, b, a, b],
    [B, A, B, A, A],
    [B, A, B, a, b, a, b, A])]

private def fourRows : List Row := [
  ((0, 2), [a, b, a, b, b],
    [A, B, A, B, A],
    [A, b]),
  ((2, 4), [A, B, A, B, A],
    [B, A, B, A, A],
    [b, A]),
  ((4, 6), [B, A, B, A, A],
    [A, B, A, b, a, b, a, b, a, b, a],
    [a, b, A, A]),
  ((6, 0), [A, B, A, b, a, b, a, b, a, b, a],
    [a, b, a, b, b],
    [a, b, a, B, A, B, A, B, A, B, B])]

/-- Physical witnesses for the fan with ray indices 0, 2, 4, 6 at scale 1. -/
theorem four_patch {r : ℝ} (hr : √(79 - 46 * φ) ≤ r) :
    Patch r 1 0 [(0, 2), (2, 4), (4, 6), (6, 0)] := by
  rw [← show embed ⟨0, 0, 0, 0⟩ = 0 by simp [embed]]
  exact patch_of_verify (k := 1) hr []
    fourRows (by decide) (by decide)

private def alternateRows : List Row := [
  ((0, 2), [a, b, a, b, b],
    [A, B, A, B, A],
    [A, b]),
  ((2, 4), [A, B, A, B, A],
    [B, A, B, A, A],
    [b, A]),
  ((4, 8), [B, A, B, A, A],
    [b, a, b, A, B, A, B, A, B, A, B],
    [B, A, B, a, b, a, b, a, b, a, a]),
  ((8, 0), [b, a, b, A, B, A, B, A, B, A, B],
    [a, b, a, b, b],
    [B, A, b, b])]

/-- Physical witnesses for the fan with ray indices 0, 2, 4, 8 at scale 1. -/
theorem alternate_patch {r : ℝ} (hr : √(79 - 46 * φ) ≤ r) :
    Patch r 1 0 [(0, 2), (2, 4), (4, 8), (8, 0)] := by
  rw [← show embed ⟨0, 0, 0, 0⟩ = 0 by simp [embed]]
  exact patch_of_verify (k := 1) hr []
    alternateRows (by decide) (by decide)

private def obtuseRows : List Row := [
  ((0, 3), [a, b, a, b, b],
    [a, b, a, B, A, B, A, B, A, B, A],
    [a, b, a, B, A, B, A, b]),
  ((3, 6), [a, b, a, B, A, B, A, B, A, B, A],
    [A, B, A, b, a, b, a, b, a, b, a],
    [a, b, a, B, A, B, A, B, A, B, B, A, B, a, a]),
  ((6, 0), [A, B, A, b, a, b, a, b, a, b, a],
    [a, b, a, b, b],
    [a, b, a, B, A, B, A, B, A, B, B])]

/-- Physical witnesses for the fan with ray indices 0, 3, 6 at scale 1. -/
theorem obtuse_patch {r : ℝ} (hr : √(79 - 46 * φ) ≤ r) :
    Patch r 1 0 [(0, 3), (3, 6), (6, 0)] := by
  rw [← show embed ⟨0, 0, 0, 0⟩ = 0 by simp [embed]]
  exact patch_of_verify (k := 1) hr []
    obtuseRows (by decide) (by decide)

private def secondRows : List Row := [
  ((2, 6), [B, A, B, A, b],
    [A, B, A],
    [b, a, b, A, B, A, B, A, B, A, b]),
  ((6, 9), [A, B, A],
    [b, b],
    [b, a, b, A, B, A, b, b]),
  ((9, 2), [b, b],
    [B, A, B, A, b],
    [B, A, B, a, b, a, b, a, b, a, a, b, b])]

/-- Physical witnesses for the fan with ray indices 2, 6, 9 at scale 2. -/
theorem second_patch {r : ℝ} (hr : √(79 - 46 * φ) ≤ r) :
    Patch r 2 (embed ⟨7, 4, 2, 7⟩) [(2, 6), (6, 9), (9, 2)] := by
  exact patch_of_verify (k := 2) hr [a, b, a, B, A, B, A, B, A]
    secondRows (by decide) (by decide)

private def thirdRows : List Row := [
  ((2, 4), [A, B, A, b, a, b],
    [B, A, B, a, b, a, b, b, a, b, a, a, b, a, b, b, a, b, A, A],
    [B, A, B, A, A]),
  ((4, 8), [B, A, B, a, b, a, b, b, a, b, a, a, b, a, b, b, a, b, A, A],
    [B, A, B, a, b, a, b, a, b, a, a],
    [B, A, B, a, b, a, b, b, a, b, a, B, A, B, B, A, B, a]),
  ((8, 2), [B, A, B, a, b, a, b, a, b, a, a],
    [A, B, A, b, a, b],
    [b, a, b, A, B, A, B, B, A, B, A])]

/-- Physical witnesses for the fan with ray indices 2, 4, 8 at scale 3. -/
theorem third_patch {r : ℝ} (hr : √(79 - 46 * φ) ≤ r) :
    Patch r 3 (embed ⟨2, -4, 4, -2⟩) [(2, 4), (4, 8), (8, 2)] := by
  exact patch_of_verify (k := 3) hr [a, b, a, B, A, B]
    thirdRows (by decide) (by decide)

private def fourthRows : List Row := [
  ((3, 5), [a, b, a, B, A, B, A, A, B, A, B, a, b, a, a, b, a, B, A, B, A, A, B, A, B, a],
    [B, A, B, a, b, a, b, b, a, b, a, B, A, B, B, A, B, a, b, a, b, a],
    [a, b, a, a]),
  ((5, 9), [B, A, B, a, b, a, b, b, a, b, a, B, A, B, B, A, B, a, b, a, b, a],
    [A, B, A, b, a],
    [b, a, b, A, B, A, B, B, A, B, A, b, a, b, b, a, b, A, B]),
  ((9, 3), [A, B, A, b, a],
    [a, b, a, B, A, B, A, A, B, A, B, a, b, a, a, b, a, B, A, B, A, A, B, A, B, a],
    [A, B, A, b, a, b, a, a, b, a, b, A, B, A, A, B, A, b, a, b, a, a, b, a, b, b, a])]

/-- Physical witnesses for the fan with ray indices 3, 5, 9 at scale 4. -/
theorem fourth_patch {r : ℝ} (hr : √(79 - 46 * φ) ≤ r) :
    Patch r 4 (embed ⟨9, 7, 0, 14⟩) [(3, 5), (5, 9), (9, 3)] := by
  exact patch_of_verify (k := 4) hr [a, b, a, B, A, B, A, A, B, A, B, B, A, B, A, A, B]
    fourthRows (by decide) (by decide)

/-! ### Local arrow matching

Use the index rule of de Bruijn, *Algebraic theory of Penrose's non-periodic tilings
of the plane I*, §§2, 5. Even rays increase the index and odd rays decrease it.
On a green edge the index determines the arrow. On a red edge the two sectors must
agree on whether the angle at the centre is acute.
-/

/-- Counterclockwise angle in units of `π / 5` between two rays numbered from zero to nine. -/
def gap (i j : ℕ) : ℕ := (10 + j - i) % 10

theorem side_gap {i j : ℕ} (hi : i < 10) (hj : j < 10) (k : ℕ) :
    side k j = side k i * exp (π * I / 5) ^ gap i j := by
  rw [← side_add]
  have ht : turn ^ 10 = 1 := by
    rw [turn, (show Even 10 from ⟨5, rfl⟩).neg_pow, ← pow_mul,
      show 3 * 10 = 5 * 6 by decide, pow_mul, zeta_pow_five, one_pow]
  rcases show i + gap i j = j ∨ i + gap i j = j + 10 by unfold gap; omega with h | h
  · rw [h]
  · rw [h, side, side, pow_add, ht, mul_one]

/-- The cyclic list of consecutive ray pairs, including the closing sector. -/
def sectors (rays : List ℕ) : List (ℕ × ℕ) := rays.zip (rays.rotate 1)

/-- Step in the de Bruijn index along a ray. -/
def change (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

/-- The four allowed de Bruijn indices. -/
def inRange (h : ℤ) : Bool := decide (1 ≤ h ∧ h ≤ 4)

/-- At the common ray `j`, check the sector ending there, then compare both incident arrows.
The two sectors give the same endpoint indices at their shared edge. -/
def seam (h : ℤ) (i j l : ℕ) : Bool :=
  let d := gap i j
  let red := (h == 2 && h + change j == 3) || (h == 3 && h + change j == 2)
  i < 10 && 1 ≤ d && d ≤ 4 && inRange h && inRange (h + change i) &&
    inRange (h + change j) && inRange (h + change i + change j) &&
    (!red || decide (d ≤ 2 ↔ gap j l ≤ 2))

/-- Exactly one turn, both shapes present, and all interior edges locally matched. -/
def matchesFan (h : ℤ) (rays : List ℕ) : Bool :=
  let ds := (sectors rays).map fun p => gap p.1 p.2
  ds.sum == 10 && ds.any (fun d => d == 1 || d == 4) && ds.any (fun d => d == 2 || d == 3) &&
    ((sectors rays).zip (rays.rotate 2)).all fun ⟨(i, j), l⟩ => seam h i j l

/-- The rays 4, 5, 8, 1 give a physical patch but fail local matching at every index. -/
theorem unmatched_patch {r : ℝ} (hr : √(79 - 46 * φ) ≤ r) :
    Patch r 1 0 (sectors [4, 5, 8, 1]) ∧ ∀ h, matchesFan h [4, 5, 8, 1] = false := by
  constructor
  · rw [← show embed ⟨0, 0, 0, 0⟩ = 0 by simp [embed]]
    exact patch_of_verify (k := 1) hr [] unmatchedRows (by decide) (by decide)
  · intro h
    by_cases hh : 1 ≤ h ∧ h ≤ 4
    · obtain ⟨hl, hu⟩ := hh
      interval_cases h <;> decide
    · have hbad : inRange h = false := by simp [inRange, hh]
      simp [matchesFan, sectors, List.rotate, seam, hbad]

/-- A finite locally matched fan of both rhomb shapes whose vertices are in the physical orbit. -/
def Fan (r : ℝ) (k : ℕ) (c : ℂ) (h : ℤ) (rays : List ℕ) : Prop :=
  Patch r k c (sectors rays) ∧ matchesFan h rays = true

/-- Six fans at four consecutive scales. The first three are alternatives at the same centre. -/
theorem orbit_fans {r : ℝ} (hr : √(79 - 46 * φ) ≤ r) :
    Fan r 1 0 1 [0, 2, 4, 6] ∧
    Fan r 1 0 1 [0, 2, 4, 8] ∧
    Fan r 1 0 2 [0, 3, 6] ∧
    Fan r 2 (embed ⟨7, 4, 2, 7⟩) 2 [2, 6, 9] ∧
    Fan r 3 (embed ⟨2, -4, 4, -2⟩) 1 [2, 4, 8] ∧
    Fan r 4 (embed ⟨9, 7, 0, 14⟩) 4 [3, 5, 9] :=
  ⟨⟨four_patch hr, by decide⟩, ⟨alternate_patch hr, by decide⟩, ⟨obtuse_patch hr, by decide⟩,
    ⟨second_patch hr, by decide⟩, ⟨third_patch hr, by decide⟩, ⟨fourth_patch hr, by decide⟩⟩

end Rhomb

end TDCSG.Five

end
