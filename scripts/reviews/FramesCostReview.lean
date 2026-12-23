/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.HingeFrames
import TDCSG.Physics.LiftCost
import TDCSG.Smoothing.SquareLift

/-!
# Two six-site registers at radius two

Run with `lake env lean --run scripts/reviews/FramesCostReview.lean`. The theorems compare actual
fibre maps. The independent searches start from coordinates and retain six raw phases.
Only the final cost comparison uses compressed labels and the distance tables.
-/

set_option autoImplicit false

namespace TDCSG.Physics.FramesCostReview

namespace Square

open TDCSG.Family SpinMask SharedClock SharedClock.LiftCost

/-- The restriction of the actual disk word to all six spin fibres, at orders four and two. -/
noncomputable def action (w : Word) (i : Site) (v : SpinFiber) :=
  (eval 4 2 2 w).2 (position i, v)

theorem left_full_turn :
    Optimal 1 (fun u ↦ RelativeSpin u [] {0, 1, 2, 3}) ∧
      Optimal 4 (fun u ↦ Admissible true u ∧ RelativeSpin u [] {0, 1, 2, 3}) := by
  have he : Even ({0, 1, 2, 3} : Finset Site).card := by decide
  have h₀ := (relative_optimal false [] _).mpr he
  have h₁ := (relative_optimal true [] _).mpr he
  have h (t : Bool) : distance t (run [] 0) (run [] 1) (run [] 2)
      (shift (code []) (mask {0, 1, 2, 3})) = if t then 4 else 1 := by
    cases t <;> decide +kernel
  rw [h] at h₀ h₁
  exact ⟨by simpa [Admissible, Allowed] using h₀, h₁⟩

theorem order_check :
    let u : Word := [(false, 1), (true, 1)]
    let w : Word := [(true, 1), (false, 1)]
    run u 0 = 4 ∧ run w 0 = 3 ∧ code u ≠ code w := by
  decide +kernel

theorem singleton (w : Word) (i : Site) : ¬ ∃ u, RelativeSpin u w {i} := by
  rintro ⟨u, hu⟩
  simpa using hu.even

/-- The exact penalty for requiring single turns is at most four. Only three lifts
incur this full penalty. -/
theorem gap (x y z : Site) (h : x ≠ y ∧ x ≠ z ∧ y ≠ z) (m : Code) :
    distance false x y z m ≤ distance true x y z m ∧
    distance true x y z m ≤ distance false x y z m + 4 ∧
    (distance true x y z m = distance false x y z m + 4 ↔
      (x, y, z, m) = (1, 2, 3, 4) ∨ (x, y, z, m) = (0, 1, 2, 28) ∨ (x, y, z, m) = (3, 0, 1, 8)) := by
  revert x y z h m
  decide +kernel

/-- A direct test of both printed parity equations on the row with images 3, 5, 1. -/
theorem crossing_tests (m : Code) :
    Optimal 7 (Target 3 5 1 m) ↔
      (m.val.testBit 2 ^^ m.val.testBit 3 ^^ m.val.testBit 4) = true ∨
      (m.val.testBit 0 ^^ m.val.testBit 3 ^^ m.val.testBit 4) = false := by
  rw [blocks_iff _ _ _ (by decide)]
  revert m
  decide +kernel

theorem agree (u w : Word) : action u = action w ↔ run u = run w ∧ code u = code w := by
  have h : action u = action w ↔ RelativeSpin u w ∅ := by
    simp [action, RelativeSpin, funext_iff]
  have hz (k : Code) : shift k (mask ∅) = k := by revert k; decide +kernel
  rw [h, relative_iff, hz]
  simp only [Finset.card_empty, Even.zero, true_and, Target]
  constructor
  · rintro ⟨h₀, h₁, h₂, hk⟩
    exact ⟨(run_complete u).trans (by rw [h₀, h₁, h₂]; exact (run_complete w).symm), hk⟩
  · rintro ⟨hr, hk⟩
    exact ⟨congrFun hr _, congrFun hr _, congrFun hr _, hk⟩

private theorem representative (w : Word) (k : Code) : ∃ u, run u = run w ∧ code u = k := by
  have hi := run_injective w
  obtain ⟨u, _, _, hx, hy, hz, hk⟩ := (optimal true (run w 0) (run w 1) (run w 2)
    ⟨hi.ne (by decide), hi.ne (by decide), hi.ne (by decide)⟩ k).1
  exact ⟨u, (run_complete u).trans (by rw [hx, hy, hz]; exact (run_complete w).symm), hk⟩

/-- Count distinct full restrictions, including those with a prescribed position permutation. -/
theorem card_actions :
    (∀ w, Nat.card {f // ∃ u, action u = f ∧ run u = run w} = 32) ∧
      Nat.card (Set.range action) = 3840 := by
  classical
  constructor
  · intro w
    choose g hg using representative w
    let f : Code → {f // ∃ u, action u = f ∧ run u = run w} :=
      fun k ↦ ⟨action (g k), g k, rfl, (hg k).1⟩
    have hb : Function.Bijective f := by
      constructor
      · intro i j hij
        exact (hg i).2.symm.trans (((agree _ _).mp (congrArg Subtype.val hij)).2.trans (hg j).2)
      · rintro ⟨_, u, rfl, hu⟩
        exact ⟨code u, Subtype.ext ((agree _ u).mpr ⟨(hg _).1.trans hu.symm, (hg _).2⟩)⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hb), Nat.card_eq_fintype_card]
    exact Fintype.card_fin _
  · let K := Set.range run × Code
    have hx (k : K) : ∃ u, run u = k.1.val ∧ code u = k.2 := by
      obtain ⟨⟨_, w, rfl⟩, m⟩ := k
      exact representative w m
    choose g hg using hx
    let f : K → Set.range action := fun k ↦ ⟨action (g k), g k, rfl⟩
    have hb : Function.Bijective f := by
      constructor
      · intro i j hij
        have he := (agree (g i) (g j)).mp (congrArg Subtype.val hij)
        exact Prod.ext (Subtype.ext ((hg i).1.symm.trans (he.1.trans (hg j).1)))
          ((hg i).2.symm.trans (he.2.trans (hg j).2))
      · rintro ⟨_, u, rfl⟩
        exact ⟨(⟨run u, u, rfl⟩, code u), Subtype.ext ((agree _ u).mpr (hg _))⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hb), Nat.card_prod, card_range,
      Nat.card_eq_fintype_card, Fintype.card_fin]

#print axioms left_full_turn
#print axioms order_check
#print axioms singleton
#print axioms gap
#print axioms crossing_tests
#print axioms card_actions

end Square

namespace Bridge

open TDCSG.Family SpinMask HingeSpin.DoubleJoint
open Smoothing.FourierOrbit Smoothing.SquareLift
open scoped ComplexConjugate

/-- Chronological left or right choices, converted to multiplication order. -/
def convertWord (v : List Bool) : SpinMask.Word := v.reverse.map fun b ↦ (b, 1)

theorem coord (i : Site) : site i = 2 * conj (squaresAtEdge.vertex i) - 1 := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [site, Chart.vertex, Chart.point, squaresAtEdge, Chart.weight]

theorem orient : phase (encode 4 2) = conj (root 1) := by
  rw [phase_encode _ (by norm_num), root, show (1 : Fin 8).val = 1 by rfl, pow_one,
    Smoothing.phase, Circle.coe_exp, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private theorem gate_mem (b : Bool) : gate 4 4 2 b ∈ spinLiftGroup 4 2 := by
  apply Subgroup.subset_closure
  cases b <;> simp

private theorem word_mem (w : SpinMask.Word) : eval 4 4 2 w ∈ spinLiftGroup 4 2 := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (gate_mem b) k) ih

private theorem gate_phase (b : Bool) (i : Site) :
    spinLiftPhase (gate 4 4 2 b) (site i) = conj (root (tick (letter true true b) i)) := by
  classical
  have hc : center b ∈ ({leftCenter, rightCenter} : Set ℂ) := by cases b <;> simp [center]
  have hm : site i ∈ Metric.closedBall (center b) 2 ↔ move (letter true true b) i ≠ i := by
    rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      dist_sq_eq_re_im]
    cases b <;> fin_cases i <;>
      norm_num [site, center, leftCenter, rightCenter, letter, move]
  rw [show gate 4 4 2 b = spinLiftGenerator 4 2 (center b) by cases b <;> rfl,
    spinLiftPhase_spinLiftGenerator (by decide) (by norm_num) hc, spinGatePhase,
    norm_encode_sq _ (by norm_num : (0 : ℝ) ≤ 2), hm, orient, tick]
  by_cases h : move (letter true true b) i = i
  · simp [h]
  · simp [h, show (letter true true b).2 = true by cases b <;> rfl]

theorem transfer (v : List Bool) (i : Site) :
    (eval 4 4 2 (convertWord v)).1 (site i) = site (dest (v.map (letter true true)) i) ∧
    spinLiftPhase (eval 4 4 2 (convertWord v)) (site i) =
      conj (root (ticks (v.map (letter true true)) i)) := by
  induction v generalizing i with
  | nil => simp [convertWord, dest, ticks]
  | cons b v ih =>
    have hb : move (letter true true b) i = turn b i := by revert b i; decide +kernel
    have he : eval 4 4 2 (convertWord (b :: v)) =
        eval 4 4 2 (convertWord v) * gate 4 4 2 b := by
      simp [convertWord]
    rw [he, Prod.fst_mul, Equiv.Perm.mul_apply,
      spinLiftPhase_mul (by decide) (by norm_num) (word_mem _) (gate_mem b),
      HingeSpin.DoubleJoint.step, List.map_cons, dest, ticks, hb,
      (ih _).1, (ih _).2, gate_phase, root_add, map_mul, mul_comm]
    exact ⟨rfl, rfl⟩

/-- A literal chronological positive word on the smooth chart and the corresponding
clockwise disk word agree after reflection, scaling, translation and phase conjugation. -/
theorem compare {a h : ℝ} {n : ℕ} (P : Profile a h n) (v : List Bool) (i : Site) :
    let y := v.foldl (Smoothing.SquareLift.step a h n true true) (squaresAtEdge.vertex i, 1)
    let g := eval 4 4 2 (convertWord v)
    g.1 (site i) = 2 * conj y.1 - 1 ∧ spinLiftPhase g (site i) = conj y.2 := by
  dsimp only
  rw [run_eq P, (transfer v i).1, (transfer v i).2, coord]
  simp

/-- The sharp register admits opposite quarter phases on any ordered pair, fixing
all six positions and giving phase one on the other four. -/
theorem pairs (x y : Site) (hxy : x ≠ y) :
    ∃ w : SpinMask.Word, ∀ i, (eval 4 4 2 w).1 (site i) = site i ∧
      spinLiftPhase (eval 4 4 2 w) (site i) =
        if i = x then -Complex.I else if i = y then Complex.I else 1 := by
  obtain ⟨w, hw⟩ := pair_loop x y hxy
  obtain ⟨v, hv⟩ := forward_word true true w
  refine ⟨convertWord v, fun i ↦ ?_⟩
  rw [(transfer v i).1, (transfer v i).2, (hv i).1, (hv i).2, (hw i).1, (hw i).2]
  split_ifs <;> simp [root_two, root_six]

/-- The two common sites prevent a globally consistent squared phase field. -/
theorem no_field :
    ¬ ∃ f : Fin 6 → ℂ, (∀ i, f i ≠ 0) ∧ ∀ b i, f (turn b i) =
      spinGatePhase (center b) (encode (HingeSpin.order 4 4 b) 2) (site i) ^ 2 * f i := by
  rintro ⟨f, hf, h⟩
  obtain ⟨S, hs⟩ := HingeSpin.exists_signs_of_field site site_injective turn
    f hf HingeSpin.DoubleJoint.step h HingeSpin.DoubleJoint.round round_fixes
  exact round_ne_signed 0 (decide (0 ∈ S)) (by simpa using hs 0 ![1, 0])

open Matrix

/-- Smooth scalar data interpreted on both coordinates of the hard affine frame. -/
def Realized (p : Equiv.Perm Site) (s : Site → ℂ) : Prop :=
  ∃ w : SpinMask.Word, ∀ (i : Site) (v : SpinFiber),
    (eval 4 4 2 w).2 (site i, affineFrame (site i) *ᵥ v) =
      (site (p i), affineFrame (site (p i)) *ᵥ (diagonal ![conj (s i), s i] *ᵥ v))

private theorem expand (w : SpinMask.Word) :
    ∃ v, eval 4 4 2 w = eval 4 4 2 (convertWord v) := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons p w ih =>
    obtain ⟨b, k⟩ := p
    obtain ⟨v, hv⟩ := ih
    have hg : gate 4 4 2 b ^ (8 : ℕ) = 1 := by
      rw [show gate 4 4 2 b = spinLiftGenerator 4 2 (center b) by cases b <;> rfl,
        show (8 : ℕ) = 4 * 2 by rfl, pow_mul,
        spinLiftGenerator_pow (by decide) (by norm_num)]
      exact Prod.ext (one_pow _) (signPerm_sq _)
    have hr (n : ℕ) : eval 4 4 2 (convertWord (List.replicate n b)) = gate 4 4 2 b ^ n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ, show convertWord (b :: List.replicate n b) =
          convertWord (List.replicate n b) ++ [(b, 1)] by simp [convertWord],
          eval_append, ih, eval_single, zpow_one, pow_succ]
    refine ⟨v ++ List.replicate (k % 8).toNat b, ?_⟩
    rw [eval, hv, show convertWord (v ++ List.replicate (k % 8).toNat b) =
        convertWord (List.replicate (k % 8).toNat b) ++ convertWord v by simp [convertWord],
      eval_append, hr, zpow_eq_zpow_emod' k hg, ← zpow_natCast,
      show ((k % 8).toNat : ℤ) = k % (↑(8 : ℕ) : ℤ) by omega]

private theorem first (z s : ℂ) : affineFrame z *ᵥ ![s, 0] = ![s, 0] := by
  funext i
  fin_cases i <;> simp [affineFrame, mulVec, dotProduct, Fin.sum_univ_two]

private theorem read_first (s : ℂ) :
    diagonal ![conj s, s] *ᵥ ![1, 0] = ![conj s, 0] := by
  funext i
  fin_cases i <;> simp [mulVec_diagonal]

/-- On these six sites the smooth action for any fixed orientations is exactly
the realizable hard action, allowing different words on the two sides. -/
theorem action_eq {a h : ℝ} {n : ℕ} (P : Profile a h n) (l r : Bool) :
    action a h n l r = Realized := by
  rw [action_eq_table P]
  funext p s
  apply propext
  constructor
  · rintro ⟨w, rfl, rfl⟩
    obtain ⟨v, hv⟩ := forward_word true true w
    refine ⟨convertWord v, fun i t ↦ ?_⟩
    rw [spinLift_apply_affineFrame (by decide) (by norm_num) (word_mem _),
      (transfer v i).1, (transfer v i).2, (hv i).1, (hv i).2, starRingEnd_self_apply]
    rfl
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv⟩ := expand w
    have hp (i : Site) := hw i ![1, 0]
    simp only [hv, first, read_first, spinLift_apply_first_frame_vec (by decide)
      (by norm_num) (word_mem _), (transfer v _).1, (transfer v _).2, Prod.mk.injEq] at hp
    refine ⟨v.map (letter true true), Equiv.ext fun i ↦ site_injective (hp i).1.symm, ?_⟩
    funext i
    exact (starRingEnd ℂ).injective (congrFun (hp i).2.symm 0)

#print axioms compare
#print axioms pairs
#print axioms no_field
#print axioms action_eq

open TDCSG.MatchingCode TDCSG.MatchingCode.Five

/-- The sharp register on the moving spin line realizes the separating phases and triples. -/
theorem realized_rich : Rich Realized := by
  rw [← action_eq order_four false true]
  exact rich order_four false true

/-- On that line the two-erasure scalar tests force a five-slot encoder to vanish. -/
theorem realized_five_zero {V : Code Site} (hv : CollectiveKL Realized V)
    (x : Fin 5 → Site) : V x = 0 :=
  realized_rich.zero hv x

#print axioms realized_rich
#print axioms realized_five_zero

end Bridge

namespace Search

open SharedClock SharedClock.LiftCost

-- A coordinate pair a,b represents a + b/√2.
abbrev Point := (ℤ × ℤ) × (ℤ × ℤ)

def shared : Array Point :=
  #[((-1, 1), (0, -1)), ((-1, 1), (0, 1)), ((-1, -1), (0, 1)),
    ((-1, -1), (0, -1)), ((3, -1), (0, 1)), ((3, -1), (0, -1))]

def doubleJoint : Array Point :=
  #[((0, 0), (1, 0)), ((0, 0), (-1, 0)), ((-2, 0), (-1, 0)),
    ((-2, 0), (1, 0)), ((2, 0), (1, 0)), ((2, 0), (-1, 0))]

-- An entry is the image of a label and the accumulated clockwise half-angle in eighths.
abbrev State := Array (ℕ × ℕ)

abbrev Costs := Std.HashMap State ℕ

def initial : State := (Array.range 6).map fun i ↦ (i, 0)

def geometric (pts : Array Point) (right quarter : Bool) : IO State := do
  let c : ℤ := if right then 1 else -1
  let mut result := #[]
  for ((x, b), (y, d)) in pts do
    let a := x - c
    -- A + √2 B = 2 (squared distance − 4).
    let A := 2 * (a ^ 2 + y ^ 2) + b ^ 2 + d ^ 2 - 8
    let B := 2 * (a * b + y * d)
    if A == 0 && B == 0 then throw (IO.userError "rim")
    let inside := if A < 0 then B ≤ 0 || A ^ 2 > 2 * B ^ 2 else B < 0 && A ^ 2 < 2 * B ^ 2
    let q : Point := if !inside then ((x, b), (y, d))
      else if quarter then ((c + y, d), (-a, -b)) else ((c - a, -b), (-y, -d))
    let some j := pts.idxOf? q | throw (IO.userError "site escaped")
    result := result.push (j, if !inside then 0 else if quarter then 1 else 2)
  return result

def compose (x y : State) : State :=
  y.map fun (i, n) ↦ (x[i]!.1, (x[i]!.2 + n) % 8)

def powers (p : State) (n : ℕ) : Array State := Id.run do
  let mut r := #[initial]
  for _ in [:n] do r := r.push (compose p r.back!)
  return r

/-- Right multiplication by every move, with no depth bound. -/
def bfs (moves : Array State) : IO Costs := do
  let mut costs : Costs := (∅ : Costs).insert initial 0
  let mut layer := #[initial]
  let mut n := 0
  while !layer.isEmpty do
    let mut next := #[]
    n := n + 1
    for s in layer do
      for m in moves do
        let t := compose s m
        if !costs.contains t then
          costs := costs.insert t n
          next := next.push t
    layer := next
  return costs

-- Convert to SharedClock.beta only after completing the search.
def key (s : State) : IO (Site × Site × Site × Code) := do
  let beta := #[0, 3, 2, 1, 2, 5]
  let mut code := 0
  for i in [:6] do
    let (j, t) := s[i]!
    let delta := (beta[i]! + t + 8 - beta[j]!) % 8
    if delta != 0 && delta != 4 then throw (IO.userError "non-sign")
    if delta == 4 && i < 5 then code := code + 2 ^ i
  return (Fin.ofNat 6 s[0]!.1, Fin.ofNat 6 s[1]!.1, Fin.ofNat 6 s[2]!.1, Fin.ofNat 32 code)

def compareCosts (turns : Bool) (d : Costs) : IO Unit := do
  let mut seen : Std.HashSet (Site × Site × Site × Code) := ∅
  let mut hist := Array.replicate 15 0
  let mut best : Std.HashMap (Array ℕ) ℕ := ∅
  for (s, n) in d do
    let p := s.map Prod.fst
    best := best.insert p (min n (best.getD p n))
  let mut shortest : Std.HashMap (Array ℕ) ℕ := ∅
  for (s, n) in d do
    let k ← key s
    let (x, y, z, m) := k
    if n != distance turns x y z m then throw (IO.userError s!"distance {k}")
    if seen.contains k then throw (IO.userError "duplicate")
    seen := seen.insert k
    hist := hist.modify n (· + 1)
    if turns && distance false x y z m + 4 == n then IO.println s!"Gap 4 at {k}"
    let p := s.map Prod.fst
    if !turns && cost x y z != best[p]! then throw (IO.userError "position")
    if best[p]! == n then shortest := shortest.insert p (shortest.getD p 0 + 1)
  if d.size != 3840 || best.size != 120 then throw (IO.userError "missing")
  IO.println s!"Turns {turns}, total {d.size}, positions {best.size}, histogram {hist}"
  for n in [:15] do
    let mut row := #[]
    for j in [:33] do
      let count := (shortest.toList.filter fun (k, l) ↦ l == j && best[k]! == n).length
      if count != 0 then row := row.push (j, count)
    if !row.isEmpty then IO.println s!"Cost {n} → (shortest lifts, rows) {row}"

def audit : IO Unit := do
  let left ← geometric shared false true
  let right ← geometric shared true false
  let a := powers left 8
  let b := powers right 4
  IO.println s!"shared A {left}, B {right}"
  if a[8]! != initial || b[4]! != initial then throw (IO.userError "lift periods")
  let blocks ← bfs (a.extract 1 8 ++ b.extract 1 4)
  let turns ← bfs #[a[1]!, a[7]!, b[1]!, b[3]!]
  compareCosts false blocks
  compareCosts true turns
  let mut gap := 0
  let mut diff := Array.replicate 15 0
  for (s, n) in blocks do
    let some m := turns[s]? | throw (IO.userError "unreachable by turns")
    if m < n then throw (IO.userError "turn cost")
    gap := max gap (m - n)
    diff := diff.modify (m - n) (· + 1)
  IO.println s!"Turn cost minus block cost, histogram {diff.extract 0 (gap + 1)}"

  -- At orders four and four, keep the eighth-turn residues without a sign reduction.
  let u ← geometric doubleJoint false true
  let v ← geometric doubleJoint true true
  let round := (powers (compose u v) 5).back!
  unless round == #[(0, 6), (1, 2), (2, 6), (3, 6), (4, 6), (5, 6)] do
    throw (IO.userError "double-joint return")
  IO.println s!"Two quarter turns, A {u}, B {v}, (AB)^5 {round}"
  let dj ← bfs #[u, v]
  let mut pos : Std.HashSet (Array ℕ) := ∅
  let mut squares : Std.HashSet (Array ℕ) := ∅
  let mut count := 0
  for (s, _) in dj do
    let p := s.map Prod.fst
    pos := pos.insert p
    if p == Array.range 6 then
      count := count + 1
      let exponents := s.map Prod.snd
      if exponents.any (fun e ↦ e % 2 != 0) || exponents.sum % 8 != 0 then
        throw (IO.userError "unexpected diagonal return")
      squares := squares.insert (exponents.map (· % 4))
  IO.println s!"Two quarter turns, {dj.size} actions, {pos.size} permutations"
  IO.println s!"{count} diagonal returns, {squares.size} distinct squared phases"
  unless (dj.size, pos.size, count, squares.size) == (122880, 120, 1024, 32) do
    throw (IO.userError "unexpected action counts")

end Search

end TDCSG.Physics.FramesCostReview

def main : IO Unit := TDCSG.Physics.FramesCostReview.Search.audit
