/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Smoothing.SquareExtension
import TDCSG.Smoothing.SquareLift

/-!
# Two-square extension replay

Check the public tick classification on the smooth complex action and enumerate the finite actions
from the two positive generators. The search measures lift orders by direct composition.
-/

namespace TDCSG.Smoothing.SquareExtension.Replay

open SquareLift
open scoped BigOperators

private theorem root_injective : Function.Injective root := by
  intro i j hij
  let x := (i.val : ℝ) * (1 / 8)
  let y := (j.val : ℝ) * (1 / 8)
  have hxy : phase x = phase y := by simpa only [x, y, phase_nat_mul, root] using hij
  have hphase : phase (x - y) = 1 := by
    apply mul_right_cancel₀ (show phase y ≠ 0 from norm_ne_zero_iff.mp (by simp))
    rw [← phase_add, sub_add_cancel, hxy, one_mul]
  have hi : (i.val : ℝ) < 8 := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < 8 := by exact_mod_cast j.isLt
  have habs : |x - y| < 1 := abs_lt.mpr
    ⟨by dsimp [x, y]; linarith [Nat.cast_nonneg (α := ℝ) i.val],
      by dsimp [x, y]; linarith [Nat.cast_nonneg (α := ℝ) j.val]⟩
  have hz : x - y = 0 := by
    by_contra hn
    exact (not_lt_of_ge (one_le_abs_of_phase_eq_one hn hphase)) habs
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val by dsimp [x, y] at hz; linarith)

/-- The entire phase classification is valid on both actual smooth profiles. -/
theorem smooth_fibre {a h : ℝ} {n : ℕ} (P : Profile a h n) (left right : Bool)
    (p : Equiv.Perm Site) (f : Site → ℂ) : action a h n left right p f ↔
      p ∈ positions ∧ ∃ t, Compatible p t ∧ f = root ∘ t := by
  rw [action_eq_table P]
  constructor
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨⟨w, rfl⟩, ticks w, ticks_compatible w, rfl⟩
  · rintro ⟨hp, t, ht, rfl⟩
    obtain ⟨w, hw⟩ := (mem_range_row_iff _ _).mpr ⟨hp, ht⟩
    have h₁ := congrArg Prod.fst hw
    have h₂ := congrArg Prod.snd hw
    exact ⟨w, h₁.symm, congrArg (root ∘ ·) h₂.symm⟩

/-- Complex phases retain all 1024 lifts over any reached permutation. -/
theorem card_smooth_fibre {a h : ℝ} {n : ℕ} (P : Profile a h n) (left right : Bool)
    {p : Equiv.Perm Site} (hp : p ∈ positions) :
    Nat.card {f : Site → ℂ // action a h n left right p f} = 1024 := by
  let f (t : Fibre p) : {f : Site → ℂ // action a h n left right p f} :=
    ⟨root ∘ t.val, (smooth_fibre P _ _ _ _).mpr
      ⟨hp, _, ((mem_range_row_iff _ _).mp t.property).2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro t u he
      exact Subtype.ext (funext fun i ↦ root_injective (congrFun (congrArg Subtype.val he) i))
    · rintro ⟨g, hg⟩
      obtain ⟨_, t, ht, rfl⟩ := (smooth_fibre P _ _ _ _).mp hg
      exact ⟨⟨t, (mem_range_row_iff _ _).mpr ⟨hp, ht⟩⟩, Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), card_fibre hp]

/-- The colour-offset phases define a section after squaring. -/
noncomputable def squaredSection (p : Equiv.Perm Site) (i : Site) : ℂ :=
  root (colorTick (p i) - colorTick i) ^ 2

/-- Every value prescribed by the squared section is realized by a full smooth lift. -/
theorem squared_section_realized {a h : ℝ} {n : ℕ} (P : Profile a h n) (left right : Bool)
    (p : positions) :
    ∃ f, action a h n left right p.val f ∧ ∀ i, f i ^ 2 = squaredSection p.val i := by
  let q (i : Site) : Fin 4 := if i = Fin.last 5 then signQuarter p.val else 0
  have hq : ∑ i, q i = signQuarter p.val := by simp [q]
  refine ⟨root ∘ restore p.val q, (smooth_fibre P _ _ _ _).mpr
    ⟨p.property, _, (compatible_iff_exists_quarter _ _).mpr ⟨q, hq, rfl⟩, rfl⟩,
    fun i ↦ ?_⟩
  have h (x : Fin 8) : (x + 4) + (x + 4) = x + x := by
    revert x
    decide +kernel
  simp only [Function.comp_apply, restore, squaredSection, pow_two, ← root_add]
  congr 1
  have hd : double (q i) = 0 ∨ double (q i) = 4 := by
    simp only [q, signQuarter]
    split_ifs <;> decide
  rcases hd with hd | hd
  · simp [hd]
  · rw [hd]
    exact h _

/-- The chosen squared phases compose because successive colour offsets telescope. -/
theorem squared_section_mul (p r : Equiv.Perm Site) (i : Site) :
    squaredSection (p.trans r) i = squaredSection r (p i) * squaredSection p i := by
  rw [squaredSection, squaredSection, squaredSection, ← mul_pow, ← root_add]
  congr 2
  change colorTick (r (p i)) - colorTick i =
    colorTick (r (p i)) - colorTick (p i) + (colorTick (p i) - colorTick i)
  abel

#print axioms mem_range_row_iff
#print axioms mem_kernel_iff
#print axioms card_kernel
#print axioms card_positions
#print axioms card_rows
#print axioms no_multiplicative_section
#print axioms exchange_histogram
#print axioms lift_pow
#print axioms smooth_fibre
#print axioms card_smooth_fibre
#print axioms squared_section_realized
#print axioms squared_section_mul

private abbrev State := Array (ℕ × ℕ)

private def initial : State := (Array.range 6).map fun i ↦ (i, 0)

private def step (l : Letter) (s : State) : State :=
  s.map fun (i, e) ↦
    let j := Fin.ofNat 6 i
    ((move l j).val, (e + (tick l j).val) % 8)

private def compose (u v : State) : State :=
  u.map fun (i, e) ↦ (v[i]!.1, (e + v[i]!.2) % 8)

private def audit : IO Unit := do
  let mut states : Array State := #[initial]
  let mut seen : Std.HashSet State := .ofList [initial]
  let mut head := 0
  while head < states.size do
    let s := states[head]!
    for l in [A, B] do
      let t := step l s
      if !seen.contains t then
        seen := seen.insert t
        states := states.push t
    head := head + 1
  let mut permutations : Std.HashSet (Array ℕ) := ∅
  let mut kernel := 0
  let mut orderFour := 0
  let mut orderEight := 0
  let exchanges := #[5, 2, 1, 4, 3, 0]
  for s in states do
    let p := s.map Prod.fst
    permutations := permutations.insert p
    if p == Array.range 6 then
      kernel := kernel + 1
    if p == exchanges then
      let square := compose s s
      let fourth := compose square square
      if square == initial then
        throw (IO.userError "the exchange has an involutive lift")
      else if fourth == initial then
        orderFour := orderFour + 1
      else if compose fourth fourth == initial then
        orderEight := orderEight + 1
      else
        throw (IO.userError "the exchange has a lift of unexpected order")
  let counts := (states.size, permutations.size, kernel, orderFour, orderEight)
  unless counts == (122880, 120, 1024, 256, 768) do
    throw (IO.userError s!"unexpected counts {counts}")
  IO.println s!"{states.size} actions, {permutations.size} permutations, {kernel} diagonal lifts"
  IO.println s!"BABAA has {orderFour} lifts of order four and {orderEight} lifts of order eight"

end TDCSG.Smoothing.SquareExtension.Replay

def main : IO Unit := TDCSG.Smoothing.SquareExtension.Replay.audit
