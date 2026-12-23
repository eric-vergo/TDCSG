/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream controls for spin sections and shortest-route coverage -/

namespace TDCSG.Checks.RouteReview

open Physics Physics.HingeSpin Physics.SpinMask
open Physics.LiftSpan Physics.RouteSpectrum

/-- The even–even hinge admits a section on the actual full spin fibres. -/
theorem even_hinge_section :
    let P := Hinge.register
    ∃ w : P.positionGroup → Word,
      (∀ p i, (eval 4 6 (3 / 2) (w p)).1 (P.site i) = P.site (p.val i)) ∧
      (∀ p q i v, P.restriction (w (p * q)) i v = P.restriction (w p ++ w q) i v) :=
  SpinSection.hinge Hinge.register (by decide) (by decide)

/-- At the identity of the two-square position group, a single quarter turn
fails the fibre test and two opposite quarter turns pass. -/
theorem square_identity_fibre :
    let v : Smoothing.SquareLift.Site → Multiplicative (Fin 4) :=
      fun i ↦ if i = 0 then Multiplicative.ofAdd 1 else 1
    let u : Smoothing.SquareLift.Site → Multiplicative (Fin 4) :=
      fun i ↦ if i = 0 then Multiplicative.ofAdd 1 else if i = 5 then
        Multiplicative.ofAdd 3 else 1
    ((1 : Equiv.Perm Smoothing.SquareLift.Site), SpinSection.Square.ticksOf 1 u) ∈
        Set.range Smoothing.SquareExtension.row ∧
      ((1 : Equiv.Perm Smoothing.SquareLift.Site), SpinSection.Square.ticksOf 1 v) ∉
        Set.range Smoothing.SquareExtension.row := by
  dsimp only
  change ((1 : SpinSection.Square.group).val, _) ∈ _ ∧
    ((1 : SpinSection.Square.group).val, _) ∉ _
  rw [SpinSection.Square.fibre (1 : SpinSection.Square.group),
    SpinSection.Square.fibre (1 : SpinSection.Square.group)]
  simp only [map_one]
  decide +kernel

/-- A triangle with a repeated edge and an extra edge still has exact price three. -/
theorem odd_girth_with_repeated_edge :
    let A : Finset (Fin 5) := Finset.univ
    let a : Fin 5 → Fin 4 := ![0, 1, 2, 1, 2]
    let b : Fin 5 → Fin 4 := ![1, 2, 0, 0, 3]
    (∃ v, ∃ p : (graph a b A).Walk v v, p.IsCycle ∧ Odd p.length ∧ p.length ≤ 3) ∧
      ¬(∃ v, ∃ p : (graph a b A).Walk v v, p.IsCycle ∧ Odd p.length ∧ p.length ≤ 2) := by
  dsimp only
  have h : ∀ j ∈ (Finset.univ : Finset (Fin 5)),
      (![0, 1, 2, 1, 2] : Fin 5 → Fin 4) j ≠ ![1, 2, 0, 0, 3] j := by decide +kernel
  rw [← odd_girth_iff h, ← odd_girth_iff h]
  decide +kernel

/-- The twelve individual turns fail the shortest-block constraint, although
they reach the correct positions. -/
theorem spelling_fails_block_minimum :
    Hinge.run Hinge.spelling = Hinge.target ∧
      ¬∃ u, Edited 4 6 u Hinge.spelling ∧ u.length = 11 := by
  refine ⟨Hinge.spelling_optimal.2.1, ?_⟩
  rintro ⟨u, h, hl⟩
  have := h.length
  rw [hl, Hinge.spelling_optimal.2.2] at this
  omega

/-- Arbitrary nine-route families of actual shortest words fail to cover all
eligible masks. -/
theorem nine_routes_fail (r : Fin 9 → Word)
    (h : ∀ j i, (eval 4 6 (3 / 2) (r j)).1 (Hinge.site i) = Hinge.site (Hinge.target i))
    (hl : ∀ j, (r j).length = 11) :
    ¬ Covers Hinge.register (Hinge.route 0) r Finset.univ := by
  intro hc
  have ht (j : Fin 9) : ∀ i,
      (eval 4 6 (3 / 2) (r j)).1 (Hinge.register.site i) =
        (eval 4 6 (3 / 2) (Hinge.route 0)).1 (Hinge.register.site i) := by
    intro i
    change (eval 4 6 (3 / 2) (r j)).1 (Hinge.site i) =
      (eval 4 6 (3 / 2) (Hinge.route 0)).1 (Hinge.site i)
    rw [h, Hinge.eval_position, Hinge.run_route]
  have hle : 10 ≤ 9 := Hinge.ten.2.2 ⟨r, fun j ↦ ⟨ht j, hl j⟩, hc⟩
  omega

/-- A prescribed minority can be forced by an even mask for either parity of its
size, since its complement inside the monitored odd set gives the same test. -/
theorem even_witness_for_uniform {ι : Type*} [DecidableEq ι] {D T : Finset ι} {m : ℕ}
    (hD : D.card = 2 * m + 1) (hT : T ∈ D.powersetCard m) :
    ∃ S : Finset ι, Even S.card ∧ ∀ R ∈ D.powersetCard m, Uniform D R S ↔ R = T := by
  obtain ⟨hTD, hcard⟩ := Finset.mem_powersetCard.mp hT
  have self : Disjoint (D \ T) T := Finset.disjoint_left.mpr fun _ h ↦
    (Finset.mem_sdiff.mp h).2
  by_cases hm : Even m
  · refine ⟨T, hcard.symm ▸ hm, fun R hR ↦ ⟨fun h ↦ ?_, ?_⟩⟩
    · exact (uniform_unique hD hT hR h).symm
    rintro rfl
    exact Or.inr self
  have hc : (D \ T).card = m + 1 := by
    rw [Finset.card_sdiff_of_subset hTD, hD, hcard]
    omega
  refine ⟨D \ T, by simpa [hc, Nat.even_add_one] using hm, fun R hR ↦ ⟨?_, ?_⟩⟩
  · intro h
    apply (uniform_unique hD hT hR ?_).symm
    rcases h with h | h
    · exact Or.inr (Finset.disjoint_left.mpr fun i hi ↦ (Finset.mem_sdiff.mp (h hi)).2)
    exact Or.inl fun i hi ↦ by
      by_contra hn
      exact Finset.disjoint_left.mp h hi (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1, hn⟩)
  rintro rfl
  exact Or.inl fun _ h ↦ h

#print axioms even_hinge_section
#print axioms square_identity_fibre
#print axioms odd_girth_with_repeated_edge
#print axioms spelling_fails_block_minimum
#print axioms nine_routes_fail
#print axioms even_witness_for_uniform


private abbrev PositionRow := Array Nat

/-- Rotate the two cycles directly on integer labels, with zero shared. -/
private def advance (right : Bool) (n : Nat) (i : Nat) : Nat :=
  if right then
    if i = 0 ∨ 4 ≤ i then
      let r := ((if i = 0 then 0 else i - 3) + n) % 6
      if r = 0 then 0 else r + 3
    else i
  else if i < 4 then (i + n) % 4 else i

/-- Normalized half-words in chronological order. -/
private def halfWords : Nat → Bool → List (List (Bool × Nat))
  | 0, _ => [[]]
  | d + 1, b =>
    (List.range' 1 (if b then 5 else 3)).flatMap fun n ↦
      (halfWords d (!b)).map ((b, n) :: ·)

private def halves (d : Nat) : List (List (Bool × Nat)) :=
  if d = 0 then [[]] else halfWords d false ++ halfWords d true

private def row (w : List (Bool × Nat)) : PositionRow :=
  w.foldl (fun p (b, n) ↦ p.map (advance b n)) (Array.range 9)

private def arrivalMask (w : List (Bool × Nat)) : Nat := Id.run do
  let mut p := Array.range 9
  let mut seen := 0
  for (b, n) in w do
    p := p.map (advance b n)
    if b then
      for i in [4:9] do
        if p[i]! = 0 then
          seen := seen ||| (1 <<< (i - 4))
  return seen

private def audit : IO Unit := do
  let goal := #[1, 0, 3, 2, 4, 5, 6, 7, 8]
  let mut singleton := 0
  let mut double := 0
  let mut pairs : Std.HashSet Nat := ∅
  for length in [0:12] do
    let mut suffixes : Std.HashMap PositionRow (List (List (Bool × Nat))) := ∅
    for v in halves (length - length / 2) do
      let p := row v
      suffixes := suffixes.insert p (v :: suffixes.getD p [])
    for u in halves (length / 2) do
      let p := row u
      let mut required := Array.range 9
      for i in [0:9] do
        required := required.set! p[i]! goal[i]!
      for v in suffixes.getD required [] do
        if u.getLast?.map Prod.fst = v.head?.map Prod.fst && !u.isEmpty then continue
        if length < 11 then
          throw (IO.userError s!"Found a normalized spelling of length {length}")
        let arrivals := arrivalMask (u ++ v)
        let count := ((List.range 5).filter (fun i ↦ arrivals.testBit i)).length
        if count = 1 then
          singleton := singleton + 1
        else if count = 2 then
          double := double + 1
          pairs := pairs.insert arrivals
        else
          throw (IO.userError s!"Unexpected right arrival count {count}")
  unless (singleton, double, pairs.size) = (25, 20, 10) do
    throw (IO.userError s!"Unexpected shortest counts {(singleton, double, pairs.size)}")
  IO.println "No normalized spellings through ten."
  IO.println s!"Eleven gives {singleton} with one right arrival and {double} with two."
  IO.println s!"All {pairs.size} right-arrival pairs occur."

end TDCSG.Checks.RouteReview

def main : IO Unit := TDCSG.Checks.RouteReview.audit
