/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.SpinSection

/-! # Public examples and an independent enumeration of the four-site path -/

namespace TDCSG.Physics.SpinSection.Replay

open Equiv TDCSG.Family HingeSpin SpinMask

/-- One actual disk word per position, checked on all six full registered spin fibres. -/
theorem actual43 :
    ∃ w : register43.positionGroup → Word,
      (∀ p i, (eval 4 3 2 (w p)).1 (register43.site i) = register43.site (p.val i)) ∧
      (∀ p q i v, register43.restriction (w (p * q)) i v =
        register43.restriction (w p ++ w q) i v) :=
  hinge register43 (by decide) (by decide)

private noncomputable def triple {ι : Type} [Fintype ι] [DecidableEq ι]
    (x y z : ι) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Turn ι where
  p := swap x y * swap x z
  cycle := (Perm.isThreeCycle_swap_mul_swap_same hxy hxz hyz).isCycle
  z := Units.mk0 (phase (encode 3 1)) (norm_ne_zero_iff.mp (by rw [norm_phase]; exact one_ne_zero))
  lap := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one,
      (Perm.isThreeCycle_swap_mul_swap_same hxy hxz hyz).card_support,
      phase_encode _ (by norm_num), ← Complex.exp_nat_mul, mul_neg,
      mul_div_cancel₀ _ (by norm_num), Complex.exp_neg_pi_mul_I]

/-- Closing the four-site path with another edge leaves the obstruction.
A three-cycle on three of the same sites removes it. -/
theorem closing :
    ¬ Splits path ∧ ¬ Splits (insert (edge 3 0 (by decide)) path) ∧
      Splits (insert (triple 0 1 2 (by decide) (by decide) (by decide)) path) := by
  rw [path_add, path_add, edge_card]
  exact ⟨path_obstruction, by decide, by decide⟩

/-- Two triangles have just the alternating positions. A new half-turn enlarges this
group and realizes the old frame ratios even on the new transposition. -/
theorem enlarge :
    let a := triple (0 : Fin 5) 1 2 (by decide) (by decide) (by decide)
    let b := triple (0 : Fin 5) 3 4 (by decide) (by decide) (by decide)
    let c := edge (1 : Fin 5) 3 (by decide)
    let U : Set (Turn (Fin 5)) := {b, a}
    let T := insert c U
    c.p ∉ position U ∧ c.p ∈ position T ∧ Splits T ∧
      ∃ d, Frame U d ∧ Reach T c.p (fun i ↦ d (c.p i) / d i) := by
  intro a b c U T
  have h := (Tree.first a).attach b 0 (by decide)
  rw [show a.p.support ∪ b.p.support = Finset.univ by decide] at h
  have hn : U.Nontrivial :=
    ⟨b, .inl rfl, a, .inr rfl, fun he ↦ (by decide : b.p ≠ a.p) (congrArg Turn.p he)⟩
  have hs : U ⊆ T := Set.subset_insert c U
  have ho (x : Turn (Fin 5)) (hx : x ∈ U) : Odd x.p.support.card := by
    rcases hx with rfl | hx
    · decide
    · obtain rfl : x = a := hx
      decide
  have hp : c.p ∈ position T := mem_position (a := c) (.inl rfl)
  obtain ⟨d, hd⟩ := h.frame
  refine ⟨?_, hp, (h.spanning_iff hn hs).mpr (.inr (by decide)), d, hd,
    h.odd_extension hn hs ho hd hp⟩
  rw [h.positions hn]
  rintro (he | ⟨x, hx, he⟩)
  · have hc : Perm.sign c.p = -1 := Perm.sign_swap (by decide)
    exact (show (-1 : ℤˣ) ≠ 1 by decide) (hc.symm.trans he)
  · exact Nat.not_even_iff_odd.mpr (ho x hx) he

#print axioms Reach.mono
#print axioms position_mono
#print axioms mem_position
#print axioms Tree.support_subset
#print axioms Tree.cover
#print axioms Tree.fixed
#print axioms Tree.transitive
#print axioms Turn.product
#print axioms Turn.power
#print axioms Turn.full
#print axioms signature_neg
#print axioms signature_sq
#print axioms Reach.product
#print axioms Reach.ratio
#print axioms correct_turn
#print axioms Reach.pull
#print axioms Reach.diagonal_prod
#print axioms Tree.kernel
#print axioms Tree.fibre
#print axioms Tree.frame
#print axioms Reach.frame
#print axioms hinge
#print axioms quarter_sq
#print axioms edge_card
#print axioms path_tree
#print axioms path_nontrivial
#print axioms path_even
#print axioms path_obstruction
#print axioms path_add
#print axioms triangle_section
#print axioms Tree.last
#print axioms Tree.alternating
#print axioms Tree.positions
#print axioms Uniform.available
#print axioms Uniform.product
#print axioms Uniform.transitive
#print axioms Uniform.obstruction
#print axioms Tree.odd_extension
#print axioms Tree.spanning_iff
#print axioms not_splits
#print axioms Tree.extension
#print axioms Tree.spanning
#print axioms Tree.splits_iff
#print axioms Square.fibre
#print axioms Square.no_transfer
#print axioms back_mul
#print axioms normal_form
#print axioms transfer_apply
#print axioms compatible_iff_transfer
#print axioms prod_swap
#print axioms actual43
#print axioms closing
#print axioms enlarge

private abbrev Row := Array (ℕ × ℕ)

private def next (x : ℕ) (s : Row) : Row :=
  s.map fun (i, t) ↦
    if i == x then (x + 1, (t + 1) % 4)
    else if i == x + 1 then (x, (t + 1) % 4)
    else (i, t)

private def audit : IO Unit := do
  let start : Row := (Array.range 4).map fun i ↦ (i, 0)
  let mut seen : Std.HashSet Row := .ofList [start]
  let mut todo := #[start]
  let mut head := 0
  while head < todo.size do
    let s := todo[head]!
    for x in [0:3] do
      let u := next x s
      unless seen.contains u do
        seen := seen.insert u
        todo := todo.push u
    head := head + 1
  let mut allPos : Std.HashSet (Array ℕ) := ∅
  let mut uniformPos : Std.HashSet (Array ℕ) := ∅
  let mut uniform := 0
  let mut exchange := 0
  for s in todo do
    let p := s.map Prod.fst
    allPos := allPos.insert p
    if s.all (fun r ↦ r.2 == s[0]!.2) then
      uniform := uniform + 1
      uniformPos := uniformPos.insert p
      if p == #[1, 0, 3, 2] then
        exchange := exchange + 1
        unless (2 * s[0]!.2) % 4 == 2 do
          throw (IO.userError "A uniform pair exchange failed to square to minus one")
  let counts := (allPos.size, seen.size, uniformPos.size, uniform, exchange)
  unless counts == (24, 192, 4, 8, 2) do
    throw (IO.userError s!"Unexpected path counts {counts}")
  IO.println s!"Path gives {allPos.size} positions and {seen.size} lifts."
  IO.println s!"Uniform rows give {uniformPos.size} positions and {uniform} lifts."
  IO.println s!"All {exchange} uniform lifts of (01)(23) square to minus one."

end TDCSG.Physics.SpinSection.Replay

def main : IO Unit := TDCSG.Physics.SpinSection.Replay.audit
