/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Independent checks of the seven-site hinge and the six-site smooth action -/

namespace TDCSG.SpinWordsReview

section Hinge

open Physics Physics.LiftSpan Physics.LiftSpan.Square

/-- A zero block still admits a full turn. Both copies of a rim point pick up its sign. -/
theorem duplicate_rim :
    ∃ u, Edited 4 4 u [(false, 0)] ∧
      Relative 4 4 2 (fun _ : Bool ↦ 1) u [(false, 0)] (fun _ ↦ 1) := by
  rw [edited_iff _ (by norm_num) (by decide)]
  apply Submodule.subset_span
  change (fun _ : Bool ↦ (1 : ZMod 2)) ∈ columns 4 4 2 (fun _ : Bool ↦ 1) [(false, 0)]
  simp only [columns, List.mem_singleton]
  funext i
  symm
  apply ite_eq_left
  norm_num [SpinMask.center, leftCenter, Metric.mem_closedBall, dist_eq_norm]

/-- Test the lower bound on the actual complex sites. -/
theorem physical_lower_bound (w : SpinMask.Word)
    (h : ∀ i, (SpinMask.eval 4 4 2 w).1 (site i) = site (cycle i)) : 7 ≤ w.length :=
  seven w (funext fun i ↦ site_injective ((eval_position w i).symm.trans (h i)))

/-- Each of the three routes has a private mask consisting of the joint and one left site. -/
theorem exclusive_pair (j k : Fin 3) :
    (∃ u, Edited 4 4 u (route j) ∧ register.relativeSign u (route 0) {0, ![1, 2, 3] k}) ↔
      j = k := by
  rw [route_iff]
  revert j k
  decide +kernel

/-- Exactly 61 masks fit the block minimum but exceed the individual-turn minimum. -/
theorem mask_gap : Nat.card {S : Finset Site //
    (∃ w, run w = cycle ∧ w.length = 7 ∧ register.relativeSign w (route 0) S) ∧
    ¬ ∃ w, Letters w ∧ run w = cycle ∧ w.length ≤ 8 ∧
      register.relativeSign w (route 0) S} = 61 := by
  have h (S : Finset Site) :
      (∃ w, Letters w ∧ run w = cycle ∧ w.length ≤ 8 ∧
        register.relativeSign w (route 0) S) ↔
        S = ∅ ∨ S = {1, 4, 5, 6} ∨ S = {3, 4, 5, 6} := by
    rw [← letter_iff]
    exact ⟨fun ⟨w, hw, hp, hl, hs⟩ ↦ ⟨w, hw, hp, le_antisymm hl (eight w hw hp), hs⟩,
      fun ⟨w, hw, hp, hl, hs⟩ ↦ ⟨w, hw, hp, hl.le, hs⟩⟩
  simp only [optimal, h, Nat.even_iff]
  rw [Nat.card_eq_fintype_card]
  decide +kernel

#print axioms duplicate_rim
#print axioms physical_lower_bound
#print axioms exclusive_pair
#print axioms mask_gap
#print axioms spans_iff
#print axioms six
#print axioms control_spans
#print axioms sizes
#print axioms no_single
#print axioms eight_iff

end Hinge

section Smooth

open Smoothing.SquareLift Smoothing.SquareExtension

/-- Distinct tick residues remain distinct as complex spin amplitudes. -/
theorem root_injective : Function.Injective root := by
  have hpow (n : ℕ) (a : Fin 8) : root (n • a) = root a ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, root_add, ih, pow_succ]
  have h4 : root 4 = -1 := by
    rw [show (4 : Fin 8) = 2 + 2 by decide, root_add, root_two, Complex.I_mul_I]
  intro a b he
  by_contra h
  obtain ⟨n, hn⟩ := (by decide +kernel :
    ∀ x y : Fin 8, x ≠ y → ∃ n : Fin 8, n.val • (x - y) = 4) a b h
  have hd : root (a - b) = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mp (by simp : ‖root b‖ ≠ 0))
    rw [← root_add, sub_add_cancel, he, one_mul]
  rw [← hn, hpow, hd, one_pow] at h4
  norm_num at h4

/-- Count the actual smooth actions for each tuned profile and each fixed orientation pair. -/
theorem card_action {a h : ℝ} {n : ℕ} (P : Profile a h n) (left right : Bool) :
    Nat.card {r : Equiv.Perm Site × (Site → ℂ) // action a h n left right r.1 r.2} = 122880 := by
  rw [action_eq_table P, ← card_rows]
  symm
  let f : Set.range row → {r : Equiv.Perm Site × (Site → ℂ) // table r.1 r.2} :=
    fun r ↦ ⟨(r.val.1, fun i ↦ root (r.val.2 i)), by
      obtain ⟨p, w, rfl⟩ := r
      exact ⟨w, rfl, rfl⟩⟩
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    have hxy := congrArg Subtype.val he
    refine Subtype.ext (Prod.ext (congrArg (@Prod.fst _ (Site → ℂ)) hxy) ?_)
    exact funext fun i ↦ root_injective (congrFun (congrArg Prod.snd hxy) i)
  · rintro ⟨⟨p, t⟩, w, hp, ht⟩
    exact ⟨⟨row w, w, rfl⟩, Subtype.ext (Prod.ext hp.symm ht.symm)⟩

/-- In the exchange fibre the local parities and the total are separately necessary. -/
theorem exchange_constraints :
    (exchangePerm, ![0, 1, 7, 4, 0, 0]) ∈ Set.range row ∧
    (exchangePerm, ![0, 1, 7, 0, 0, 0]) ∉ Set.range row ∧
    (exchangePerm, ![0, 0, 0, 4, 0, 0]) ∉ Set.range row := by
  have hp : exchangePerm ∈ positions := ⟨exchangeWord, rfl⟩
  have hs : signTotal exchangePerm = 4 := (ticks_sum exchangeWord).symm.trans (by decide +kernel)
  simp only [mem_range_row_iff, hp, true_and, Compatible, hs]
  decide +kernel

/-- Compare a second realization with the chronological word itself. -/
theorem exchange_examples :
    orderOf (lift exchangePerm ![0, 1, 7, 4, 0, 0]) = 4 ∧
    orderOf (lift exchangePerm (ticks exchangeWord)) = 8 := by
  have h (t : Site → Fin 8) (ht : (exchangePerm, t) ∈ Set.range row) :
      orderOf (lift exchangePerm t) = 4 ↔ lift exchangePerm t ^ 4 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one]
    rcases exchange_orders ⟨t, ht⟩ with e | e <;> change orderOf (lift exchangePerm t) = _ at e <;>
      rw [e] <;> decide
  constructor
  · apply (h _ exchange_constraints.1).mpr
    apply Equiv.ext
    intro x
    revert x
    decide +kernel
  · rcases exchange_orders ⟨ticks exchangeWord, exchangeWord, rfl⟩ with e | e
    · have he := (h _ ⟨exchangeWord, rfl⟩).mp e
      have hx := Equiv.congr_fun he (0, 0)
      exact absurd hx (by decide +kernel)
    exact e

#print axioms root_injective
#print axioms card_action
#print axioms order_three
#print axioms order_four
#print axioms exchange_constraints
#print axioms exchange_examples
#print axioms exchange_histogram
#print axioms no_multiplicative_section
#print axioms card_kernel
#print axioms card_fibre

end Smooth

section Search

-- Finite experiments on the seven-site hinge. Vectors are indexed by the original inputs.
private abbrev Row := Array ℕ
private abbrev Family := List Row
private def cycles : List Row := [#[0, 1, 2, 3], #[0, 4, 5, 6]]
private def identityRow : Row := Array.range 7
private def zeroRow : Row := Array.replicate 7 0

private def move (p c : Row) (k : ℕ) : Row :=
  p.map fun i ↦ if c.contains i then c[(c.idxOf i + k) % 4]! else i

-- A clockwise quarter-turn adds one eighth-turn of clockwise spin on every active input.
private def advance (p c : Row) (k : ℕ) (t : Row) : Row :=
  p.zipWith (fun i a ↦ if c.contains i then (a + k) % 8 else a) t

-- Retain both choices of lift of each nonzero positional residue.
private def extend (p c : Row) (k : ℕ) (f : Family) : Family :=
  (Std.HashSet.ofList (f.map (advance p c k) ++ f.map (advance p c (k + 4)))).toList

/-- Count the targets requiring several shortest routes and check their minimum cover sizes. -/
private def routes : IO Unit := do
  let mut seen := (∅ : Std.HashSet Row).insert identityRow
  let mut front := (∅ : Std.HashMap Row (List Family)).insert identityRow [[zeroRow]]
  let mut single := 0
  let mut several := #[0, 0]
  let mut depth := 0
  while !front.isEmpty do
    depth := depth + 1
    let mut next : Std.HashMap Row (List Family) := ∅
    for (p, fs) in front do
      for c in cycles do
        for k in [1, 2, 3] do
          let q := move p c k
          if seen.contains q then continue
          next := next.insert q (fs.map (extend p c k) ++ next.getD q [])
    for (q, fs) in next do
      seen := seen.insert q
      if fs.any (·.length == 64) then
        single := single + 1
      else if (Std.HashSet.ofList fs.flatten).size == 64 then
        let distinct := (fs.map fun f ↦ f.toArray.qsort).eraseDups
        unless distinct.length == 3 && (depth == 7 || depth == 8) do
          throw <| IO.userError s!"Unexpected families at {q}"
        for a in distinct do
          for b in distinct do
            if (Std.HashSet.ofArray (a ++ b)).size == 64 then
              throw <| IO.userError s!"Two families suffice at {q}"
        several := several.modify (depth - 7) (· + 1)
    front := next
  unless (seen.size, single, several) == (5040, 2441, #[12, 20]) do
    throw <| IO.userError "Unexpected shortest-route census"
  IO.println s!"{seen.size} permutations, {single} with one spanning shortest route"
  IO.println s!"Counts requiring three routes at seven and eight blocks are {several}"

-- All words of at most seven individual turns from either end. No reduction is needed.
private def halves (start : Row) : Std.HashMap Row (List (Row × ℕ)) := Id.run do
  let mut out : Std.HashMap Row (List (Row × ℕ)) := ∅
  let mut front := #[(start, zeroRow)]
  for d in [0:8] do
    let mut next := #[]
    for (p, t) in front do
      out := out.insert p ((t, d) :: out.getD p [])
      if d == 7 then continue
      for c in cycles do
        for k in [1, 7] do
          next := next.push (move p c k, advance p c k t)
    front := next
  return out

/-- Join at equal middle positions, subtracting ticks on the reversed half. -/
private def turns : IO Unit := do
  let back := halves #[5, 1, 2, 3, 4, 6, 0]
  let mut cost : Std.HashMap Row ℕ := ∅
  for (p, forward) in halves identityRow do
    for (t, d) in forward do
      for (u, e) in back.getD p [] do
        let v := t.zipWith (fun a b ↦ (a + 8 - b) % 8) u
        cost := cost.insert v (min (d + e) (cost.getD v 15))
  let mut counts := Array.replicate 15 0
  for (_, d) in cost do
    counts := counts.modify d (· + 1)
  unless counts == #[0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 22, 0, 32, 0, 7] do
    throw <| IO.userError s!"Unexpected turn costs {counts}"
  IO.println s!"Counts by minimum turn length from zero through fourteen are {counts}"

#eval routes
#eval turns

end Search

end TDCSG.SpinWordsReview
