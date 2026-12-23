/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6
-/
import TDCSG.Physics.RouteOverlapData
import TDCSG.Physics.RouteOverlapRecovery
import Mathlib.Tactic

open scoped Matrix ComplexConjugate
open TDCSG.Physics.RouteOverlap TDCSG.Physics.RouteOverlap.Data
open TDCSG.Physics.LossCirculation.Data
open TDCSG.Five.GoldenTransfer

#print axioms compression_of_exact
#print axioms scalar_overlap_iff
#print axioms card_le_of_exact
#print axioms card_lt_of_nonscalar
#print axioms rank_add_twice_card_le_of_nilpotent
#print axioms card_le_of_involution
#print axioms exists_routeOf_iff
#print axioms decoded_of_disjoint
#print axioms decoded_of_same_image
#print axioms flagged_entries
#print axioms exact_of_orthogonal_images
#print axioms exact_of_disjoint_restriction
#print axioms exact_of_same_image
#print axioms exact_of_supplied_route

private def path (r : Bool) (i : Fin 9) : Fin 18 :=
  if r then (if i = 2 then 0 else ⟨9 + i.val, by omega⟩) else ⟨i.val, by omega⟩

private theorem path_injective (r : Bool) : Function.Injective (path r) := by
  cases r
  · decide
  · decide

private theorem path_collision : path false 0 = path true 2 := by decide

private theorem path_only (x y : Fin 9) :
    path false x = path true y → x = 0 ∧ y = 2 :=
  (by decide : ∀ x y, path false x = path true y → x = 0 ∧ y = 2) x y

private def loop (r : Bool) (i : Fin 9) : Fin 18 :=
  if r && i ≠ 4 then ⟨9 + i.val, by omega⟩ else ⟨i.val, by omega⟩

private theorem loop_injective (r : Bool) : Function.Injective (loop r) := by
  cases r <;> decide

private theorem loop_only (x y : Fin 9) :
    loop false x = loop true y → x = 4 ∧ y = 4 :=
  (by decide : ∀ x y, loop false x = loop true y → x = 4 ∧ y = 4) x y

private def original (r : Bool) (i : Fin 9) : Fin 18 :=
  if r then ⟨9 + i.val, by omega⟩ else ⟨i.val, by omega⟩

private theorem original_injective (r : Bool) : Function.Injective (original r) := by
  cases r <;> decide

private def reversal (r : Bool) (i : Fin 9) : Fin 9 := if r then i.rev else i

private theorem reversal_injective (r : Bool) : Function.Injective (reversal r) := by
  cases r
  · decide
  · decide

private def orbit (i : Fin 9) : Fin 5 := ⟨min i.val (8 - i.val), by omega⟩

private def representative (j : Fin 5) : Fin 9 := ⟨j.val, by omega⟩

private theorem orbit_representative (x : Fin 9) :
    representative (orbit x) = x ∨ representative (orbit x) = x.rev :=
  (by decide : ∀ x, representative (orbit x) = x ∨ representative (orbit x) = x.rev) x

section

variable {D P I : Type*} [Fintype D] [Fintype P] [Fintype I] [DecidableEq I]

example (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0) (encode : P → Matrix (Fin 9) I ℂ)
    (present : ∃ p, encode p ≠ 0) (decode : D → Matrix I (Fin 18) ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1) (h : Exact path a encode decode) :
    Fintype.card I ≤ 8 := by
  have upper := card_lt_of_nonscalar path path_injective a ha encode present decode complete h
    (nonscalar_of_collision path (by decide) path_collision)
  simpa using (Nat.le_of_lt_succ upper)

example (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0) (encode : P → Matrix (Fin 9) I ℂ)
    (present : ∃ p, encode p ≠ 0) (decode : D → Matrix I (Fin 9) ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1) (h : Exact reversal a encode decode) :
    Fintype.card I ≤ 5 := by
  simpa using card_le_of_involution reversal reversal_injective Fin.rev Fin.rev_rev
    (fun x ↦ by simp [reversal]) orbit representative orbit_representative a ha encode present
    decode complete h

example (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0) (encode : P → Matrix (Fin 9) I ℂ)
    (present : ∃ p, encode p ≠ 0) (decode : D → Matrix I (Fin 18) ℂ)
    (complete : ∑ d, (decode d)ᴴ * decode d = 1) (h : Exact loop a encode decode) :
    Fintype.card I ≤ 8 := by
  have upper := card_lt_of_nonscalar loop loop_injective a ha encode present decode complete h
    (nonscalar_of_loop loop (x := 4) (y := 0) (by decide) (by decide))
  simpa using (Nat.le_of_lt_succ upper)

end

example (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1) (ρ : Matrix (Fin 8) (Fin 8) ℂ)
    (x y : Fin 8) :
    let k := fun r ↦ path r ∘ (0 : Fin 9).succAbove
    (∑ r, TDCSG.Physics.HiddenLocation.packed a (fun _ _ ↦ ()) k ρ (k r x) (k r y)) = ρ x y := by
  dsimp only
  apply decoded_of_disjoint _ _ _ a ha
  · exact fun r ↦ (path_injective r).comp (0 : Fin 9).succAboveEmb.injective
  · exact disjoint_restriction_of_single path 0 2 path_only _ (Fin.succAbove_ne 0)

private def symmetric (w : ℂ) : Matrix (Fin 9) (Fin 5) ℂ :=
  Matrix.of fun x j ↦ if orbit x = j then (if x = 4 then 1 else w) else 0

private theorem symmetric_gram (w : ℂ) (hw : star w * w = (1 / 2 : ℂ)) :
    (symmetric w)ᴴ * symmetric w = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 4
    · subst i
      rw [Finset.sum_eq_single (4 : Fin 9)]
      · simp [symmetric, show orbit 4 = 4 by decide]
      · intro x _ hx
        have h := (by decide : ∀ x : Fin 9, orbit x = 4 → x = 4) x
        simp [symmetric, mt h hx]
      · simp
    · let u := representative i
      let v := u.rev
      have hva : v ≠ u := (by decide : ∀ i : Fin 5, i ≠ 4 →
        (representative i).rev ≠ representative i) i hi
      have hu : orbit u = i := (by decide : ∀ i : Fin 5, orbit (representative i) = i) i
      have hv : orbit v = i := (by decide : ∀ i : Fin 5,
        orbit (representative i).rev = i) i
      have hu₄ : u ≠ 4 := fun h ↦ hi (hu.symm.trans (h ▸ (by decide : orbit 4 = 4)))
      have hv₄ : v ≠ 4 := fun h ↦ hi (hv.symm.trans (h ▸ (by decide : orbit 4 = 4)))
      have hsupport (x : Fin 9) (hx : orbit x = i) : x = u ∨ x = v := by
        exact (by decide : ∀ i : Fin 5, ∀ x : Fin 9, orbit x = i →
          x = representative i ∨ x = (representative i).rev) i x hx
      rw [← Finset.sum_subset (Finset.subset_univ ({v, u} : Finset (Fin 9)))]
      · rw [Finset.sum_insert (Finset.notMem_singleton.mpr hva), Finset.sum_singleton]
        simp only [symmetric, Matrix.of_apply, hu, hv, hu₄, hv₄, ite_true, ite_false, eq_self]
        change star w * w + star w * w = 1
        rw [hw]
        norm_num
      · intro x _ hx
        have hne : orbit x ≠ i := by
          intro he
          rcases hsupport x he with h | h <;> simp [h] at hx
        simp [symmetric, hne]
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : orbit x = i
    · simp [symmetric, hx, hij]
    · simp [symmetric, hx]

private theorem symmetric_packing (w : ℂ) :
    write (reversal true) * symmetric w = write (reversal false) * symmetric w := by
  ext y j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single y.rev, Finset.sum_eq_single y]
  · have hy : orbit y.rev = orbit y := (by decide : ∀ x : Fin 9, orbit x.rev = orbit x) y
    have hm : (y.rev = 4) = (y = 4) := (by decide : ∀ x : Fin 9, (x.rev = 4) = (x = 4)) y
    simp [write_apply, reversal, symmetric, hy, hm]
  · intro x _ hx
    simp [write_apply, reversal, hx]
  · simp
  · intro x _ hx
    have hn : x.rev ≠ y := fun he ↦ hx (by simpa using congrArg Fin.rev he)
    simp [write_apply, reversal, hn]
  · simp

example (w : ℂ) (hw : star w * w = (1 / 2 : ℂ))
    (a : Bool → ℂ) (ha : ∑ r, star (a r) * a r = 1) (ρ : Matrix (Fin 5) (Fin 5) ℂ) :
    let V := write (reversal false) * symmetric w
    Vᴴ * (∑ r, (a r • (write (reversal r) * symmetric w)) * ρ *
        (a r • (write (reversal r) * symmetric w))ᴴ) * V = ρ :=
  decoded_of_same_image reversal (reversal_injective false) (symmetric w) (symmetric_gram w hw)
    (symmetric_packing w) a ha ρ

section

variable (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)

example : ∃ decode : Bool ⊕ Fin 18 → Matrix (Fin 8) (Fin 18) ℂ,
    (∑ d, (decode d)ᴴ * decode d = 1) ∧
      Exact path a (fun _ : Unit ↦ write (0 : Fin 9).succAbove) decode :=
  exact_of_disjoint_restriction path path_injective (0 : Fin 9).succAbove
    (0 : Fin 9).succAboveEmb.injective
    (disjoint_restriction_of_single path 0 2 path_only _ (Fin.succAbove_ne 0)) a ha

example : ∃ decode : Bool ⊕ Fin 18 → Matrix (Fin 8) (Fin 18) ℂ,
    (∑ d, (decode d)ᴴ * decode d = 1) ∧
      Exact loop a (fun _ : Unit ↦ write (4 : Fin 9).succAbove) decode :=
  exact_of_disjoint_restriction loop loop_injective (4 : Fin 9).succAbove
    (4 : Fin 9).succAboveEmb.injective
    (disjoint_restriction_of_single loop 4 4 loop_only _ (Fin.succAbove_ne 4)) a ha

example : ∃ decode : Bool ⊕ Fin 18 → Matrix (Fin 9) (Fin 18) ℂ,
    (∑ d, (decode d)ᴴ * decode d = 1) ∧ Exact original a (fun _ : Unit ↦ 1) decode := by
  have hdisj : Disjoint (Set.range (original false ∘ id)) (Set.range (original true ∘ id)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, he⟩
    exact (by decide : ∀ x y, original true y ≠ original false x) x y he
  have hid : write (id : Fin 9 → Fin 9) = 1 := by
    ext x y
    simp [write_apply, Matrix.one_apply, eq_comm]
  simpa only [hid] using exact_of_disjoint_restriction original original_injective id
    Function.injective_id hdisj a ha

example : ∃ decode : Unit ⊕ Fin 9 → Matrix (Fin 9) (Fin 9) ℂ,
    (∑ d, (decode d)ᴴ * decode d = 1) ∧ Exact (fun _ ↦ id) a (fun _ : Unit ↦ 1) decode :=
  exact_of_same_image (fun _ ↦ id) Function.injective_id 1 (by simp) rfl a ha

example : ∃ A : Matrix (Fin 9) (Fin 5) ℂ, Aᴴ * A = 1 ∧
    ∃ decode : Unit ⊕ Fin 9 → Matrix (Fin 5) (Fin 9) ℂ,
      (∑ d, (decode d)ᴴ * decode d = 1) ∧ Exact reversal a (fun _ : Unit ↦ A) decode := by
  let w : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℝ)
  have hw : star w * w = (1 / 2 : ℂ) := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2))
    simpa [w] using h
  exact ⟨symmetric w, symmetric_gram w hw,
    exact_of_same_image reversal (reversal_injective false) (symmetric w)
      (symmetric_gram w hw) (symmetric_packing w) a ha⟩

example : ∃ decode : Bool ⊕ (Bool × Fin 9) → Matrix (Fin 9) (Bool × Fin 9) ℂ,
    (∑ d, (decode d)ᴴ * decode d = 1) ∧
      Exact (fun r x ↦ (r, reversal r x)) a (fun _ : Unit ↦ 1) decode :=
  exact_of_supplied_route reversal reversal_injective a ha

end

private def checkPacking (cell : Array Row) (label : String)
    (order : Array Nat) (expected : Array (Nat × Nat)) : IO Unit := do
  unless validOrder 1369 order do
    throw (IO.userError s!"{label}: invalid survivor permutation")
  let pairs := coincidences cell order
  unless pairs == expected do
    throw (IO.userError s!"{label}: unexpected coincidences {repr pairs}")
  let negative := cell.map (fun row ↦ pack order row.keptMinus)
  unless (negative.foldl (fun (seen : Std.HashSet ByteArray) b ↦ seen.insert b) {}).size == 9 do
    throw (IO.userError s!"{label}: repeated negative-route word")
  let joint := (cell.map Row.keptPlus ++ negative).foldl
    (fun (seen : Std.HashSet ByteArray) word ↦ seen.insert word) {}
  unless joint.size == 18 - expected.size do
    throw (IO.userError s!"{label}: unexpected joint packed image cardinality {joint.size}")
  IO.println s!"{label}: {repr pairs}, {joint.size} distinct packed words"

def main : IO Unit := do
  let .ok cell := trainingCell | throw (IO.userError "Missing frozen training cell")
  let some first := cell[0]? | throw (IO.userError "Missing first row")
  let some third := cell[2]? | throw (IO.userError "Missing third row")
  let some middle := cell[4]? | throw (IO.userError "Missing middle row")
  unless cell.size == 9 && cell.all (fun row ↦
      row.lostPlus == first.lostPlus && row.lostMinus == first.lostMinus &&
        row.keptPlus.size == 1369 && row.keptMinus.size == 1369) do
    throw (IO.userError "Erased words or survivor lengths disagree")
  let positive := cell.foldl (fun (seen : Std.HashSet ByteArray) row ↦ seen.insert row.keptPlus) {}
  let whole := cell.foldl (fun (seen : Std.HashSet ByteArray) row ↦ seen.insert row.whole) {}
  unless positive.size == 9 && whole.size == 9 do
    throw (IO.userError "Repeated positive-route word or input word")
  IO.println s!"Frozen cell centres: {repr (cell.map (address ·.centre))}"
  checkPacking cell "original order" (Array.range 1369) #[]
  checkPacking cell "single directed edge" (align third.keptMinus first.keptPlus) #[(0, 2)]
  checkPacking cell "single loop" (align middle.keptMinus middle.keptPlus) #[(4, 4)]
  checkPacking cell "identical route embeddings"
    (alignColumns 1369 (cell.map Row.keptMinus) (cell.map Row.keptPlus))
    ((Array.range 9).map fun x ↦ (x, x))
  checkPacking cell "reversal" (Array.range 1369).reverse
    ((Array.range 9).map fun x ↦ (x, 8 - x))
