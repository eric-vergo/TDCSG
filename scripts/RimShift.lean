/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Physical rim checks with a hidden cyclic origin
-/

namespace RimShiftChecks

open TDCSG.Smoothing.Horseshoe TDCSG.Smoothing.Horseshoe.Rim
open TDCSG.Smoothing.Horseshoe.Rim.Deletion
open TDCSG.Smoothing.Horseshoe.Rim.RimShift

noncomputable section

private abbrev L := Deletion.Letter Bool

private def a : L := (false, true, true)
private def b : L := (true, true, true)
private def z : L := (true, false, false)
private def u : List L := [a, a, z, z, b, b]
private def v : List L := [a, a, a, z, b, b]
private def x : List L := u ++ z :: v
private def y : List L := v ++ z :: u

theorem legal :
    Guard a b x ∧ Guard a b y ∧ ¬Next largeStay b a ∧
      x.IsChain (Next largeStay) ∧ y.IsChain (Next largeStay) := by
  exact ⟨⟨[z, z, b, b, z, a, a, a, z], rfl⟩, ⟨[a, z, b, b, z, a, a, z, z], rfl⟩,
    by decide, by decide, by decide⟩

/-- Both weights agree as integers for every numbering of the eight symbols. -/
theorem equal_weight (e : L ≃ Fin (Fintype.card L)) :
    let := LinearOrder.lift' e e.injective
    weight (rise (x ++ [b])) = weight (rise (y ++ [b])) := by
  let := LinearOrder.lift' e e.injective
  have ht := swap_weight (u := u) (v := v) (a := a) (b := b) rfl rfl rfl rfl z
  have he : (rise (z :: (v ++ [z]))).count true = (rise (z :: (u ++ [z]))).count true := by
    simp [v, u, rise, List.count_cons]
    omega
  rw [he, show u.length = v.length by rfl] at ht
  exact Nat.add_right_cancel ht

theorem same_tag (e : L ≃ Fin (Fintype.card L)) : tag e b 12 x = tag e b 12 y := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · let f := fun c ↦ (e c).val
    have he : ((x ++ [b]).map f).sum = ((y ++ [b]).map f).sum := by
      simp only [x, y, List.map_append, List.map_cons, List.sum_cons, List.sum_append]
      omega
    exact congrArg (· % Fintype.card L) he
  · exact congrArg (· % 14) (equal_weight e)

theorem rival_seams : ¬Collision x y ∧ Clash x y := by
  refine ⟨?_, 6, by decide, 6, by decide, 6, rfl⟩
  rintro ⟨i, hi, j, hj, h⟩
  have he := checksum_unique _ (rfl : (x ++ [b]).length = 13 + 1)
    (rfl : (y ++ [b]).length = 13 + 1) (same_tag (Fintype.equivFin L))
    ⟨i, by simp; omega, j, by simp; omega, by
      rw [List.eraseIdx_append_of_lt_length hi, List.eraseIdx_append_of_lt_length hj, h]⟩
  exact (by decide : x ≠ y) (List.append_cancel_right he)

/-- The words arise on the physical layer. No pair of losses hides all differences in the
original order, but some losses followed by a relative cyclic shift do. -/
theorem physical {h ε : ℝ} {n : ℕ} (hh : 0 < h) (hs : h ≤ 1 / 10000)
    (hl : 73 * h / 100 ≤ ε) (hu : ε ≤ 76 * h / 100) (hn : n ≠ 0) :
    ∃ p ∈ layer h, ∃ q ∈ layer h, p ≠ q ∧
      (∀ i j : Fin 13, ∃ k : Fin 12,
        ε < dist ((word 1 n h)^[(i.succAbove k).val] p)
          ((word 1 n h)^[(j.succAbove k).val] q)) ∧
      ∃ (i j : Fin 13) (t : ℕ), ∀ k : Fin 12,
        dist ((word 1 n h)^[(i.succAbove ⟨(k.val+t)%12, Nat.mod_lt _ k.pos⟩).val] p)
          ((word 1 n h)^[(j.succAbove k).val] q) ≤ ε := by
  obtain ⟨e, hc⟩ := calibrated_intermediate hh hs hl hu hn
  obtain ⟨B, _, hB, hb⟩ := all_records hc (full_intermediate hh hs hl hu hn) 12
  obtain ⟨p, hp⟩ := hb x ((hB x).mpr ⟨rfl, legal.2.2.2.1⟩)
  obtain ⟨q, hq⟩ := hb y ((hB y).mpr ⟨rfl, legal.2.2.2.2⟩)
  refine ⟨_, (e p).property, _, (e q).property, ?_, ?_, (clash_iff hc p q 12).mp ?_⟩
  · intro he
    have ht := e.injective (show e p = e q from Subtype.ext he)
    exact (by decide : x ≠ y) (by rw [← hp, ← hq, ht])
  · intro i j
    by_contra! hno
    exact rival_seams.1 (by rw [← hp, ← hq]; exact (hc.collision_iff p q 12).mpr ⟨i, j, hno⟩)
  · rw [hp, hq]
    exact rival_seams.2

theorem prime_intermediate :
    ∃ A, RimShift.Separated (1 / 10000) (73 / 1000000) 7 17 A ∧ 104069829 ≤ A.card := by
  have h := RimShift.intermediate_bounds (h := 1 / 10000) (ε := 73 / 1000000) (n := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨A, ha, hc⟩ := h.prime (m := 11) (by decide)
  exact ⟨A, ha, by norm_num at hc; omega⟩

theorem prime_fine :
    ∃ A, RimShift.Separated (1 / 10000) (1 / 80000) 7 17 A ∧ 1651634717 ≤ A.card := by
  have h := RimShift.fine_bounds (h := 1 / 10000) (ε := 1 / 80000) (n := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨A, ha, hc⟩ := h.prime (m := 11) (by decide)
  exact ⟨A, ha, by norm_num at hc; omega⟩

theorem composite_intermediate :
    ∃ A, RimShift.Separated (1 / 10000) (76 / 1000000) 7 14 A ∧ 45038 ≤ A.card := by
  have h := RimShift.intermediate_bounds (h := 1 / 10000) (ε := 76 / 1000000) (n := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨A, ha, hc⟩ := h.1 8
  rw [show Nat.totient (8+8) = 8 by decide] at hc
  exact ⟨A, ha, by norm_num at hc; omega⟩

theorem closed_fine :
    ∃ A, RimShift.Separated (1 / 10000) (1 / 80000) 7 5 A ∧
      RimShift.Closed id (1 / 10000) (1 / 80000) 7 5 A ∧ 31 ≤ A.card := by
  have h := RimShift.fine_bounds (h := 1 / 10000) (ε := 1 / 80000) (n := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  obtain ⟨A, ha, hcl, hc⟩ := h.2.1 4
  exact ⟨A, ha, hcl, by norm_num at hc; omega⟩

/-- The two alternative internal paths for the written counting argument. -/
def Detour {α : Type} (R : α → α → Prop) : Prop :=
  ∃ c d, c ≠ d ∧ R c c ∧ R c d ∧ R d c

theorem detours : Detour (Next largeStay) ∧ Detour (Next id) := by
  exact ⟨⟨(false, false, false), (true, false, false), by decide⟩,
    ⟨(false, some false, some false), (false, some true, some true), by decide⟩⟩

#print axioms detours
#print axioms clash_iff
#print axioms corrects_iff
#print axioms cuts
#print axioms swap_weight
#print axioms exchange
#print axioms guarded
#print axioms all_records
#print axioms RimShift.realize
#print axioms RimShift.lower
#print axioms closed_lower
#print axioms RimShift.intermediate_bounds
#print axioms RimShift.fine_bounds
#print axioms RimShift.Bounds.prime
#print axioms legal
#print axioms equal_weight
#print axioms same_tag
#print axioms rival_seams
#print axioms physical
#print axioms prime_intermediate
#print axioms prime_fine
#print axioms composite_intermediate
#print axioms closed_fine

end

end RimShiftChecks
