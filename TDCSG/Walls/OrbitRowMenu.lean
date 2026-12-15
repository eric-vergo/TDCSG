/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.OrbitRowBasic

/-!
# Finite menus of strict tests for compact families of rows
-/

public section

open Set Metric
open TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Walls.StarModel

namespace TDCSG.Walls.OrbitRow

local notation "R" => criticalRadius 5
local notation "T" => seedThreshold 5

/-- A single finite menu works on any compact set of pairs away from the
diagonal, using only sites outside an erasure with arbitrarily large holes. -/
theorem exists_strict_menu_outside {K : Set ((ℝ × ℂ) × (ℝ × ℂ))} (hc : IsCompact K)
    (hk : ∀ p ∈ K, R < p.1.1 ∧ R < p.2.1 ∧ p.1 ≠ p.2)
    {E : Set ℂ} (hE : ¬ RelativelyDense E) :
    ∃ n : ℕ, ∃ a : Fin n → Label, (∀ l, weight (a l) = 0 ∧ internal (a l) ∉ E) ∧
      ∀ p ∈ K, ∃ l,
        (T (2 * proj (a l) - p.1.2) < p.1.1 ∧ p.2.1 < T (2 * proj (a l) - p.2.2)) ∨
        (T (2 * proj (a l) - p.2.2) < p.2.1 ∧ p.1.1 < T (2 * proj (a l) - p.1.2)) := by
  let A := {a : Label // weight a = 0 ∧ internal a ∉ E}
  let U (a : A) := {p : (ℝ × ℂ) × (ℝ × ℂ) |
    (T (2 * proj a - p.1.2) < p.1.1 ∧ p.2.1 < T (2 * proj a - p.2.2)) ∨
    (T (2 * proj a - p.2.2) < p.2.1 ∧ p.1.1 < T (2 * proj a - p.1.2))}
  have ho (a : A) : IsOpen (U a) := by
    have h (f : (ℝ × ℂ) × (ℝ × ℂ) → ℝ × ℂ) (hf : Continuous f) :
        Continuous (fun p ↦ T (2 * proj a - (f p).2)) :=
      continuous_threshold.comp (continuous_const.sub hf.snd)
    exact ((isOpen_lt (h _ continuous_fst) continuous_fst.fst).inter
      (isOpen_lt continuous_snd.fst (h _ continuous_snd))).union
      ((isOpen_lt (h _ continuous_snd) continuous_snd.fst).inter
        (isOpen_lt continuous_fst.fst (h _ continuous_fst)))
  have hsub : K ⊆ ⋃ a, U a := by
    intro p hp
    obtain ⟨hr, hs, hne⟩ := hk p hp
    obtain ⟨a, ha, hout, ht⟩ := exists_strict_test_outside hr hs hne hE
    exact mem_iUnion.mpr ⟨⟨a, ha, hout⟩, ht⟩
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover U ho hsub
  refine ⟨F.card, fun l ↦ (F.equivFin.symm l).val.val,
    fun l ↦ (F.equivFin.symm l).val.property, fun p hp ↦ ?_⟩
  obtain ⟨a, ha, h⟩ := mem_iUnion₂.mp (hF hp)
  refine ⟨F.equivFin ⟨a, ha⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact h

/-- One finite list of arbitrarily distant internal labels distinguishes every
pair of different classes in a finite family of disjoint compact parameter sets. -/
theorem exists_strict_menu {ι : Type*} [Finite ι] {K : ι → Set (ℝ × ℂ)}
    (hc : ∀ i, IsCompact (K i)) (hr : ∀ i, ∀ p ∈ K i, R < p.1)
    (hd : Pairwise fun i j ↦ Disjoint (K i) (K j)) (H : ℝ) :
    ∃ n : ℕ, ∃ a : Fin n → Label, (∀ l, weight (a l) = 0 ∧ H ≤ ‖internal (a l)‖) ∧
      ∀ i j, i ≠ j → ∀ p ∈ K i, ∀ q ∈ K j, ∃ l,
        (T (2 * proj (a l) - p.2) < p.1 ∧ q.1 < T (2 * proj (a l) - q.2)) ∨
        (T (2 * proj (a l) - q.2) < q.1 ∧ p.1 < T (2 * proj (a l) - p.2)) := by
  let S := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), K i ×ˢ K j
  have hs : IsCompact S := isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦
    isCompact_iUnion fun _ ↦ (hc i).prod (hc j)
  have hk : ∀ p ∈ S, R < p.1.1 ∧ R < p.2.1 ∧ p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨i, j, hij⟩ := mem_iUnion₂.mp hp
    obtain ⟨hne, hi, hj⟩ := mem_iUnion.mp hij
    exact ⟨hr i _ hi, hr j _ hj, fun he ↦ disjoint_left.mp (hd hne) (he ▸ hi) hj⟩
  obtain ⟨n, a, ha, ht⟩ := exists_strict_menu_outside hs hk
    (not_relativelyDense_of_bounded (isBounded_ball (x := (0 : ℂ)) (r := H)))
  refine ⟨n, a, fun l ↦ ⟨(ha l).1, by simpa using (ha l).2⟩, ?_⟩
  exact fun i j h p hp q hq ↦ ht (p, q)
    (mem_iUnion₂.mpr ⟨i, j, mem_iUnion.mpr ⟨h, hp, hq⟩⟩)

end TDCSG.Walls.OrbitRow
