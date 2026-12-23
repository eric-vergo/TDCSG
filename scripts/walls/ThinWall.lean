/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Public checks for simultaneous fivefold walls -/

open Set Metric TDCSG TDCSG.ThinWall TDCSG.CriticalRadius
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

namespace ThinWallChecks

/-- One wall, a surviving zero, and every supercritical radius. The bank width
is unbounded over the anchors, even though no anchor permits a simple ray. -/
theorem zero_banks :
    ∃ D : Set ℂ, IsClosed D ∧ IsNowhereDense D ∧ (0 : ℂ) ∉ D ∧
      ∀ r : ℝ, criticalRadius 5 < r →
        (∀ m : ℕ, 0 < m → ∃ a ∈ orbit 5 5 r r 0 ∩ ball 0 1,
          a ∉ D ∧ Bank (component 5 r D a ∩ ball 0 1) m) ∧
        ∀ a ∈ orbit 5 5 r r 0, (component 5 r D a).Finite ∧
          ¬ ∃ f : ℕ → ℂ, Function.Injective f ∧ ∀ i, f i ∈ component 5 r D a := by
  obtain ⟨D, hc, hn, hz, -, hb⟩ := bank_separation 0
  refine ⟨D, hc, hn, hz, fun r hr ↦ ?_⟩
  obtain ⟨hm, hf⟩ := hb r hr
    (Supercritical.five_critical_coexistence.1.mono (orbit_mono 5 5 hr.le hr.le 0))
  refine ⟨hm 1 one_pos, fun a ha ↦ ?_⟩
  have h := (hf a ha).1.subset (subset_iUnion (fun s ↦ component 5 s D a) r)
  exact ⟨h, fun ⟨_, hi, hs⟩ ↦ infinite_range_of_injective hi
    (h.subset (range_subset_iff.mpr hs))⟩

private def laps : ℕ → List Letter
  | 0 => []
  | n + 1 => .a :: .aInv :: laps n

private theorem safe_cons {D : Set ℂ} {a : ℂ} {u : List Letter} {l : Letter} {r : ℝ}
    (ha : a ∉ D) (h : Safe 5 r D (l.perm 5 r a) u) : Safe 5 r D a (l :: u) := by
  rintro (_ | ⟨k, v⟩) ⟨w, hw⟩
  · exact ha
  · obtain ⟨rfl, he⟩ := List.cons.inj hw
    exact h v ⟨w, he⟩

/-- A two-letter return can repeat arbitrarily often inside a finite component.
The wall still works on every orbit from a prescribed sequence of seeds. -/
theorem repeated_return (s : ℕ → ℂ) (r : ℝ) :
    ∃ D : Set ℂ, IsClosed D ∧ IsNowhereDense D ∧
      (∀ n, Safe 5 r D 0 (laps n)) ∧ (component 5 r D 0).Finite ∧
      ∀ i, ∀ a ∈ orbit 5 5 r r (s i), (component 5 r D a).Finite := by
  obtain ⟨D, hc, hn, hd, -, hf⟩ := exists_common_wall ((countable_range s).insert 0)
    ((finite_singleton (Letter.a.perm 5 r 0)).insert 0)
  refine ⟨D, hc, hn, ?_, (hf 0 (mem_insert ..) r 0 (mem_orbit_self ..)).subset
    (subset_iUnion (fun t ↦ component 5 t D 0) r), fun i a ha ↦
      (hf _ (mem_insert_of_mem _ (mem_range_self i)) r a ha).subset
        (subset_iUnion (fun t ↦ component 5 t D a) r)⟩
  have hz : (0 : ℂ) ∉ D := disjoint_right.mp hd (mem_insert ..)
  have ha : Letter.a.perm 5 r 0 ∉ D := disjoint_right.mp hd (mem_insert_of_mem _ rfl)
  intro n
  induction n with
  | zero => simpa [laps, Safe, applyWord]
  | succ n ih =>
    apply safe_cons hz
    apply safe_cons ha
    change Safe 5 r D ((permA 5 r).symm (permA 5 r 0)) (laps n)
    rw [Equiv.symm_apply_apply]
    exact ih

/-- Near zero the same censor leaves an infinite orbit intact at any given
supercritical radius. -/
theorem nearby (D : Set ℂ) (hD : IsNowhereDense D) (r : ℝ) (hr : criticalRadius 5 < r) :
    ∃ x ∈ ball (0 : ℂ) 1, (component 5 r D x).Infinite := by
  obtain ⟨x, hx, he, hi, -⟩ := exists_uncut hD.isMeagre hr one_pos
  exact ⟨x, hx, he.symm ▸ hi⟩

#print axioms exists_barrier
#print axioms finite_components
#print axioms walls_lines
#print axioms exists_wall
#print axioms exists_protected_wall
#print axioms exists_common_wall
#print axioms exists_countable_wall
#print axioms residual_uncut
#print axioms exists_uncut
#print axioms bank_separation
#print axioms zero_banks
#print axioms repeated_return
#print axioms nearby

end ThinWallChecks
