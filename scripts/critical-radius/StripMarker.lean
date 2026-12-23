/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.CriticalRadius.StripMarkerLift
import TDCSG.CriticalRadius.StripMarkerGap

/-!
# Endpoint checks for strip markers

After building both imports, run `lake env lean scripts/critical-radius/StripMarker.lean`.
-/

open TDCSG.CriticalRadius TDCSG.CriticalRadius.StripMarker

namespace StripMarkerChecks

private def cut (n : ℤ) (i : ℤ) (_ _ : Unit) : Prop := i ≠ 0 ∧ i ≠ n

-- Two missing edges suffice in width one for every positive separation.
example (n : ℤ) (hn : 0 < n) :
    ∃ x ∈ ({(0, ()), (n, ())} : Finset (ℤ × Unit)), (component (cut n) x).Finite := by
  have h : Chain (cut n) := ⟨fun _ _ ↦ Subsingleton.elim .., fun _ _ ↦ Subsingleton.elim ..⟩
  apply h.finite_component
  · simp [Terminal, cut]
  · simp [hn.ne]

-- One missing edge leaves two infinite components. In particular, the strict
-- inequality on the number of missing edges cannot be relaxed.
example (x : ℤ × Unit) : (component (cut 0) x).Infinite := by
  intro hf
  have hx : x ∈ component (cut 0) x := Relation.ReflTransGen.refl
  rcases le_or_gt x.1 0 with h | h
  · obtain ⟨y, hy, hmin⟩ := Set.exists_min_image _ Prod.fst hf ⟨x, hx⟩
    have hle : y.1 ≤ x.1 := hmin x hx
    have e : Step (cut 0) (y.1 - 1, ()) y := by simp [Step, cut]; omega
    have := hmin (y.1 - 1, ()) (Relation.ReflTransGen.tail hy (.inr e))
    change y.1 ≤ y.1 - 1 at this
    omega
  · obtain ⟨y, hy, hmax⟩ := Set.exists_max_image _ Prod.fst hf ⟨x, hx⟩
    have hle : x.1 ≤ y.1 := hmax x hx
    have e : Step (cut 0) y (y.1 + 1, ()) := by simp [Step, cut]; omega
    have := hmax (y.1 + 1, ()) (Relation.ReflTransGen.tail hy (.inl e))
    change y.1 + 1 ≤ y.1 at this
    omega

-- A total, nonidentity permutation always permits unbounded motion.
example (x : ℤ × Bool) :
    (component (fun _ a b ↦ b = !a) x).Infinite :=
  infinite_of_full (link := fun _ a b ↦ b = !a) (fun _ a ↦ ⟨!a, rfl⟩) x

-- Above the contact of the two circles at (0, 1), use the exact increased square.
example (t : ℝ) (ht : 0 < t) : Gap (-1) 1 (1 + t) (2 + t ^ 2) := by
  have ha : dist (linePoint 0 1) (-1) = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), dist_linePoint_sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hb : dist (linePoint 0 1) 1 = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), dist_linePoint_sq, Real.sq_sqrt (by norm_num)]
    norm_num
  simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using
    gap_of_opposing (d := -1) (by norm_num) (by norm_num) ha hb (by norm_num) ht

#print axioms Chain.to_terminal
#print axioms Chain.finite_component
#print axioms Chain.finite_of_infinite_defects
#print axioms infinite_of_full
#print axioms comparison
#print axioms chain_of_comparison
#print axioms finite_lift
#print axioms Chain.finite_lift_of_infinite_defects
#print axioms gap_of_opposing
#print axioms exists_gap_direction

end StripMarkerChecks
