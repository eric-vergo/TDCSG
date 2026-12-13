/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.FoldKnillLaflamme
public import TDCSG.Walls.FoldStabilizer
public import TDCSG.Walls.FoldSyndrome

/-!
# The radius threshold for point codes against unknown disk permutations

Target `exists_point_code_iff`: for positive radius and at least two logical symbols,
there is a point code in the closed disk union satisfying the Knill–Laflamme equations
for all disk permutations iff the radius is strictly below `necklaceRadius 5`.
-/

@[expose] public section

open Metric TDCSG.Supercritical

namespace TDCSG.Five.FoldKnillLaflamme

/-- An alphabet of two or more sites in the closed disk union corrects all unknown disk
permutations at every positive radius strictly less than the necklace radius. -/
theorem exists_point_code_iff {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 2 ≤ N) :
    (∃ P : Fin N → ℂ, (∀ i, P i ∈ closedUnion r) ∧ KL (r := r) P) ↔
      r < necklaceRadius 5 := by
  have : NeZero N := ⟨by omega⟩
  constructor
  · rintro ⟨P, hmem, hkl⟩
    by_contra! hneck
    obtain ⟨hd, hs⟩ := (kl_iff_disjoint_orbits_and_same_stabilizers P 0).mp hkl
    let j : Fin N := ⟨1, by omega⟩
    have hij : (0 : Fin N) ≠ j := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    have he := stabilizer_injective hneck (hmem 0) (hmem j) (fun g ↦ hs g 0 j)
    have hm : P 0 ∈ orbit 5 5 r r (P 0) := mem_orbit_self ..
    have hm' : P 0 ∈ orbit 5 5 r r (P j) := by
      rw [he]
      exact mem_orbit_self ..
    exact Set.disjoint_left.mp (hd hij) hm hm'
  · intro hneck
    obtain ⟨P, hP, hs⟩ := exists_common_syndrome_zero hr hneck N
    exact ⟨P, fun i ↦ Or.inl (ball_subset_closedBall (hP i)), (kl_iff_common_syndrome P 0).mpr hs⟩

end TDCSG.Five.FoldKnillLaflamme

end
