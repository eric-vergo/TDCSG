/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PentagridTiling
import all TDCSG.Walls.PentagridCorners
import all TDCSG.Walls.PentagridRhomb

/-!
# Unit steps are sides of detected rhombs

A midpoint of two neighbouring projections lies in a crossing dual cell.
The supporting inequalities then put both endpoints in that cell.
-/

@[expose] public section

open Complex Metric
open scoped ComplexConjugate

namespace TDCSG.Five.Label

private theorem common_crossing {u x : ℂ} {a b : Label}
    (ha : GridClosed u x a) (hb : GridClosed u x b) :
    ∃ y, GridCrossing u y ∧ GridClosed u y a ∧ GridClosed u y b := by
  let z := (1 / 2 : ℝ) • (proj a + proj b)
  obtain ⟨y, hy, hz⟩ := exists_gridCrossing_dualCell u z
  have h := dualCell_support hz x
  unfold z at h
  rw [← neg_sub y x, neg_mul, neg_re, real_smul, map_mul, conj_ofReal, map_add,
    mul_left_comm, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_add, add_re] at h
  obtain ⟨h₁, h₁'⟩ := ha.support y
  obtain ⟨h₂, h₂'⟩ := hb.support y
  exact ⟨y, hy, h₁'.mp (by linarith), h₂'.mp (by linarith)⟩

theorem GenericShift.common_rhomb {u : ℂ} (hu : GenericShift u) {z : ℂ} {i : Fin 5}
    (hz : z ∈ penroseWindow u) (hw : z + dir i ∈ penroseWindow u) :
    ∃ T ∈ rhombTiles (penroseWindow u), z ∈ T ∧ z + dir i ∈ T := by
  rw [hu.penroseWindow_eq_pentagrid] at hz hw
  obtain ⟨a, rfl, x, hx⟩ := hz
  obtain ⟨b, hb, y, hy⟩ := hw
  obtain rfl := hu.edge_lift hx hy hb
  obtain ⟨w, hw, hw'⟩ := edge_line hx hy
  have ha : GridClosed u w a := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [hw]
      exact ⟨sub_le_self _ zero_le_one, le_rfl⟩
    · exact ⟨(hw' j hj).1.le, (hw' j hj).2.le⟩
  obtain ⟨t, ht, h₁, h₂⟩ := common_crossing ha (ha.add_basis hw)
  obtain ⟨c, m, n, hmn, -, he, hs⟩ := ht.exists_gridRhomb hu
  exact ⟨dualCell u t, ⟨proj c, m, n, hmn, hs, he⟩, subset_convexHull ℝ _ ⟨a, h₁, rfl⟩,
    subset_convexHull ℝ _ ⟨_, h₂, hb⟩⟩

theorem penroseSide_common_rhomb (k : ℕ) {z : ℂ} {i : Fin 5}
    (hz : z ∈ penroseSide k) (hw : z + dir i ∈ penroseSide k) :
    ∃ T ∈ rhombTiles (penroseSide k), z ∈ T ∧ z + dir i ∈ T := by
  obtain ⟨u, hu, he⟩ := exists_generic_penroseSide k (‖z‖ + 4)
  have hz' : z ∈ closedBall (0 : ℂ) (‖z‖ + 4) := by
    rw [mem_closedBall, dist_zero_right]; linarith
  have hw' : z + dir i ∈ closedBall (0 : ℂ) (‖z‖ + 4) := by
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_add_le z (dir i), norm_dir i]
  obtain ⟨T, ht, h₁, h₂⟩ := hu.common_rhomb ((Set.ext_iff.mp he z).mp ⟨hz, hz'⟩).1
    ((Set.ext_iff.mp he (z + dir i)).mp ⟨hw, hw'⟩).1
  have hm := rhombTiles_meeting_eq (R := ‖z‖) he
  exact ⟨T, ((Set.ext_iff.mp hm T).mpr ⟨ht, z, h₁, by simp [mem_closedBall]⟩).1, h₁, h₂⟩

end TDCSG.Five.Label

end
