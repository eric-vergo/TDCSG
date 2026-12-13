/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Locus
public import TDCSG.Walls.OrbitDensity

/-!
# Closedness of the crystallographic discontinuity locus

For orders three, four and six, only finitely many unrestricted test circles
meet any bounded disk. Their union remains closed after removing the open lens.
-/

@[expose] public section

open Set Metric TDCSG.Supercritical

namespace TDCSG.Exterior

variable {n : ℕ} {r : ℝ}

/-- Bounded disks contain only finitely many unrestricted centres at crystallographic
orders. A negative auxiliary radius makes every point mobile. -/
theorem finite_centers_inter_closedBall (hn : 2 < n) (h : ¬ Admissible n n) (R : ℝ) :
    (centers n ∩ closedBall 0 R).Finite := by
  have hm (x : ℂ) : Mobile (-1) x := .inl (lt_of_lt_of_le (by norm_num) dist_nonneg)
  apply ((finite_orbit_inter_closedBall hn h (-1) (-1) R).union
    (finite_orbit_inter_closedBall hn h (-1) 1 R)).subset
  rintro _ ⟨⟨w, l, rfl⟩, hy⟩
  have hp : globalWord n w l.center ∈ orbit n (-1) l.center :=
    (mem_orbit_iff hn (hm _)).mpr ⟨hm _, w, rfl⟩
  cases l <;> first | exact .inl ⟨hp, hy⟩ | exact .inr ⟨hp, hy⟩

/-- At crystallographic orders the test circles form a locally finite family. -/
theorem locallyFinite_spheres (hn : 2 < n) (h : ¬ Admissible n n) (r : ℝ) :
    LocallyFinite (fun c : centers n ↦ sphere (c : ℂ) r) := by
  intro x
  obtain ⟨R, hR⟩ := exists_gt (dist x 0)
  refine ⟨ball 0 R, isOpen_ball.mem_nhds (mem_ball.mpr hR), ?_⟩
  apply ((finite_centers_inter_closedBall hn h (r + R)).preimage
    Subtype.val_injective.injOn).subset
  rintro c ⟨z, hz, hb⟩
  refine ⟨c.property, mem_closedBall.mpr ((dist_triangle _ z _).trans ?_)⟩
  rw [dist_comm _ z, mem_sphere.mp hz]
  exact add_le_add le_rfl (mem_ball.mp hb).le

/-- At crystallographic orders the exterior discontinuity locus is closed. -/
theorem isClosed_locus (hn : 2 < n) (h : ¬ Admissible n n) (hr : 0 < r) :
    IsClosed (Locus n r) := by
  have he : Locus n r = {x | r ≤ dist x (-1 : ℂ) ∨ r ≤ dist x 1} ∩
      ⋃ c : centers n, sphere (c : ℂ) r := by
    ext x
    simp [mem_locus_iff hn hr, dist_eq_norm]
  rw [he]
  exact ((isClosed_le continuous_const (continuous_id.dist continuous_const)).union
    (isClosed_le continuous_const (continuous_id.dist continuous_const))).inter
      ((locallyFinite_spheres hn h r).isClosed_iUnion fun _ ↦ isClosed_sphere)

end TDCSG.Exterior

end
