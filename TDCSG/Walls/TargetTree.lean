/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.TargetTreeData

/-! # Sharp reachability of the 312 prescribed fivefold annulus targets -/

@[expose] public section

namespace TDCSG.Walls.PinGerm

open Five Five.GoldenTransfer CriticalRadius
open TDCSG.Physics.HiddenLocation.Crop (origin)

/-- The prescribed annulus targets in rooted tree order. -/
def annulusTargets : List Cyc := annulusTargetLinks.map TargetLink.target

set_option maxRecDepth 2048 in
/-- The certificate has one link for each of the 312 targets. -/
theorem annulusTargets_length : annulusTargets.length = 312 := by decide +kernel

set_option maxRecDepth 2048 in
/-- All targets are distinct. -/
theorem annulusTargets_nodup : annulusTargets.Nodup := by decide +kernel

set_option maxRecDepth 2048 in
/-- The critical pin is among the prescribed targets. -/
theorem pin_mem_annulusTargets : pin ∈ annulusTargets := by decide +kernel

set_option maxRecDepth 2048 in
/-- Every listed address passes the actual Penrose and annulus tests. -/
theorem annulusTargets_penrose {q : Cyc} (hq : q ∈ annulusTargets) :
    target q ∧ inDisk 22 origin q ∧ ¬ inDisk 13 origin q := by
  have h : annulusTargets.all (fun z ↦ target z && inDisk 22 origin z && !inDisk 13 origin z) := by
    simp only [target, Std.Legacy.Range.forIn_eq_forIn_range']
    decide +kernel
  simpa only [Bool.and_eq_true, Bool.not_eq, and_assoc] using
    List.all_eq_true.mp h q hq

set_option maxRecDepth 2048 in
private theorem annulusTargetLinks_checked : checkTargetLinks [origin] annulusTargetLinks := by
  decide +kernel

/-- Every prescribed target has an active signed path from zero at the critical radius. -/
theorem annulusTarget_mem_orbit_R {q : Cyc} (hq : q ∈ annulusTargets) :
    physical (targetPoint q) ∈ orbit 5 5 R R 0 := by
  apply mem_orbit_of_checkTargetLinks annulusTargetLinks_checked _ q hq
  intro p hp
  rw [List.mem_singleton] at hp
  subst p
  have hz : physical origin = 0 := by simp [physical, origin, Cyc.embed, Cyc.mulZeta]
  rw [hz]
  exact mem_orbit_self _ _ _ _ _

/-- The first radius at which the orbit of zero contains all the annulus targets is `R`. -/
theorem annulusTargets_mem_orbit_iff (r : ℝ) :
    (∀ q ∈ annulusTargets, physical (targetPoint q) ∈ orbit 5 5 r r 0) ↔ R ≤ r := by
  refine ⟨fun h ↦ (pin_mem_orbit_iff r).mp (h pin pin_mem_annulusTargets), ?_⟩
  exact fun hr _ hq ↦ orbit_mono 5 5 hr hr 0 (annulusTarget_mem_orbit_R hq)

/-- The strict orbit of zero contains all the annulus targets precisely above `R`. -/
theorem annulusTargets_mem_strictOrbit_iff (r : ℝ) :
    (∀ q ∈ annulusTargets, physical (targetPoint q) ∈ strictOrbit 5 r 0) ↔ R < r := by
  refine ⟨fun h ↦ (pin_mem_strictOrbit_iff r).mp (h pin pin_mem_annulusTargets), ?_⟩
  exact fun hr _ hq ↦ ⟨R, hr, annulusTarget_mem_orbit_R hq⟩

end TDCSG.Walls.PinGerm
