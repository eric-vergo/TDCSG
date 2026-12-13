/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ThresholdContacts
public import TDCSG.Family.InfiniteIsolation
import TDCSG.Family.WordIsolation

/-!
# Contacts of finitely isolated seeds

The reachable affine frames pull active disk tests back to disks centered at cyclotomic
integers. The centers whose disks have the seed on the boundary form a finite set. A seed
is finitely isolated exactly when it is the unique center of a disk of radius `r` enclosing
its contacts. Such a seed and the squared radius lie in the rotation field.
-/

@[expose] public section

open Complex Equiv Filter Metric Polynomial Set
open TDCSG.CriticalRadius
open scoped Topology

namespace TDCSG.Family

variable {n : ℕ} {r : ℝ} {p : ℂ}

/-- The pulled-back centers of boundary disk tests along reachable frames. -/
noncomputable def frameContactCenters (n : ℕ) (r : ℝ) (p : ℂ) : Set ℂ :=
  frameTestCenters n r p ∩ sphere p r

/-- There are only finitely many pulled-back boundary contacts, even for an infinite orbit. -/
theorem finite_frameContactCenters (hn : n ≠ 0) : (frameContactCenters n r p).Finite := by
  let U : Set ℂ := nthRootsFinset n (1 : ℂ)
  let Y := orbit n n r r p ∩ diskBoundary r
  let C : Set ℂ := {leftCenter, rightCenter}
  have hU : U.Finite := (nthRootsFinset n (1 : ℂ)).finite_toSet
  have hY : Y.Finite := finite_orbit_inter_diskBoundary_unconditional n r p
  have hC : C.Finite := (finite_singleton rightCenter).insert leftCenter
  refine (((hU.prod hY).prod hC).image fun t ↦ (t.2 - (t.1.2 - t.1.1 * p)) / t.1.1).subset ?_
  rintro a ⟨⟨u, b, c, hf, hc, _, rfl⟩, ha⟩
  have hnorm := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
  have hsphere : u * p + b ∈ sphere c r := by
    rw [mem_sphere, dist_affine_eq_dist_pullback hnorm, dist_comm]
    exact mem_sphere.1 ha
  exact ⟨((u, u * p + b), c), ⟨⟨(mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2
    (hf.pow_fst_eq_one hn), hf.eval_mem_orbit, mem_diskBoundary_iff.2 ⟨c, hc, hsphere⟩⟩, hc⟩,
    by simp⟩

private theorem frameContactCenters_subset_closedBall :
    frameContactCenters n r p ⊆ closedBall p r :=
  inter_subset_right.trans sphere_subset_closedBall

private theorem eventually_mem_closedBall_iff_of_reachableFrame (hn : n ≠ 0)
    {f : ℂ × ℂ} {c : ℂ} (hf : ReachableFrame n r p f)
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    ∀ᶠ q in 𝓝[{q | frameContactCenters n r p ⊆ closedBall q r}] p,
      (f.1 * p + f.2 ∈ closedBall c r ↔ f.1 * q + f.2 ∈ closedBall c r) := by
  have hcont : Continuous (fun q : ℂ ↦ dist (f.1 * q + f.2) c) := by fun_prop
  rcases lt_trichotomy (dist (f.1 * p + f.2) c) r with hlt | heq | hgt
  · have he : ∀ᶠ q in 𝓝 p, dist (f.1 * q + f.2) c < r :=
      hcont.continuousAt.eventually (eventually_lt_nhds hlt)
    exact (he.filter_mono nhdsWithin_le_nhds).mono
      fun _ hq ↦ iff_of_true (mem_closedBall.2 hlt.le) (mem_closedBall.2 hq.le)
  · let a := (c - f.2) / f.1
    have hdist (q : ℂ) : dist (f.1 * q + f.2) c = dist a q :=
      (dist_affine_eq_dist_pullback (norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn)).trans
        (dist_comm _ _)
    have ha : a ∈ frameContactCenters n r p :=
      ⟨⟨f.1, f.2, c, hf, hc, mem_closedBall.2 heq.le, rfl⟩,
        mem_sphere.2 ((hdist p).symm.trans heq)⟩
    let S : Set ℂ := {q | frameContactCenters n r p ⊆ closedBall q r}
    have he : ∀ᶠ q in 𝓝[S] p, q ∈ S := self_mem_nhdsWithin
    exact he.mono fun q (hq : frameContactCenters n r p ⊆ closedBall q r) ↦
      iff_of_true (mem_closedBall.2 heq.le) (mem_closedBall.2
        ((hdist q).trans_le (mem_closedBall.1 (hq ha))))
  · have he : ∀ᶠ q in 𝓝 p, r < dist (f.1 * q + f.2) c :=
      hcont.continuousAt.eventually (eventually_gt_nhds hgt)
    exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ hq ↦
      iff_of_false (fun h ↦ hgt.not_ge (mem_closedBall.1 h))
        (fun h ↦ hq.not_ge (mem_closedBall.1 h))

private theorem exists_reachableFrame_eventually_eq_of_mem_GG (hn : n ≠ 0)
    {g : Perm ℂ} (hg : g ∈ GG n n r r) :
    ∃ f : ℂ × ℂ, ReachableFrame n r p f ∧
      ∀ᶠ q in 𝓝[{q | frameContactCenters n r p ⊆ closedBall q r}] p,
        g q = f.1 * q + f.2 := by
  let S : Set ℂ := {q | frameContactCenters n r p ⊆ closedBall q r}
  let G : Set (Perm ℂ) := {g | ∃ f : ℂ × ℂ, ReachableFrame n r p f ∧
    ∀ᶠ q in 𝓝[S] p, g q = f.1 * q + f.2}
  have hstep {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
      {g : Perm ℂ} (hg : g ∈ G) : diskPerm n c r * g ∈ G := by
    obtain ⟨⟨u, b⟩, hf, he⟩ := hg
    have hball := eventually_mem_closedBall_iff_of_reachableFrame hn hf hc
    by_cases hp : u * p + b ∈ closedBall c r
    · refine ⟨(Letter.factor n .a * u, c + Letter.factor n .a * (b - c)), hf.step hc hp, ?_⟩
      filter_upwards [he, hball] with q hq hqball
      rw [Perm.mul_apply, hq, diskPerm_apply, diskRotation_of_mem (hqball.1 hp)]
      simp only [rotation, Letter.factor]
      ring
    · refine ⟨(u, b), hf, ?_⟩
      filter_upwards [he, hball] with q hq hqball
      rw [Perm.mul_apply, hq, diskPerm_apply, diskRotation_of_notMem (fun h ↦ hp (hqball.2 h))]
  have hstepInv {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
      {g : Perm ℂ} (hg : g ∈ G) : (diskPerm n c r)⁻¹ * g ∈ G := by
    have hpow (m : ℕ) : diskPerm n c r ^ m * g ∈ G := by
      induction m with
      | zero => simpa only [pow_zero, one_mul] using hg
      | succ m ih => rw [pow_succ', mul_assoc]; exact hstep hc ih
    have hperiod : diskPerm n c r ^ n = 1 := by
      apply Perm.ext
      intro z
      rw [show ⇑(diskPerm n c r ^ n) = (diskRotation n c r)^[n] from Perm.coe_pow _ _,
        iterate_diskRotation_self hn]
      rfl
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hprod : diskPerm n c r ^ m * diskPerm n c r = 1 := by
      rwa [← pow_succ, ← hm]
    rw [← eq_inv_of_mul_eq_one_left hprod]
    exact hpow m
  rw [GG_eq_closure] at hg
  refine Subgroup.closure_induction_left (p := fun g _ ↦ g ∈ G) ?_ ?_ ?_ hg
  · exact ⟨(1, 0), ReachableFrame.one,
      Eventually.of_forall fun q ↦ by simp only [Perm.one_apply, one_mul, add_zero]⟩
  · rintro h (rfl | rfl) g _ hG
    · exact hstep (c := leftCenter) (by simp) hG
    · exact hstep (c := rightCenter) (by simp) hG
  · rintro h (rfl | rfl) g _ hG
    · exact hstepInv (c := leftCenter) (by simp) hG
    · exact hstepInv (c := rightCenter) (by simp) hG

private theorem eventually_mem_diskTestSignature_iff (hn : n ≠ 0)
    (t : GG n n r r × ({leftCenter, rightCenter} : Set ℂ)) :
    ∀ᶠ q in 𝓝[{q | frameContactCenters n r p ⊆ closedBall q r}] p,
      (t ∈ diskTestSignature n r p ↔ t ∈ diskTestSignature n r q) := by
  obtain ⟨f, hf, he⟩ := exists_reachableFrame_eventually_eq_of_mem_GG (p := p) hn t.1.2
  have hp := he.self_of_nhdsWithin frameContactCenters_subset_closedBall
  filter_upwards [he, eventually_mem_closedBall_iff_of_reachableFrame hn hf t.2.2] with q hq hball
  change ((t.1 : Perm ℂ) p ∈ closedBall (t.2 : ℂ) r ↔
    (t.1 : Perm ℂ) q ∈ closedBall (t.2 : ℂ) r)
  rwa [hp, hq]

private theorem exists_positive_diskTests_of_enclosing_frameContactCenters (hn : n ≠ 0) :
    ∃ T : Finset (GG n n r r × ({leftCenter, rightCenter} : Set ℂ)),
      (T : Set _) ⊆ diskTestSignature n r p ∧ ∀ q : ℂ,
        (T : Set _) ⊆ diskTestSignature n r q → frameContactCenters n r p ⊆ closedBall q r := by
  classical
  let B := frameContactCenters n r p
  let : Fintype B := (finite_frameContactCenters hn : B.Finite).fintype
  have htest (a : B) : ∃ T : Finset (GG n n r r × ({leftCenter, rightCenter} : Set ℂ)),
      (T : Set _) ⊆ diskTestSignature n r p ∧
      ∀ q : ℂ, (T : Set _) ⊆ diskTestSignature n r q → (a : ℂ) ∈ closedBall q r := by
    obtain ⟨u, b, c, hf, hc, hmem, ha⟩ := a.2.1
    obtain ⟨T, hTp, hT⟩ := exists_positive_diskTests_of_frame_mem_closedBall hf hc hmem
    refine ⟨T, hTp, fun q hq ↦ mem_closedBall.2 ?_⟩
    rw [ha, dist_comm, ← dist_affine_eq_dist_pullback
      (norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn)]
    exact mem_closedBall.1 (hT q hq)
  choose T hTp hT using htest
  refine ⟨Finset.univ.biUnion T, ?_, fun q hq a ha ↦ ?_⟩
  · intro t ht
    obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.1 ht
    exact hTp a hta
  · exact hT ⟨a, ha⟩ q fun _ ht ↦ hq (Finset.mem_biUnion.2 ⟨⟨a, ha⟩, Finset.mem_univ _, ht⟩)

/-- Finite isolation is equivalent to uniqueness of the center of a disk of radius `r`
enclosing the pulled-back boundary contacts. -/
theorem finitelyIsolated_iff_unique_enclosing_frameContactCenters (hn : n ≠ 0) :
    FinitelyIsolated n r p ↔ ∀ q : ℂ, frameContactCenters n r p ⊆ closedBall q r → q = p := by
  constructor
  · rintro ⟨T, hT⟩ q hq
    by_contra hne
    let S : Set ℂ := {q | frameContactCenters n r p ⊆ closedBall q r}
    have hnear : ∀ᶠ z in 𝓝[S] p, ∀ t ∈ (T : Set _),
        (t ∈ diskTestSignature n r p ↔ t ∈ diskTestSignature n r z) :=
      T.finite_toSet.eventually_all.2 fun t _ ↦ eventually_mem_diskTestSignature_iff hn t
    have he : ∀ᶠ z in 𝓝 p, z ∈ S → z = p :=
      eventually_nhdsWithin_iff.1 (hnear.mono fun z hz ↦ hT z hz)
    obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff_ball.1 he
    have hclos : p ∈ closure (openSegment ℝ p q) :=
      segment_subset_closure_openSegment (left_mem_segment ℝ p q)
    obtain ⟨z, hz, hzp⟩ := Metric.mem_closure_iff.1 hclos ε hε
    have hzS : z ∈ S := by
      intro a ha
      exact mem_closedBall_comm.1 ((convex_closedBall a r).openSegment_subset
        (mem_closedBall_comm.1 (frameContactCenters_subset_closedBall ha))
        (mem_closedBall_comm.1 (hq ha)) hz)
    obtain rfl := hsmall z (mem_ball.2 (by rwa [dist_comm])) hzS
    exact hne (left_mem_openSegment_iff.1 hz).symm
  · intro h
    obtain ⟨T, hTp, hT⟩ := exists_positive_diskTests_of_enclosing_frameContactCenters (p := p) hn
    exact ⟨T, fun q hq ↦ h q (hT q fun t ht ↦ (hq t ht).1 (hTp ht))⟩

/-- A finitely isolated seed and the squared radius lie in the rotation field. -/
theorem mem_cyclotomicField_and_sq_of_finitelyIsolated (hn : n ≠ 0)
    (hp : FinitelyIsolated n r p) : p ∈ cyclotomicField n ∧ (r : ℂ) ^ 2 ∈ cyclotomicField n := by
  let B := frameContactCenters n r p
  have hsub : B ⊆ closedBall p r := frameContactCenters_subset_closedBall
  have hfield : B ⊆ cyclotomicField n := fun _ ha ↦
    mem_cyclotomicField_of_mem_frameTestCenters ha.1
  have hleast : IsLeast {s : ℝ | ∃ q : ℂ, B ⊆ closedBall q s} r := by
    refine ⟨⟨p, hsub⟩, ?_⟩
    rintro s ⟨q, hq⟩
    by_contra! hs
    obtain ⟨z, _, hne, hz⟩ := exists_nearby_enclosing_center hsub hq hs zero_lt_one
    exact hne ((finitelyIsolated_iff_unique_enclosing_frameContactCenters hn).1 hp z hz)
  obtain ⟨a, ha, hpfield⟩ := exists_contact_and_mem_cyclotomicField_of_isLeast_enclosing_radius
    (finite_frameContactCenters hn : B.Finite).isCompact hsub hfield hleast
  have hdiff := sub_mem (hfield ha.1) hpfield
  refine ⟨hpfield, ?_⟩
  rw [← mem_sphere.1 ha.2, dist_eq_norm, ← mul_conj']
  exact mul_mem hdiff (conj_mem_cyclotomicField hdiff)

/-- The squares of infinite isolation radii of a given order all lie in its rotation field. -/
theorem sq_mem_cyclotomicField_of_mem_infiniteIsolationRadii
    (hr : r ∈ infiniteIsolationRadii n) : (r : ℂ) ^ 2 ∈ cyclotomicField n := by
  obtain ⟨p, hp, hinf⟩ := hr
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hinf⟩
  exact (mem_cyclotomicField_and_sq_of_finitelyIsolated hn hp).2

end TDCSG.Family

end
