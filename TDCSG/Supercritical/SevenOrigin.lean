/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FrameBall
public import TDCSG.Physics.Seven
import TDCSG.Family.SegmentContacts
import TDCSG.CriticalRadius.ChordCopy
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.DiskUnion
import TDCSG.CriticalRadius.Attainment

/-!
# A central region of dense motion at order seven

At radius `r = 1.623576155885`, zero has infinite orbit. For every `s > r`,
independent arbitrarily short shifts are available at zero, and the strict orbit
from any point of the ball of radius `s - r` approximates that entire ball.
-/

public section

open Complex Equiv Metric Set Filter TDCSG.CriticalRadius TDCSG.Family
open scoped Real Topology

namespace TDCSG.Supercritical

variable {n : ℕ} {r R s : ℝ} {C p : ℂ} {g : Perm ℂ}

namespace SevenOrigin

/-- The outermost point of the model disk is moved by the model turn. Its scaled
image must therefore lie in the physical union, forcing a strict contraction. -/
private theorem norm_lt_one (hn : 1 < n) (hR : 0 < R) (hr : r < R) (hC : C ≠ 0)
    (hg : g ∈ GG n n r r) (h : ∀ z ∈ rightDisk R, g (C * z) = C * permB n R z) :
    ‖C‖ < 1 := by
  let z : ℂ := 1 + (R : ℂ)
  have hz : z ∈ rightDisk R := by
    rw [rightDisk, mem_closedBall, dist_eq_norm, rightCenter]
    simp [z, Real.norm_of_nonneg hR.le]
  have hmove : permB n R z ≠ z := by
    rw [permB_apply, genB, diskRotation_of_mem hz, rotation, rightCenter]
    unfold z
    rw [add_sub_cancel_left]
    intro he
    have hu := add_left_cancel he
    apply (isPrimitiveRoot_factor (show n ≠ 0 by omega)).ne_one hn
    exact mul_right_cancel₀ (ofReal_ne_zero.mpr hR.ne') (hu.trans (one_mul _).symm)
  have hmem : C * z ∈ diskUnion r r := by
    by_contra hnot
    exact hmove (mul_left_cancel₀ hC ((h z hz).symm.trans
      (apply_eq_of_notMem_diskUnion hg hnot)))
  have hb := norm_le_of_mem_diskUnion hmem
  have hz' : ‖z‖ = 1 + R := by
    rw [show z = ((1 + R : ℝ) : ℂ) by simp [z], Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, hz', max_self] at hb
  nlinarith [norm_nonneg C]

/-- The scaled model orbit lies in the physical orbit. The implementing group
element is used only when the corresponding model turn is active. -/
private theorem scaled_orbit (hn : n ≠ 0) (hg : g ∈ GG n n r r)
    (h : ∀ z ∈ rightDisk R, g (C * z) = C * permB n R z) (p : ℂ) :
    (C * ·) '' orbit n n R R p ⊆ orbit n n r r (C * p) := by
  obtain ⟨f, hf, ha⟩ := exists_scaled_left_of_scaled_right hg h
  let S := {x : ℂ | C * x ∈ orbit n n r r (C * p)}
  have hm {c : ℂ} {u : Perm ℂ} (hu : u ∈ GG n n r r)
      (he : ∀ z ∈ closedBall c R, u (C * z) = C * diskPerm n c R z) :
      diskPerm n c R ∈ preserving S := by
    apply mem_preserving_of_mapsTo hn (iterate_diskRotation_self hn c R)
    intro z hz
    by_cases hzc : z ∈ closedBall c R
    · change C * diskPerm n c R z ∈ orbit n n r r (C * p)
      rw [← he z hzc]
      exact apply_mem_orbit hu hz
    · rwa [diskPerm_apply, diskRotation_of_notMem hzc]
  exact image_subset_iff.mpr (orbit_subset (show p ∈ S from mem_orbit_self _ _ _ _ _)
    (hm hf ha) (hm hg h))

/-- A ball contains infinitely many points of a smaller concentric circle. -/
private theorem infinite_circle {x : ℂ} {ε : ℝ} (hε : 0 < ε) :
    (ball x ε ∩ sphere x (ε / 2)).Infinite := by
  let f : ℝ → ℂ := fun t ↦ x + (ε / 2 : ℝ) * (Circle.exp t : ℂ)
  have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hi : InjOn f (Icc (-(π / 2)) (π / 2)) := by
    intro t ht u hu he
    apply Circle.exp_injOn_Icc (by linarith [Real.pi_pos] :
      π / 2 - -(π / 2) < 2 * π) ht hu
    exact Subtype.ext (mul_left_cancel₀ hne (add_left_cancel he))
  have hI : Icc (-(π / 2)) (π / 2) ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by linarith [Real.pi_pos]) (by positivity)
  apply ((infinite_of_mem_nhds 0 hI).image hi).mono
  rintro _ ⟨t, _, rfl⟩
  have hd : dist (f t) x = ε / 2 := by
    simp [f, dist_eq_norm, hε.le]
  exact ⟨mem_ball.mpr (hd.trans_lt (half_lt_self hε)), mem_sphere.mpr hd⟩

private theorem basis_of_interior (hi : (interior (closure (orbit n n r r p))).Nonempty) :
    (orbit n n r r p).Infinite ∧ HasSmallFrameBasis n r p := by
  obtain ⟨x, hx⟩ := hi
  have hinf : (orbit n n r r p).Infinite := by
    intro hf
    rw [hf.isClosed.closure_eq] at hx
    exact infinite_of_mem_nhds x (mem_interior_iff_mem_nhds.mp hx) hf
  refine ⟨hinf, ?_⟩
  by_contra hbad
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hline := coveredByLines_closure_orbit_of_not_hasSmallFrameBasis hinf hbad
  exact infinite_circle (x := x) hε ((hline.finite_inter_sphere x (ε / 2)).subset
    (inter_subset_inter_left _ hsub))

private theorem scale_interior (hC : C ≠ 0)
    (hs : ∀ x : ℂ, (C * ·) '' orbit n n r r x ⊆ orbit n n r r (C * x))
    (hi : (interior (closure (orbit n n r r p))).Nonempty) :
    (interior (closure (orbit n n r r (C * p)))).Nonempty := by
  let e := Homeomorph.mulLeft₀ C hC
  have he : e '' closure (orbit n n r r p) ⊆ closure (orbit n n r r (C * p)) :=
    (image_closure_subset_closure_image e.continuous).trans (closure_mono (hs p))
  exact (hi.image e).mono ((e.isOpenMap.image_interior_subset _).trans (interior_mono he))

end SevenOrigin

/-- If a strictly larger model is realized by a nonzero scale and some physical
orbit closure has interior, then zero has infinite orbit. Every larger radius
gives arbitrarily short independent shifts at zero. -/
theorem zero_of_scaled_model (hn : 1 < n) (hR : 0 < R) (hr : r < R) (hC : C ≠ 0)
    (hg : g ∈ GG n n r r) (h : ∀ z ∈ rightDisk R, g (C * z) = C * permB n R z)
    (hi : (interior (closure (orbit n n r r p))).Nonempty) :
    (orbit n n r r 0).Infinite ∧ ∀ t > r, HasSmallFrameBasis n t 0 := by
  have hc := SevenOrigin.norm_lt_one hn hR hr hC hg h
  have hn' : n ≠ 0 := by omega
  have hs (x : ℂ) : (C * ·) '' orbit n n r r x ⊆ orbit n n r r (C * x) :=
    (image_mono (orbit_mono n n hr.le hr.le x)).trans (SevenOrigin.scaled_orbit hn' hg h x)
  have hi' (k : ℕ) : (interior (closure (orbit n n r r (C ^ k * p)))).Nonempty := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact SevenOrigin.scale_interior hC hs ih
  have ht : Tendsto (fun k : ℕ ↦ C ^ k * p) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).mul_const p
  constructor
  · exact (TDCSG.isClosed_setOf_infinite_orbit n r).mem_of_tendsto ht
      (Eventually.of_forall fun k ↦ (SevenOrigin.basis_of_interior (hi' k)).1)
  · intro t htr
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp ht _ (sub_pos.mpr htr)).exists
    apply (SevenOrigin.basis_of_interior (hi' k)).2.prepend hn' ReachableFrame.one
    simpa [dist_comm] using hk.le

/-- The shifted-pair certificate yields an infinite orbit at zero itself. -/
theorem seven_origin :
    (orbit 7 7 1.623576155885 1.623576155885 0).Infinite ∧
      ∀ t > 1.623576155885, HasSmallFrameBasis 7 t 0 := by
  obtain ⟨C, g, hC, _, hg, h⟩ := Seven.exists_algebraic_scaled_right_shiftedPair
  obtain ⟨p, x, ε, hε, hsub, _⟩ := Seven.exists_ball_subset_closure_orbit_shiftedPair
  exact zero_of_scaled_model (p := p) (by decide) (by norm_num) (by norm_num) hC hg h
    ⟨x, mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds x hε) hsub)⟩

/-- The strict orbit of every point in the open central ball approximates
the closed ball of the full radius increment. -/
theorem seven_central_strict_density (hp : ‖p‖ < s - 1.623576155885) :
    closedBall (0 : ℂ) (s - 1.623576155885) ⊆ closure (strictOrbit 7 s p) := by
  have hmem (t : ℝ) (_ : 1.623576155885 < t) : (0 : ℂ) ∈ closure (orbit 7 7 t t 0) :=
    subset_closure (mem_orbit_self _ _ _ _ _)
  have hp' : p ∈ ball (0 : ℂ) (s - 1.623576155885) := by rwa [mem_ball, dist_zero_right]
  rw [closure_strictOrbit_eq_of_forall_gt_hasSmallFrameBasis (by decide) seven_origin.2 hmem hp']
  exact closedBall_subset_closure_strictOrbit_of_forall_gt_hasSmallFrameBasis
    (by decide) seven_origin.2 hmem (by linarith [norm_nonneg p])

end TDCSG.Supercritical
