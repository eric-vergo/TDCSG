/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.StrictSplit
public import TDCSG.Family.IsolationContacts
import Mathlib.Analysis.Convex.StrictCombination

/-!
# Finite isolation from frame collisions

A frame collision gives a nonidentity rotation fixing the seed. If its orbit meets the
boundary, the rotation and the pulled-back contact centers force finite isolation. Consequently
the critical contacts have strict splits whenever the critical radius lies outside the
infinite isolation radii.
-/

@[expose] public section

open Complex Metric Set
open TDCSG.CriticalRadius
open scoped BigOperators

namespace TDCSG.Family

variable {n : ℕ} {r : ℝ} {p : ℂ}

private theorem reachableFrame_rotation_pow {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hp : p ∈ closedBall c r) (m : ℕ) :
    ReachableFrame n r p (Letter.factor n .a ^ m, c - Letter.factor n .a ^ m * c) := by
  let w := Letter.factor n .a
  induction m with
  | zero =>
    simpa only [pow_zero, one_mul, sub_self] using (ReachableFrame.one (n := n) (r := r) (p := p))
  | succ m ih =>
    have hmem : w ^ m * p + (c - w ^ m * c) ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm,
        show w ^ m * p + (c - w ^ m * c) - c = w ^ m * (p - c) by ring,
        norm_mul, norm_pow, Letter.norm_factor, one_pow, one_mul, ← dist_eq_norm]
      exact mem_closedBall.1 hp
    have hstep := ih.step hc hmem
    convert hstep using 1
    apply Prod.ext
    · exact pow_succ' _ _
    · change c - w ^ (m + 1) * c = c + w * (c - w ^ m * c - c)
      rw [pow_succ']
      ring

/-- Reversing the rotations realizes the inverse affine frame at the endpoint. -/
theorem reachableFrame_inv (hn : n ≠ 0) {f : ℂ × ℂ} (hf : ReachableFrame n r p f) :
    ReachableFrame n r (f.1 * p + f.2) (f.1⁻¹, -(f.1⁻¹ * f.2)) := by
  let w := Letter.factor n .a
  have hw : w ≠ 0 := exp_ne_zero _
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have hprod : w ^ m * w = 1 := by
    rw [← pow_succ, ← hm]
    exact exp_rotationAngle_pow_self hn
  have hwinv : w ^ m = w⁻¹ := eq_inv_of_mul_eq_one_left hprod
  induction hf with
  | one =>
    simpa only [one_mul, add_zero, inv_one, neg_zero] using
      (ReachableFrame.one (n := n) (r := r) (p := p))
  | @step u b c hf hc hmem ih =>
    let x := u * p + b
    let y := w * u * p + (c + w * (b - c))
    have hy : y = rotation n c x := by
      change w * u * p + (c + w * (b - c)) = c + w * (u * p + b - c)
      ring
    have hymem : y ∈ closedBall c r := by
      rw [mem_closedBall, hy, dist_rotation]
      exact mem_closedBall.1 hmem
    have hrev := reachableFrame_rotation_pow (n := n) hc hymem m
    have hback : w ^ m * y + (c - w ^ m * c) = x := by
      rw [hy]
      change w ^ m * (c + w * (x - c)) + (c - w ^ m * c) = x
      rw [show w ^ m * (c + w * (x - c)) + (c - w ^ m * c) =
        c + (w ^ m * w) * (x - c) by ring, hprod, one_mul, add_sub_cancel]
    change ReachableFrame n r x (u⁻¹, -(u⁻¹ * b)) at ih
    have hcomp := hrev.comp (show ReachableFrame n r (w ^ m * y + (c - w ^ m * c)) _ from
      hback.symm ▸ ih)
    change ReachableFrame n r y (u⁻¹ * w ^ m, u⁻¹ * (c - w ^ m * c) + -(u⁻¹ * b)) at hcomp
    rw [hwinv] at hcomp
    convert hcomp using 1
    apply Prod.ext
    · exact mul_inv_rev _ _
    · change -((w * u)⁻¹ * (c + w * (b - c))) = u⁻¹ * (c - w⁻¹ * c) + -(u⁻¹ * b)
      rw [mul_inv_rev]
      field_simp
      ring

/-- A collision yields a reachable affine rotation fixing the seed with a nonidentity
linear coefficient. -/
theorem exists_nontrivial_returnFrame_of_hasFrameCollision (hn : n ≠ 0)
    (h : HasFrameCollision n r p) :
    ∃ w : ℂ, w ≠ 1 ∧ ReachableFrame n r p (w, p - w * p) := by
  classical
  unfold HasFrameCollision Set.InjOn at h
  push Not at h
  obtain ⟨⟨u, b⟩, hf, ⟨v, d⟩, hg, he, hne⟩ := h
  change ReachableFrame n r p (u, b) at hf
  change ReachableFrame n r p (v, d) at hg
  change u * p + b = v * p + d at he
  have huv : u ≠ v := by
    rintro rfl
    exact hne (Prod.ext rfl (add_left_cancel he))
  have hv : v ≠ 0 := norm_ne_zero_iff.1 (by
    rw [norm_eq_one_of_pow_eq_one (hg.pow_fst_eq_one hn) hn]
    exact one_ne_zero)
  let w := v⁻¹ * u
  have hcomp := hf.comp (show ReachableFrame n r (u * p + b) (v⁻¹, -(v⁻¹ * d)) from
    he.symm ▸ reachableFrame_inv hn hg)
  change ReachableFrame n r p (w, v⁻¹ * b + -(v⁻¹ * d)) at hcomp
  have hwfix : w * p + (v⁻¹ * b + -(v⁻¹ * d)) = p := by
    calc
      _ = v⁻¹ * ((u * p + b) - d) := by dsimp only [w]; ring
      _ = p := by rw [he, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]
  have hwne : w ≠ 1 := fun hw ↦
    huv (mul_left_cancel₀ (inv_ne_zero hv) (hw.trans (inv_mul_cancel₀ hv).symm))
  have hb : v⁻¹ * b + -(v⁻¹ * d) = p - w * p := by linear_combination hwfix
  exact ⟨w, hwne, hb ▸ hcomp⟩

private theorem mapsTo_pullback_frameContactCenters_of_returnFrame (hn : n ≠ 0)
    {w : ℂ} (hf : ReachableFrame n r p (w, p - w * p)) :
    MapsTo (fun a ↦ p + (a - p) / w) (frameContactCenters n r p) (frameContactCenters n r p) := by
  have hfix : w * p + (p - w * p) = p := by ring
  have hnw := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
  have hw : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hnw]; exact one_ne_zero)
  rintro a ⟨⟨u, b, c, hg, hc, hmem, rfl⟩, ha⟩
  have hcomp := hf.comp (show ReachableFrame n r (w * p + (p - w * p)) (u, b) from
    hfix.symm ▸ hg)
  have hnu := norm_eq_one_of_pow_eq_one (hg.pow_fst_eq_one hn) hn
  have hu : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hnu]; exact one_ne_zero)
  refine ⟨⟨u * w, u * (p - w * p) + b, c, hcomp, hc, ?_, ?_⟩, mem_sphere.2 ?_⟩
  · rw [show (u * w) * p + (u * (p - w * p) + b) = u * p + b by ring]
    exact hmem
  · field_simp
    ring
  · rw [dist_eq_norm, add_sub_cancel_left, norm_div, hnw, div_one, ← dist_eq_norm]
    exact mem_sphere.1 ha

/-- A frame collision and at least one pulled-back contact suffice for finite isolation. -/
theorem finitelyIsolated_of_hasFrameCollision_of_nonempty_frameContactCenters (hn : n ≠ 0)
    (h : HasFrameCollision n r p) (hp : (frameContactCenters n r p).Nonempty) :
    FinitelyIsolated n r p := by
  obtain ⟨w, hw₁, hrot⟩ := exists_nontrivial_returnFrame_of_hasFrameCollision hn h
  have hpow : w ^ n = 1 := hrot.pow_fst_eq_one hn
  have hnorm := norm_eq_one_of_pow_eq_one hpow hn
  have hw : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm]; exact one_ne_zero)
  have hn₁ : 1 < n := by
    by_contra! h
    have he : n = 1 := by omega
    exact hw₁ (by simpa only [he, pow_one] using hpow)
  let B := frameContactCenters n r p
  have hmove (q : ℂ) (hq : B ⊆ closedBall q r) : B ⊆ closedBall (p + w * (q - p)) r := by
    intro a ha
    have hmem := hq (mapsTo_pullback_frameContactCenters_of_returnFrame hn hrot ha)
    have he : a - (p + w * (q - p)) = w * (p + (a - p) / w - q) := by
      field_simp
      ring
    rw [mem_closedBall, dist_eq_norm, he, norm_mul, hnorm, one_mul, ← dist_eq_norm]
    exact mem_closedBall.1 hmem
  refine (finitelyIsolated_iff_unique_enclosing_frameContactCenters hn).2 fun q hq ↦ ?_
  by_contra hne
  obtain ⟨a, ha⟩ := hp
  let z (j : ℕ) := p + w ^ j * (q - p)
  have hz (j : ℕ) : B ⊆ closedBall (z j) r := by
    induction j with
    | zero => simpa only [z, pow_zero, one_mul, add_sub_cancel] using hq
    | succ j ih =>
      convert hmove (z j) ih using 2
      simp only [z, add_sub_cancel_left, pow_succ']
      ring
  have hzne : z 0 ≠ z 1 := by
    intro h
    apply hw₁
    apply mul_right_cancel₀ (sub_ne_zero.2 hne)
    simpa only [z, pow_zero, pow_one, add_right_inj] using h.symm
  have hsum : (∑ j ∈ Finset.range n, w ^ j) = 0 :=
    (mul_eq_zero.1 (show (∑ j ∈ Finset.range n, w ^ j) * (1 - w) = 0 by
      rw [geom_sum_mul_neg, hpow, sub_self])).resolve_right (sub_ne_zero.2 hw₁.symm)
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hweights : (∑ _j ∈ Finset.range n, (n : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hnR]
  have hcenter : (∑ j ∈ Finset.range n, (n : ℝ)⁻¹ • z j) = p := by
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum, z,
      Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul, add_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hnC, one_mul]
  have hball := sum_mem_ball_of_strictConvexSpace
    (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg n)) hweights
    (Finset.mem_range.2 (Nat.pos_of_ne_zero hn)) (Finset.mem_range.2 hn₁) hzne
    (inv_ne_zero hnR) (inv_ne_zero hnR) (fun j _ ↦ mem_closedBall_comm.1 (hz j ha))
  rw [hcenter, mem_ball, dist_comm, mem_sphere.1 ha.2] at hball
  exact lt_irrefl _ hball

/-- A frame collision isolates its seed if any point of the orbit lies on a boundary circle. -/
theorem finitelyIsolated_of_hasFrameCollision_of_nonempty_orbit_inter_diskBoundary (hn : n ≠ 0)
    (h : HasFrameCollision n r p) (hp : (orbit n n r r p ∩ diskBoundary r).Nonempty) :
    FinitelyIsolated n r p := by
  obtain ⟨x, hx, hxB⟩ := hp
  rw [← image_reachableFrames_eq_orbit hn] at hx
  obtain ⟨⟨u, b⟩, hf, rfl⟩ := hx
  obtain ⟨c, hc, hmem⟩ := mem_diskBoundary_iff.1 hxB
  have hnorm := norm_eq_one_of_pow_eq_one (ReachableFrame.pow_fst_eq_one hf hn) hn
  refine finitelyIsolated_of_hasFrameCollision_of_nonempty_frameContactCenters hn h
    ⟨(c - b) / u, ⟨u, b, c, hf, hc, sphere_subset_closedBall hmem, rfl⟩, mem_sphere.2 ?_⟩
  rw [dist_comm, ← dist_affine_eq_dist_pullback hnorm]
  exact mem_sphere.1 hmem

/-- A seed on the boundary with a frame collision is finitely isolated. -/
theorem finitelyIsolated_of_hasFrameCollision_of_mem_diskBoundary (hn : n ≠ 0)
    (h : HasFrameCollision n r p) (hp : p ∈ diskBoundary r) : FinitelyIsolated n r p :=
  finitelyIsolated_of_hasFrameCollision_of_nonempty_orbit_inter_diskBoundary hn h
    ⟨p, mem_orbit_self _ _ _ _ _, hp⟩

/-- If the critical radius admits no finitely isolated seed in an infinite orbit, the
limiting contact in each displacement direction has a strict split. -/
theorem exists_split_contact_of_notMem_infiniteIsolationRadii
    (hr : criticalRadius n ∉ infiniteIsolationRadii n)
    (hp : (strictOrbit n (criticalRadius n) p).Infinite) (v : ℂ) :
    let R := criticalRadius n
    ∃ u : ℂ, u ^ n = 1 ∧
      ∃ x ∈ closure {x | ∃ b : ℂ, ReachableFrame n R p (u, b) ∧ u * p + b = x},
      ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ),
        dist x c = R ∧ R ≤ dist (x + u * v) c ∧ HasStrictSplit n R x ∧
          (orbit n n R R x).Infinite := by
  obtain ⟨u, hu, x, hx, c, hc, hxc, hout, hs, hinf⟩ := exists_split_or_collision_contact hp v
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hinf⟩
  have hxB := mem_diskBoundary_iff.2 ⟨c, hc, mem_sphere.2 hxc⟩
  exact ⟨u, hu, x, hx, c, hc, hxc, hout, hs.resolve_right (fun h ↦
    hr ⟨x, finitelyIsolated_of_hasFrameCollision_of_mem_diskBoundary hn h hxB, hinf⟩), hinf⟩

/-- When the critical radius lies outside the infinite isolation radii, an infinite
critical orbit contains two disjoint infinite strict orbits based on the boundary. -/
theorem exists_disjoint_infinite_strictOrbits_of_notMem_infiniteIsolationRadii
    (hn : (infiniteRadii n).Nonempty) (hr : criticalRadius n ∉ infiniteIsolationRadii n) :
    let R := criticalRadius n
    ∃ x ∈ diskBoundary R, ∃ y ∈ orbit n n R R x ∩ diskBoundary R,
      (strictOrbit n R x).Infinite ∧ (strictOrbit n R y).Infinite ∧
        Disjoint (strictOrbit n R x) (strictOrbit n R y) := by
  obtain ⟨p, hp⟩ := infinite_GG_iff_exists_infinite_strictOrbit.1
    (criticalRadius_mem_infiniteRadii hn)
  obtain ⟨_, _, _, _, _, _, _, _, hsplit, _⟩ :=
    exists_split_contact_of_notMem_infiniteIsolationRadii hr hp 0
  obtain ⟨x, hx, y, hy, hxy⟩ := hsplit
  exact ⟨x, hx.2, y, ⟨(orbit_eq_of_mem hx.1).symm.subset hy.1, hy.2⟩, hxy⟩

end TDCSG.Family

end
