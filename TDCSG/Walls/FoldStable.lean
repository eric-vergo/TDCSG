/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.FiveEndpoint
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Stable orbit readouts

Truncating the distance to an orbit of the larger disks gives an invariant
of the smaller disks, even at points of discontinuity of a disk turn.
-/

@[expose] public section

open Set Metric Equiv

namespace TDCSG.Supercritical

/-- A real-valued readout invariant under the entire disk group. -/
def OrbitReadout (m n : ℕ) (r : ℝ) (f : ℂ → ℝ) : Prop :=
  ∀ g ∈ GG m n r r, ∀ x, f (g x) = f x

/-- Distance to a reference set, capped by the gap in disk radii. -/
noncomputable def cappedDist (r t : ℝ) (O : Set ℂ) (x : ℂ) : ℝ :=
  min (t - r) (infDist x O)

theorem cappedDist_lipschitz (r t : ℝ) (O : Set ℂ) :
    LipschitzWith 1 (cappedDist r t O) :=
  (lipschitz_infDist_pt O).const_min _

private theorem rotation_pair_dist (n : ℕ) (c x y : ℂ) :
    dist (rotation n c x) (rotation n c y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, rotation, rotation, add_sub_add_left_eq_sub,
    ← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_exp_rotationAngle, one_mul]

private theorem cappedDist_le {n : ℕ} {r t : ℝ} {O : Set ℂ} (hO : O.Nonempty)
    {c : ℂ} (h : MapsTo (diskRotation n c t) O O) (x : ℂ) :
    cappedDist r t O (diskRotation n c r x) ≤ cappedDist r t O x := by
  by_cases hx : x ∈ closedBall c r
  · rw [diskRotation_of_mem hx, cappedDist, cappedDist]
    refine le_min (min_le_left ..) ?_
    by_contra! hlt
    obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hO).mp hlt
    have hyc : y ∈ closedBall c t := by
      rw [mem_closedBall]
      linarith [dist_triangle_left y c x, dist_comm y x, dist_comm c x,
        mem_closedBall.mp hx, (lt_min_iff.mp hxy).1]
    have hy' := h hy
    rw [diskRotation_of_mem hyc] at hy'
    exact (lt_min_iff.mp hxy).2.not_ge
      ((infDist_le_dist_of_mem hy').trans_eq (rotation_pair_dist n c x y))
  · rw [diskRotation_of_notMem hx]

/-- The radius gap ensures that a nearby reference point undergoes the same
rotation in the larger disks. Finite order gives preservation of every sublevel set. -/
theorem cappedDist_invariant {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {r t : ℝ} (_hrt : r < t) {O : Set ℂ} (hO : O.Nonempty) (hG : GG m n t t ≤ preserving O) :
    OrbitReadout m n r (cappedDist r t O) := by
  have sub (a : ℝ) : GG m n r r ≤ preserving {x | cappedDist r t O x ≤ a} := by
    apply GG_le_preserving
    · refine mem_preserving_of_mapsTo hm (iterate_diskRotation_self hm leftCenter r) ?_
      have h : MapsTo (diskRotation m leftCenter t) O O :=
        fun x hx ↦ (hG (permA_mem_GG m n t t) x hx).1
      exact fun x hx ↦ (cappedDist_le hO h x).trans hx
    · refine mem_preserving_of_mapsTo hn (iterate_diskRotation_self hn rightCenter r) ?_
      have h : MapsTo (diskRotation n rightCenter t) O O :=
        fun x hx ↦ (hG (permB_mem_GG m n t t) x hx).1
      exact fun x hx ↦ (cappedDist_le hO h x).trans hx
  intro g hg x
  refine le_antisymm
    ((sub (cappedDist r t O x) hg x (show cappedDist r t O x ≤ _ from le_rfl)).1) ?_
  have h : cappedDist r t O (g⁻¹ (g x)) ≤ cappedDist r t O (g x) :=
    (sub (cappedDist r t O (g x)) hg (g x) (show cappedDist r t O (g x) ≤ _ from le_rfl)).2
  simpa using h

private theorem finite_larger_orbit {r : ℝ} (hr : 0 < r) (hlt : r < necklaceRadius 5) :
    ∃ t > r, ∃ p ∈ ball leftCenter r, (orbit 5 5 t t p).Finite := by
  rcases lt_or_ge r 2 with h | h
  · obtain ⟨t, ht, ht'⟩ := exists_between h
    refine ⟨t, ht, leftCenter, mem_ball_self hr, ?_⟩
    rw [orbit_leftCenter_of_lt_two 5 5 ht']
    exact finite_singleton _
  · obtain ⟨t, ht, ht'⟩ := exists_between hlt
    have hi : (Real.cos (Real.pi / (5 : ℕ)))⁻¹ < r := by
      rw [necklace_inner_five]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    refine ⟨t, ht, necklacePoint 5, ?_, (necklace_orbit le_rfl (hi.trans ht).le ht').2.2⟩
    exact mem_ball.mpr ((Necklace.necklaceLeft_dist le_rfl
      (show necklacePoint 5 ∈ necklaceLeft 5 from ⟨0,rfl⟩)).trans_lt hi)

/-- A finite reference set has an isolated seed. Every sufficiently short ray
from the seed measures its length exactly. -/
theorem cappedDist_segment {r t : ℝ} (hrt : r < t) {O : Set ℂ} (hO : O.Finite)
    {p : ℂ} (hp : p ∈ O) (hc : p ∈ ball leftCenter r) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Icc 0 δ, p + s ∈ ball leftCenter r ∧ cappedDist r t O (p + s) = s := by
  obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.mp (hO.sdiff (t := {p})).isClosed.isOpen_compl
    p (by simp)
  refine ⟨min (t - r) (min (ε / 3) ((r - dist p leftCenter) / 2)), ?_, ?_⟩
  · have := mem_ball.mp hc
    exact lt_min (sub_pos.mpr hrt) (lt_min (by positivity) (by linarith))
  intro s hs
  obtain ⟨hs₀, hs₁⟩ := hs
  obtain ⟨hst, hsε, hsr⟩ := (show s ≤ t - r ∧ s ≤ ε / 3 ∧ s ≤ (r - dist p leftCenter) / 2 by
    simpa only [le_min_iff] using hs₁)
  have he : dist (p + s) p = s := by
    simp [dist_eq_norm, abs_of_nonneg hs₀]
  refine ⟨mem_ball.mpr (by linarith [dist_triangle (p + s) p leftCenter, mem_ball.mp hc]), ?_⟩
  unfold cappedDist
  refine le_antisymm ((min_le_right ..).trans ((infDist_le_dist_of_mem hp).trans_eq he))
    (le_min hst ?_)
  by_contra! h
  obtain ⟨y, hy, hy'⟩ := (infDist_lt_iff ⟨p,hp⟩).mp h
  have hmem : y ∈ ball p ε := mem_ball.mpr (by
    linarith [dist_triangle y (p + s) p, dist_comm y (p + s)])
  have hne : y ≠ p := fun h ↦ by subst y; exact hy'.ne he
  exact hε' hmem ⟨hy,hne⟩

theorem stable_readout_segment {r : ℝ} (hr : 0 < r) (hlt : r < necklaceRadius 5) :
    ∃ f : ℂ → ℝ, LipschitzWith 1 f ∧ OrbitReadout 5 5 r f ∧
      ∃ p : ℂ, ∃ δ > (0 : ℝ), ∀ s ∈ Icc 0 δ, p + s ∈ ball leftCenter r ∧ f (p + s) = s := by
  obtain ⟨t, ht, p, hp, hO⟩ := finite_larger_orbit hr hlt
  have h := mem_orbit_self 5 5 t t p
  exact ⟨_, cappedDist_lipschitz r t _, cappedDist_invariant (by decide) (by decide) ht
    ⟨p,h⟩ (GG_le_preserving_orbit 5 5 t t p), p, cappedDist_segment ht hO h hp⟩

/-- Continuity already forces constancy on the closed union above the threshold. -/
theorem OrbitReadout.eq_of_continuous {r : ℝ} (hr : necklaceRadius 5 ≤ r)
    {f : ℂ → ℝ} (h : OrbitReadout 5 5 r f) (hc : Continuous f)
    {p q : ℂ} (hp : p ∈ closedUnion r) (hq : q ∈ closedUnion r) : f p = f q := by
  have hd := allDense_necklaceRadius_five.mono_radius five_admissible.left_le
    five_admissible.right_le five_admissible.orders two_lt_necklaceRadius_five.le hr
  have hsub : orbit 5 5 r r p ⊆ {x | f p = f x} := by
    rintro _ ⟨g,hg,rfl⟩
    exact (h g hg p).symm
  exact closure_minimal hsub (isClosed_eq continuous_const hc) (hd.2 p hp hq)

theorem stable_readout_iff {r : ℝ} (hr : 0 < r) :
    (∃ f : ℂ → ℝ, LipschitzWith 1 f ∧ OrbitReadout 5 5 r f ∧
      ∃ p ∈ closedUnion r, ∃ q ∈ closedUnion r, f p ≠ f q) ↔ r < necklaceRadius 5 := by
  constructor
  · rintro ⟨f, hf, h, p, hp, q, hq, hne⟩
    exact lt_of_not_ge fun he ↦ hne (h.eq_of_continuous he hf.continuous hp hq)
  · intro hlt
    obtain ⟨f, hf, h, p, δ, hδ, hs⟩ := stable_readout_segment hr hlt
    obtain ⟨hp, hp'⟩ := hs 0 ⟨le_rfl,hδ.le⟩
    obtain ⟨hq, hq'⟩ := hs δ ⟨hδ.le,le_rfl⟩
    exact ⟨f, hf, h, _, Or.inl (ball_subset_closedBall hp), _, Or.inl (ball_subset_closedBall hq),
      by rw [hp', hq']; exact hδ.ne⟩

/-- A finite alphabet can be recovered even with a uniformly bounded coordinate
error about any member of the transmitted orbit. -/
theorem robust_symbols {r : ℝ} (hr : 0 < r) (hlt : r < necklaceRadius 5)
    (N : ℕ) [NeZero N] :
    ∃ f : ℂ → ℝ, LipschitzWith 1 f ∧ OrbitReadout 5 5 r f ∧
      ∃ P : Fin N → ℂ, (∀ i, P i ∈ ball leftCenter r) ∧
      ∃ ε > (0 : ℝ), ∃ D : ℝ → Fin N, ∀ i, ∀ y ∈ orbit 5 5 r r (P i),
        ∀ z : ℂ, dist z y ≤ ε → D (f z) = i := by
  classical
  obtain ⟨f, hf, h, p, δ, hδ, hs⟩ := stable_readout_segment hr hlt
  let ε := δ / (3 * (N + 1 : ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  let a := fun i : Fin N ↦ 3 * ε * i.val
  have ha (i : Fin N) : a i ∈ Icc 0 δ := by
    have hδ' : 3 * ε * ((N : ℝ) + 1) = δ := by unfold ε; field_simp
    have hi : (i.val : ℝ) < N := by exact_mod_cast i.isLt
    exact ⟨by unfold a; positivity,
      (mul_le_mul_of_nonneg_left (by linarith : (i.val : ℝ) ≤ N + 1)
        (by positivity : 0 ≤ 3 * ε)).trans_eq hδ'⟩
  have sep {i j : Fin N} (hij : i.val < j.val) : a i + 2 * ε < a j := by
    have hi : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    unfold a
    nlinarith
  let D := fun v : ℝ ↦ if hv : ∃ i, dist v (a i) ≤ ε then hv.choose else (0 : Fin N)
  refine ⟨f, hf, h, fun i ↦ p + a i, fun i ↦ (hs _ (ha i)).1, ε, hε, D, ?_⟩
  rintro i _ ⟨g,hg,rfl⟩ z hz
  have hi : dist (f z) (a i) ≤ ε := by
    simpa only [h g hg, (hs _ (ha i)).2, NNReal.coe_one, one_mul] using hf.dist_le_mul_of_le hz
  have hv : ∃ j, dist (f z) (a j) ≤ ε := ⟨i,hi⟩
  dsimp only [D]
  rw [dite_eq_left hv]
  have hj := hv.choose_spec
  rw [Real.dist_eq, abs_le] at hi hj
  rcases lt_trichotomy hv.choose.val i.val with he | he | he
  · linarith [sep he]
  · exact Fin.ext he
  · linarith [sep he]

end TDCSG.Supercritical

end
