/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.FoldStable

/-!
# Common error syndromes along a segment

A finite orbit avoiding the two boundaries admits a uniform neighborhood
on which every group element acts by a rotation followed by a translation.
Distinct small offsets along one ray then have disjoint orbits and identical
stabilizers.
-/

@[expose] public section

open Set Metric Equiv Filter Topology TDCSG.Supercritical

namespace TDCSG.Five

private theorem regular_seed {r : ℝ} (hr : 0 < r) (hlt : r < necklaceRadius 5) :
    ∃ p ∈ ball leftCenter r, (orbit 5 5 r r p).Finite ∧
      ∀ x ∈ orbit 5 5 r r p, dist x leftCenter ≠ r ∧ dist x rightCenter ≠ r := by
  rcases lt_or_ge r 2 with h | h
  · refine ⟨leftCenter, mem_ball_self hr, ?_⟩
    rw [orbit_leftCenter_of_lt_two 5 5 h]
    refine ⟨finite_singleton _, ?_⟩
    rintro x (rfl : x = leftCenter)
    refine ⟨by simpa using hr.ne, ?_⟩
    rw [dist_eq_norm, leftCenter, rightCenter, show (-1 : ℂ) - 1 = -2 by norm_num,
      norm_neg, Complex.norm_ofNat]
    exact h.ne'
  · have hi : (Real.cos (Real.pi / (5 : ℕ)))⁻¹ < r := by
      rw [necklace_inner_five]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    refine ⟨necklacePoint 5, ?_, (necklace_orbit le_rfl hi.le hlt).2.2,
      fun _ hx ↦ necklace_avoids_boundary le_rfl hi hlt hx⟩
    exact mem_ball.mpr ((Necklace.necklaceLeft_dist le_rfl
      (show necklacePoint 5 ∈ necklaceLeft 5 from ⟨0,rfl⟩)).trans_lt hi)

private theorem uniform_gap {r : ℝ} {O : Set ℂ} (hO : O.Finite)
    (ha : ∀ x ∈ O, dist x leftCenter ≠ r ∧ dist x rightCenter ≠ r) :
    ∃ δ > (0 : ℝ), (∀ x ∈ O, δ < |dist x leftCenter - r| ∧ δ < |dist x rightCenter - r|) ∧
      ∀ x ∈ O, ∀ y ∈ O, x ≠ y → 2 * δ < dist x y := by
  have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      ∀ x ∈ O, δ < |dist x leftCenter - r| ∧ δ < |dist x rightCenter - r| := by
    apply (eventually_all_finite hO).mpr
    intro x hx
    exact ((gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (ha x hx).1))).filter_mono
      nhdsWithin_le_nhds).and
        ((gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (ha x hx).2))).filter_mono
          nhdsWithin_le_nhds)
  have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ O, ∀ y ∈ O, x ≠ y → 2 * δ < dist x y := by
    apply (eventually_all_finite hO).mpr
    intro x _
    apply (eventually_all_finite hO).mpr
    intro y _
    by_cases he : x = y
    · exact Eventually.of_forall fun _ h ↦ (h he).elim
    · have h : ∀ᶠ δ : ℝ in 𝓝 0, δ < dist x y / 2 := gt_mem_nhds (half_pos (dist_pos.mpr he))
      filter_upwards [h.filter_mono nhdsWithin_le_nhds] with δ hδ _
      linarith
  exact ((eventually_mem_nhdsWithin.and (h₁.and h₂))).exists

private def RigidAt (δ : ℝ) (g : Perm ℂ) (x : ℂ) : Prop :=
  ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < δ → g (x + z) = g x + v * z

private theorem rigid_turn {r δ : ℝ} {x c : ℂ} (h : δ < |dist x c - r|) :
    RigidAt δ (diskPerm 5 c r) x := by
  have hd (z : ℂ) : dist (x + z) x = ‖z‖ := by simp [dist_eq_norm]
  rcases le_or_gt (dist x c) r with he | he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
    refine ⟨_, norm_exp_rotationAngle 5, fun z hz ↦ ?_⟩
    have hm : x + z ∈ closedBall c r := mem_closedBall.mpr (by
      linarith [dist_triangle (x + z) x c, hd z])
    change diskRotation 5 c r (x + z) = diskRotation 5 c r x + _
    rw [diskRotation_of_mem hm, diskRotation_of_mem (mem_closedBall.mpr he), rotation, rotation]
    ring
  · rw [abs_of_pos (sub_pos.mpr he)] at h
    refine ⟨1, norm_one, fun z hz ↦ ?_⟩
    have hm : x + z ∉ closedBall c r := fun ha ↦ by
      linarith [dist_triangle x (x + z) c, dist_comm x (x + z), hd z, mem_closedBall.mp ha]
    change diskRotation 5 c r (x + z) = diskRotation 5 c r x + _
    rw [diskRotation_of_notMem hm, diskRotation_of_notMem (mt mem_closedBall.mp he.not_ge),
      one_mul]

private theorem rigid_word {r δ : ℝ} {p : ℂ}
    (ha : ∀ x ∈ orbit 5 5 r r p, δ < |dist x leftCenter - r| ∧ δ < |dist x rightCenter - r|)
    {g : Perm ℂ} (hg : g ∈ GG 5 5 r r) :
    ∀ x ∈ orbit 5 5 r r p, RigidAt δ g x := by
  rw [GG_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    intro x hx
    rcases hg with rfl | rfl
    · exact rigid_turn (ha x hx).1
    · exact rigid_turn (ha x hx).2
  | one => exact fun x _ ↦ ⟨1, norm_one, fun z _ ↦ by simp⟩
  | mul g h _ hh ihg ihh =>
    rw [← GG_eq_closure] at hh
    intro x hx
    obtain ⟨v, hv, hv'⟩ := ihh x hx
    obtain ⟨w, hw, hw'⟩ := ihg _ (apply_mem_orbit hh hx)
    refine ⟨w * v, by simp [hw, hv], fun z hz ↦ ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, hv' z hz, hw' _ (by simpa [norm_mul, hv] using hz),
      mul_assoc]
  | inv g hg ih =>
    rw [← GG_eq_closure] at hg
    intro x hx
    obtain ⟨v, hv, hv'⟩ := ih _ (apply_mem_orbit (inv_mem hg) hx)
    have hv₀ : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
    refine ⟨v⁻¹, by simp [hv], fun z hz ↦ ?_⟩
    rw [Perm.inv_eq_iff_eq, hv' _ (by simpa [norm_mul, hv] using hz)]
    simp [mul_inv_cancel_left₀ hv₀]

private theorem ray_eq_iff {δ : ℝ} {x y v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hsep : x ≠ y → 2 * δ < dist x y) {s t : ℝ} (hs : s ∈ Ioo 0 δ) (ht : t ∈ Ioo 0 δ) :
    x + v * s = y + w * t ↔ s = t ∧ x = y ∧ v = w := by
  have hd (a b : ℂ) (z : ℝ) (hb : ‖b‖ = 1) (hz : 0 < z) : dist (a + b * z) a = z := by
    simp [dist_eq_norm, hb, abs_of_pos hz]
  constructor
  · intro h
    have he : x = y := by
      by_contra hn
      have ht' := hd y w t hw ht.1
      rw [← h] at ht'
      linarith [hsep hn, dist_triangle_left x y (x + v * s), dist_comm x (x + v * s),
        dist_comm y (x + v * s), hd x v s hv hs.1, hs.2, ht.2]
    subst y
    have hst := hd x v s hv hs.1
    rw [h, hd x w t hw ht.1] at hst
    subst t
    exact ⟨rfl, rfl, mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hs.1.ne') (add_left_cancel h)⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

/-- A whole open ray segment has pairwise disjoint orbits and a common stabilizer. -/
theorem common_syndrome_segment {r : ℝ} (hr : 0 < r) (hlt : r < necklaceRadius 5) :
    ∃ p : ℂ, ∃ δ > (0 : ℝ), (∀ s ∈ Ioo 0 δ, p + s ∈ ball leftCenter r) ∧
      ∀ (g h : GG 5 5 r r) (s t u : ℝ), s ∈ Ioo 0 δ → t ∈ Ioo 0 δ → u ∈ Ioo 0 δ →
      (g.val (p+s) = h.val (p+t) ↔ s = t ∧ g.val (p+u) = h.val (p+u)) := by
  obtain ⟨p, hp, hO, ha⟩ := regular_seed hr hlt
  obtain ⟨δ, hδ, hgap, hsep⟩ := uniform_gap hO ha
  have hmem := mem_orbit_self 5 5 r r p
  refine ⟨p, δ, hδ, ?_, ?_⟩
  · intro s hs
    have h := (hgap p hmem).1
    rw [abs_of_neg (sub_neg.mpr (mem_ball.mp hp))] at h
    have hd : dist (p + s) p = s := by simp [dist_eq_norm, abs_of_pos hs.1]
    exact mem_ball.mpr (by linarith [dist_triangle (p + s) p leftCenter, hs.2])
  · intro g h s t u hs ht hu
    obtain ⟨v, hv, hg⟩ := rigid_word hgap g.property _ hmem
    obtain ⟨w, hw, hh⟩ := rigid_word hgap h.property _ hmem
    have he := hsep _ (apply_mem_orbit g.property hmem) _ (apply_mem_orbit h.property hmem)
    have hn (s : ℝ) (hs : s ∈ Ioo 0 δ) : ‖(s : ℂ)‖ < δ := by
      simpa [abs_of_pos hs.1] using hs.2
    rw [hg _ (hn s hs), hh _ (hn t ht), hg _ (hn u hu), hh _ (hn u hu),
      ray_eq_iff hv hw he hs ht, ray_eq_iff hv hw he hu hu]
    simp

/-- All logical points can be chosen in a common open ball of radius one half,
with a nearby reference point that identifies the syndrome. -/
theorem exists_small_common_syndrome {r : ℝ} (hr : 0 < r) (hlt : r < necklaceRadius 5)
    (N : ℕ) :
    ∃ p : ℂ, ∃ P : Fin N → ℂ, (∀ i, P i ∈ ball leftCenter r ∧ P i ∈ ball p (1/2)) ∧
      ∀ (g h : GG 5 5 r r) (i j : Fin N),
        g.val (P i) = h.val (P j) ↔ i = j ∧ g.val p = h.val p := by
  obtain ⟨x, δ, hδ, hmem, hs⟩ := common_syndrome_segment hr hlt
  let d := min δ (1/2)
  have hd : 0 < d := lt_min hδ (by norm_num)
  let ε := d / ((N : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  let s := fun i : Fin N ↦ ε * (i.val + 1 : ℝ)
  have hsm (i : Fin N) : s i ∈ Ioo 0 d := by
    have he : ε * ((N : ℝ) + 1) = d := by unfold ε; field_simp
    have hi : (i.val : ℝ) < N := by exact_mod_cast i.isLt
    exact ⟨by unfold s; positivity,
      (mul_lt_mul_of_pos_left (add_lt_add_left hi 1) hε).trans_eq he⟩
  have hsm' (i : Fin N) : s i ∈ Ioo 0 δ := ⟨(hsm i).1, (lt_min_iff.mp (hsm i).2).1⟩
  have hinj : Function.Injective s := by
    intro i j he
    have hi : (i.val : ℝ) + 1 = j.val + 1 := mul_left_cancel₀ hε.ne' he
    exact Fin.ext (by exact_mod_cast add_right_cancel hi)
  refine ⟨x + (d/2 : ℝ), fun i ↦ x + s i, fun i ↦ ⟨hmem _ (hsm' i), ?_⟩, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have hle : d ≤ 1/2 := min_le_right ..
    constructor <;> linarith [(hsm i).1, (hsm i).2]
  · intro g h i j
    have hu : d/2 ∈ Ioo 0 δ :=
      ⟨half_pos hd, (half_lt_self hd).trans_le (min_le_left ..)⟩
    exact (hs g h _ _ _ (hsm' i) (hsm' j) hu).trans (and_congr_left' hinj.eq_iff)

theorem exists_common_syndrome {r : ℝ} (hr : 0 < r) (hlt : r < necklaceRadius 5)
    (N : ℕ) :
    ∃ p : ℂ, ∃ P : Fin N → ℂ, (∀ i, P i ∈ ball leftCenter r) ∧
      ∀ (g h : GG 5 5 r r) (i j : Fin N),
        g.val (P i) = h.val (P j) ↔ i = j ∧ g.val p = h.val p := by
  obtain ⟨p, P, hm, he⟩ := exists_small_common_syndrome hr hlt N
  exact ⟨p, P, fun i ↦ (hm i).1, he⟩

theorem exists_common_syndrome_zero {r : ℝ} (hr : 0 < r) (hlt : r < necklaceRadius 5)
    (N : ℕ) [NeZero N] :
    ∃ P : Fin N → ℂ, (∀ i, P i ∈ ball leftCenter r) ∧
      ∀ (g h : GG 5 5 r r) (i j : Fin N),
        g.val (P i) = h.val (P j) ↔ i = j ∧ g.val (P 0) = h.val (P 0) := by
  obtain ⟨p, P, hm, he⟩ := exists_common_syndrome hr hlt N
  refine ⟨P, hm, fun g h i j ↦ ?_⟩
  rw [he g h i j, he g h 0 0, and_iff_right rfl]

end TDCSG.Five

end
