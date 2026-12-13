/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DeepCoverSharp

/-!
# Exact threshold for complete coverage of contact circles

Centres are scaled by two. At and above radius two every contact is
covered by another middle-level disk. Below two the five neighbours
of the shallow centre have exposed contacts directed toward that centre.
-/

@[expose] public section

open Filter Topology Metric Complex

namespace TDCSG.Five.Label

theorem finite_deepVertices (k : ℕ) (R : ℝ) :
    (deepVertices (penroseSide k) ∩ closedBall 0 R).Finite :=
  by
    obtain ⟨u, hu, he⟩ := exists_generic_penroseSide k R
    exact (hu.finite_penroseWindow R).subset fun z h ↦
      (Set.ext_iff.mp he z).mp ⟨h.1.1, h.2⟩

private theorem deep_cover_two (k : ℕ) (z : ℂ) :
    ∃ q ∈ deepVertices (penroseSide k), ‖z - 2 * q‖ ≤ 2 := by
  obtain ⟨q, hq, hh⟩ := deep_cover k (z / 2)
  refine ⟨q, hq, ?_⟩
  rw [show z - 2 * q = 2 * (z / 2 - q) by ring, norm_mul, Complex.norm_two]
  linarith

private theorem bounded_center {z w q : ℂ} {r : ℝ} (hw : w ∈ ball z 1)
    (hq : ‖w - 2 * q‖ ≤ r) : q ∈ closedBall (0 : ℂ) (‖z‖ + r + 1) := by
  rw [mem_ball, dist_eq_norm] at hw
  rw [mem_closedBall, dist_zero_right]
  have h := norm_le_norm_sub_add (2 * q) w
  rw [norm_mul, Complex.norm_two, norm_sub_rev] at h
  linarith [norm_le_norm_sub_add w z, norm_nonneg q]

/-- Even at radius two the centre p can be excluded from the covering disk. -/
theorem deep_other_center (k : ℕ) {p z : ℂ} (hz : 2 ≤ ‖z - 2 * p‖) :
    ∃ q ∈ deepVertices (penroseSide k), q ≠ p ∧ ‖z - 2 * q‖ ≤ 2 := by
  let S := (deepVertices (penroseSide k) ∩ closedBall 0 (‖z‖ + 2 + 1)) \ {p}
  have hf : S.Finite := (finite_deepVertices k _).sdiff
  have hc : IsClosed (⋃ q ∈ S, closedBall (2 * q) 2) :=
    hf.isClosed_biUnion fun _ _ ↦ isClosed_closedBall
  let f := fun t : ℝ ↦ z + t • (z - 2 * p)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 z) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [f] using (show ContinuousAt f 0 by unfold f; fun_prop).tendsto
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ ⋃ q ∈ S, closedBall (2 * q) 2 := by
    filter_upwards [ht.eventually (ball_mem_nhds z zero_lt_one), self_mem_nhdsWithin]
      with t hnear hpos
    have hpos' : 0 < t := hpos
    obtain ⟨q, hq, hh⟩ := deep_cover_two k (f t)
    refine Set.mem_iUnion₂.mpr ⟨q, ⟨⟨hq, bounded_center hnear hh⟩, ?_⟩,
      by rwa [mem_closedBall, dist_eq_norm]⟩
    rintro rfl
    rw [show f t - 2 * q = (1 + t) • (z - 2 * q) by unfold f; rw [add_smul, one_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 + t)] at hh
    nlinarith
  obtain ⟨q, hq, hh⟩ := Set.mem_iUnion₂.mp (hc.mem_of_tendsto ht he)
  exact ⟨q, hq.1.1, hq.2, by rwa [mem_closedBall, dist_eq_norm] at hh⟩

theorem deep_contact_covered (k : ℕ) {r : ℝ} (hr : 2 ≤ r) {p z : ℂ}
    (hz : ‖z - 2 * p‖ = r) :
    ∃ q ∈ deepVertices (penroseSide k), q ≠ p ∧ ‖z - 2 * q‖ ≤ r := by
  obtain ⟨q, hq, hn, hh⟩ := deep_other_center k (hr.trans_eq hz.symm)
  exact ⟨q, hq, hn, hh.trans hr⟩

private theorem radial_strict {r : ℝ} (hr : 0 < r) (hr' : r < 2)
    {v w : ℂ} (hv : ‖v‖ = 1) (hw : 1 ≤ ‖w‖) (hne : v ≠ w) :
    r < ‖(2 - r : ℝ) • v - 2 * w‖ := by
  have hd := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [Complex.sq_norm, normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm, hv] at hd
  apply (sq_lt_sq₀ hr.le (norm_nonneg _)).mp
  rw [Complex.sq_norm, normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
    norm_smul, norm_mul, Complex.norm_two, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr'),
    hv, map_mul, map_ofNat, smul_mul_assoc, smul_re, smul_eq_mul,
    mul_left_comm v, two_mul (v * _), add_re]
  nlinarith [mul_pos (sub_pos.mpr hr') hd, mul_nonneg hr.le
    (show 0 ≤ ‖w‖ ^ 2 - 1 by nlinarith)]

theorem shallow_contact_clear (k : ℕ) (i : Fin 5) {r : ℝ} (hr : 0 < r) (hr' : r < 2)
    {q : ℂ} (hq : q ∈ deepVertices (penroseSide k)) (hne : q ≠ proj shallowCenter + dir i) :
    r < ‖2 * (proj shallowCenter + dir i) - r * dir i - 2 * q‖ := by
  rw [show 2 * (proj shallowCenter + dir i) - r * dir i - 2 * q =
    (2 - r : ℝ) • dir i - 2 * (q - proj shallowCenter) by rw [real_smul]; push_cast; ring]
  exact radial_strict hr hr' (norm_dir i) (shallow_distance k hq)
    (fun h ↦ hne (by rw [h]; abel))

/-- A neighbourhood of each inward contact is free of every other middle-level
disk. Intersecting with the tested circle gives an exposed arc. -/
theorem shallow_contact_near (k : ℕ) (i : Fin 5) {r : ℝ} (hr : 0 < r) (hr' : r < 2) :
    ∀ᶠ z in 𝓝 (2 * (proj shallowCenter + dir i) - r * dir i),
      ∀ q ∈ deepVertices (penroseSide k), q ≠ proj shallowCenter + dir i → r < ‖z - 2 * q‖ := by
  let p := proj shallowCenter + dir i
  let z := 2 * p - r * dir i
  have he : ∀ᶠ w in 𝓝 z, ∀ q ∈ deepVertices (penroseSide k) ∩ closedBall 0 (‖z‖ + r + 1),
      q ≠ p → r < ‖w - 2 * q‖ := by
    apply (eventually_all_finite (finite_deepVertices k _)).mpr
    intro q hq
    by_cases hn : q = p
    · simp [hn]
    have hc : ContinuousAt (fun w ↦ ‖w - 2 * q‖) z := by fun_prop
    exact (hc.eventually (lt_mem_nhds (shallow_contact_clear k i hr hr' hq.1 hn))).mono
      fun _ h _ ↦ h
  filter_upwards [he, ball_mem_nhds z zero_lt_one] with w hw hw' q hq hn
  by_contra! h
  exact h.not_gt (hw q ⟨hq, bounded_center hw' h⟩ hn)

/-- Radius two is the exact threshold at which every middle-level circle is covered
by the other middle-level disks. -/
theorem deep_contacts_covered_iff (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∀ p ∈ deepVertices (penroseSide k), ∀ z : ℂ, ‖z - 2 * p‖ = r →
      ∃ q ∈ deepVertices (penroseSide k), q ≠ p ∧ ‖z - 2 * q‖ ≤ r) ↔ 2 ≤ r := by
  refine ⟨fun h ↦ ?_, fun ht _ _ _ hz ↦ deep_contact_covered k ht hz⟩
  by_contra! hlt
  let p := proj shallowCenter + dir 0
  have he : ‖2 * p - r * dir 0 - 2 * p‖ = r := by
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_mul, norm_dir, mul_one,
      norm_real, Real.norm_eq_abs, abs_of_pos hr]
  obtain ⟨q, hq, hn, hh⟩ := h p (shallow_neighbor k 0) _ he
  exact hh.not_gt (shallow_contact_clear k 0 hr hlt hq hn)

end TDCSG.Five.Label

end
