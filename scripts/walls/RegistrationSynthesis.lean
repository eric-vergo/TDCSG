/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Returning experiments and exact registration at four
-/

open Metric Set TDCSG TDCSG.Scan TDCSG.Supercritical TDCSG.Five TDCSG.Five.EdgeTranscript

open scoped Topology

namespace RegistrationSynthesis

theorem zero_central : (0 : ℂ) ∈ Central 4 :=
  ⟨mem_orbit_self .., mem_ball_self (by linarith [criticalRadius_lt_five_halves])⟩

/-- The same scan works for the whole union. At each central site one can match
even this scan and an arbitrary extra depth while missing the chosen set. -/
theorem localization_and_collision {ε : ℝ} (hε : 0 < ε)
    {S : Set ℂ} (hS : ∀ L : ℝ, (S ∩ closedBall 0 L).Finite) :
    ∃ w, (∀ p, applyWord 5 4 w p = p) ∧
      (∀ p ∈ closedUnion 4, ∀ q ∈ closedUnion 4, bits 5 4 w p = bits 5 4 w q → dist p q < ε) ∧
      ∀ x ∈ Central 4, ∀ N, ∃ y ∈ Central 4 \ S, 0 < dist x y ∧ dist x y < ε ∧
        Same 5 4 N x y ∧ bits 5 4 w x = bits 5 4 w y := by
  obtain ⟨w, hw, hs⟩ := finite_scan necklaceRadius_five_lt_four.le hε
  refine ⟨w, hw, hs, fun x hx N ↦ ?_⟩
  obtain ⟨k, hk⟩ := (eventually_collision (N := max N w.length) hS hx hx
    (offRims_four hx.1) (offRims_four hx.1)).exists
  have hb := hk.2.2.1 w (le_max_right ..)
  refine ⟨_, hk.1, dist_pos.mpr ?_,
    hs _ (orbit_zero_four_subset hx.1) _ (orbit_zero_four_subset hk.1.1.1) hb,
    fun v hv ↦ hk.2.2.1 v (hv.trans (le_max_left ..)), hb⟩
  simpa using chordScale_ne_zero k

/-- The depth required for a positive certificate of inequality to one marked site
is unbounded, even though each unequal site admits such a certificate. -/
theorem unbounded_depth (z : Central 4) :
    (∀ y ∈ ({z}ᶜ : Set (Central 4)), Certificate 5 4 {z}ᶜ y) ∧
      ¬ ∃ N, ∀ y ∈ ({z}ᶜ : Set (Central 4)), ¬ Same 5 4 N z y := by
  have hD : Central 4 ⊆ orbit 5 5 4 4 0 := inter_subset_left
  refine ⟨(certificates_four_iff_isOpen hD).mpr isClosed_singleton.isOpen_compl, ?_⟩
  rintro ⟨N, hN⟩
  obtain ⟨_, _, _, h⟩ := localization_and_collision (show (0 : ℝ) < 1 by norm_num)
    (S := {z.val}) (fun _ ↦ (finite_singleton _).inter_of_left _)
  obtain ⟨y, hy, -, -, hsame, -⟩ := h z z.property N
  exact hN ⟨y, hy.1⟩ (fun he ↦ hy.2 (congrArg Subtype.val he)) hsame

/-- Each fixed pair can be separated by one returning word. -/
theorem fixed_pair (x y : Central 4) (hxy : x ≠ y) :
    ∃ w, (∀ p, applyWord 5 4 w p = p) ∧ bits 5 4 w x ≠ bits 5 4 w y := by
  obtain ⟨w, hw, hs⟩ := (unbounded_depth y).1 x hxy
  exact ⟨w, hw, fun he ↦ hs y he rfl⟩

/-- A counterexample if reachable rims are allowed. The left disk cuts the union
at the real point three. The first bit detects its closed side. -/
theorem rim_counterexample :
    ∃ S : Set (closedUnion 4), (∀ x ∈ S, Certificate 5 4 S x) ∧ ¬ IsOpen S := by
  let S : Set (closedUnion 4) := {x | x.val ∈ closedBall Letter.a.center 4}
  refine ⟨S, fun x hx ↦ ?_, ?_⟩
  · refine ⟨schedule [[Letter.a]], apply_schedule 5 4 _, fun y hy ↦ ?_⟩
    exact (bits_cons_eq.mp (bits_of_schedule hy (by simp : [Letter.a] ∈ [[Letter.a]]))).1.mp hx
  have hd (a b : ℝ) : dist (a : ℂ) (b : ℂ) = |a - b| := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let x : closedUnion 4 := ⟨((3 : ℝ) : ℂ), .inl (by
    norm_num [leftDisk, leftCenter, dist_eq_norm])⟩
  have hx : x ∈ S := by
    change dist ((3 : ℝ) : ℂ) Letter.a.center ≤ 4
    norm_num [Letter.center, leftCenter, dist_eq_norm]
  intro ho
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho x hx
  let t := min (ε / 2) 1
  have ht : 0 < t := lt_min (half_pos hε) zero_lt_one
  have h₁ : t ≤ 1 := min_le_right ..
  have hr : ((3 + t : ℝ) : ℂ) ∈ closedUnion 4 := by
    right
    rw [rightDisk, mem_closedBall, rightCenter, ← Complex.ofReal_one, hd, abs_le]
    constructor <;> linarith
  have hnear : (⟨_, hr⟩ : closedUnion 4) ∈ ball x ε := by
    change dist ((3 + t : ℝ) : ℂ) ((3 : ℝ) : ℂ) < ε
    rw [hd, add_sub_cancel_left, abs_of_pos ht]
    exact (min_le_left ..).trans_lt (half_lt_self hε)
  have hl : dist ((3 + t : ℝ) : ℂ) Letter.a.center ≤ 4 := hb hnear
  rw [Letter.center, leftCenter, ← Complex.ofReal_one, ← Complex.ofReal_neg, hd, abs_le] at hl
  linarith [hl.2]

local notation "R" => criticalRadius 5

/-- At criticality each zero-orbit site can be localized against arbitrary competitors,
while one ball in the open union is completely invisible to the same tests. -/
theorem critical_contrast :
    (∀ x : closedUnion R, x.val ∈ orbit 5 5 R R 0 →
      ∀ S : Set (closedUnion R), Certificate 5 R S x ↔ S ∈ 𝓝 x) ∧
    (∃ S : Set (closedUnion R), IsOpen S ∧ ∃ x ∈ S, ¬ Certificate 5 R S x) := by
  constructor
  · intro x hx S
    refine certificate_critical_iff_mem_nhds ?_ (fun _ ↦ offRims_critical hx)
    rw [CriticalRadius.orbit_eq_of_mem hx]
    exact CriticalRadius.infinite_orbit_zero_five CriticalRadius.criticalRadius_five.ge
  have hr : 0 < R := by rw [CriticalRadius.criticalRadius_five]; positivity
  obtain ⟨z, δ, hδ, hu, hb⟩ := blind_ball hr (by linarith [five_half_margin])
  obtain ⟨p, hp, q, hq, hpq⟩ := (infinite_of_mem_nhds z (ball_mem_nhds z hδ)).nontrivial
  let x : closedUnion R := ⟨p, openUnion_subset_closedUnion R (hu hp)⟩
  let y : closedUnion R := ⟨q, openUnion_subset_closedUnion R (hu hq)⟩
  refine ⟨{y}ᶜ, isClosed_singleton.isOpen_compl, x, fun e ↦ hpq (congrArg Subtype.val e), ?_⟩
  rintro ⟨w, -, hw⟩
  exact hw y (hb p hp q hq w) rfl

end RegistrationSynthesis

#print axioms Scan.certificate_of_mem_nhds
#print axioms Scan.certificate_iff_mem_nhds
#print axioms Scan.certificates_iff_isOpen
#print axioms dist_sq_eq_one_add_two_mul
#print axioms offRims_of_not_isIntegral_half
#print axioms offRims_four
#print axioms necklaceRadius_five_lt_four
#print axioms orbit_zero_four_subset
#print axioms certificates_four_iff_isOpen
#print axioms Halts.eventually_off_target_four
#print axioms no_certificate_four
#print axioms RegistrationSynthesis.zero_central
#print axioms RegistrationSynthesis.localization_and_collision
#print axioms RegistrationSynthesis.unbounded_depth
#print axioms RegistrationSynthesis.fixed_pair
#print axioms RegistrationSynthesis.rim_counterexample
#print axioms Scan.Certificate.mem_nhds
#print axioms Scan.certificate_critical_of_mem_nhds
#print axioms Scan.certificate_critical_iff_mem_nhds
#print axioms offRims_critical
#print axioms certificates_critical_iff_isOpen
#print axioms RegistrationSynthesis.critical_contrast
