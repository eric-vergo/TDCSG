/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FixedLens
public import TDCSG.CriticalRadius.FrameRate

/-!
# Uniform finite-frame approximation on the fixed lens

Use the same frame budget at every seed in the lens. The minimum and
maximum of the resulting continuous function approximate the first
and overlap thresholds with the same one-sided error.
-/

@[expose] public section

open Metric Set TDCSG.Supercritical TDCSG.CriticalRadius.ProjectionHeight
open TDCSG.CriticalRadius.FrameRate

namespace TDCSG.CriticalRadius.FixedLens

/-- Radii admitting at least `k + 2` distinct affine frames at this seed. -/
def tests (m n k : ℕ) (p : ℂ) : Set ℝ :=
  {r | ((k + 2 : ℕ) : ℕ∞) ≤ (frames m n (closedBall p r)).encard}

/-- Threshold for the finite test at a fixed seed. -/
noncomputable def approx (m n k : ℕ) (p : ℂ) : ℝ :=
  sInf (tests m n k p)

variable {m n k : ℕ} {p : ℂ} {r B L : ℝ}

private theorem lcm_ne (h : Admissible m n) : m.lcm n ≠ 0 := by
  have := three_le_lcm h
  omega

/-- At a fixed seed the short supports give finitely many closed rays. -/
theorem isClosed_tests (h : Admissible m n) (k : ℕ) (p : ℂ) :
    IsClosed (tests m n k p) := by
  let U := {a | CyclotomicSize (m.lcm n) (2 * (↑(k + 1 : ℕ) : ℝ) - 1) a}
  let T := {A : Set ℂ | A ⊆ U ∧ ((k + 2 : ℕ) : ℕ∞) ≤ (frames m n A).encard}
  have hU : U.Finite := finite_cyclotomicSize (three_le_lcm h) _
  have hT : T.Finite := hU.finite_subsets.subset fun _ ha ↦ ha.1
  have he : tests m n k p = ⋃ A ∈ T, ⋂ a ∈ A, Ici (dist a p) := by
    ext r
    simp only [mem_iUnion, mem_iInter, mem_Ici]
    constructor
    · intro hr
      obtain ⟨F, B, _, hF, _, hsub, hb, hp⟩ := short_support (lcm_ne h) (k + 1) hr
      have hs : (F : Set (ℂ × ℂ)) ⊆ frames m n B := by
        intro f hf
        obtain ⟨i, _, hi⟩ := hp f hf
        exact ⟨i, hi⟩
      refine ⟨B, ⟨fun a ha ↦ hb a ha, ?_⟩, hsub⟩
      simpa only [encard_coe_eq_coe_finsetCard, hF] using encard_le_encard hs
    · rintro ⟨A, ⟨_, hc⟩, ha⟩
      exact hc.trans (encard_le_encard (frames_mono (show A ⊆ closedBall p r from ha)))
  rw [he]
  exact hT.isClosed_biUnion fun _ _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_Ici

private theorem value_mem (h : Admissible m n) (k : ℕ) (p : ℂ) :
    value m n p ∈ tests m n k p := by
  have hi : (frames m n (closedBall p (value m n p))).Infinite := by
    intro hf
    apply (infinite_iff h (p := p)).mpr le_rfl
    rw [← image_frames_eq_orbit (lcm_ne h)]
    exact hf.image _
  change ((k + 2 : ℕ) : ℕ∞) ≤ (frames m n (closedBall p (value m n p))).encard
  rw [hi.encard_eq]
  exact le_top

private theorem least (h : Admissible m n) (k : ℕ) (p : ℂ) :
    IsLeast (tests m n k p) (approx m n k p) := by
  have hb : BddBelow (tests m n k p) :=
    ⟨0, fun _ hr ↦ nonneg_of_mem_radii (m := m) (n := n) (k := k) ⟨p, hr⟩⟩
  exact ⟨(isClosed_tests h k p).csInf_mem ⟨_, value_mem h k p⟩ hb,
    fun _ hr ↦ csInf_le hb hr⟩

theorem mem_tests_iff (h : Admissible m n) :
    r ∈ tests m n k p ↔ approx m n k p ≤ r :=
  ⟨fun hr ↦ (least h k p).2 hr, fun hr ↦ ((least h k p).1 :
    ((k + 2 : ℕ) : ℕ∞) ≤ _).trans (encard_le_encard (frames_mono
      (closedBall_subset_closedBall hr)))⟩

theorem lipschitz_approx (h : Admissible m n) (k : ℕ) : LipschitzWith 1 (approx m n k) := by
  have aux (x y : ℂ) : approx m n k y ≤ approx m n k x + dist x y := by
    apply (mem_tests_iff h).mp
    exact ((least h k x).1 : ((k + 2 : ℕ) : ℕ∞) ≤ _).trans
      (encard_le_encard (frames_mono (closedBall_subset_closedBall' le_rfl)))
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  constructor
  · rw [dist_comm]
    exact sub_le_iff_le_add'.mpr (aux y x)
  · exact sub_le_iff_le_add'.mpr (aux x y)

/-- The same error bound holds at every point of the fixed lens. -/
theorem uniform_gap (h : Admissible m n) (hB : 2 ≤ B) (hU : overlapSuperRadius m n ≤ B)
    (hL : 1 ≤ L) (hk : coefficient (m.lcm n) B * L ^ exponent (m.lcm n) < (k : ℝ) + 2)
    (hp : p ∈ overlap (radius m n)) :
    value m n p - approx m n k p ∈ Icc 0 (3 / L) := by
  have he := (mem_tests_iff h).mp (value_mem h k p)
  have hv := value_le_overlapSuperRadius h (entry_le_iff.mp
    ((entry_le_iff.mpr hp).trans (radius_le h)))
  have hi := infinite_of_count_lt h (he.trans (hv.trans hU)) hB hL
    (k := k + 2) (by push_cast; exact hk) (p := p) (least h k p).1
  exact ⟨sub_nonneg.mpr he, sub_le_iff_le_add'.mpr ((infinite_iff h).mp hi)⟩

/-- The minimum, maximum and clamped maximum have a common one-sided error. -/
theorem threshold_gaps_on (h : Admissible m n) (hB : 2 ≤ B) (hU : overlapSuperRadius m n ≤ B)
    (hL : 1 ≤ L) (hk : coefficient (m.lcm n) B * L ^ exponent (m.lcm n) < (k : ℝ) + 2)
    {K : Set ℂ} (hc : IsCompact K) (hl : rimSeeds m n ⊆ K) (hr : K ⊆ overlap (radius m n)) :
    let V := approx m n k '' K
    ∃ a b : ℝ, IsLeast V a ∧ IsGreatest V b ∧ firstRadius m n - a ∈ Icc 0 (3 / L) ∧
      overlapSuperRadius m n - b ∈ Icc 0 (3 / L) ∧ superRadius m n - max 2 b ∈ Icc 0 (3 / L) := by
  obtain ⟨⟨⟨x, hx, hx'⟩, hmin⟩, ⟨⟨y, hy, hy'⟩, hmax⟩⟩ :=
    extrema h hc hl (fun _ hp ↦ entry_le_iff.mp ((entry_le_iff.mpr (hr hp)).trans (radius_le h)))
  have hf : ContinuousOn (approx m n k) K :=
    (lipschitz_approx h k).continuous.continuousOn
  obtain ⟨u, hu, hu'⟩ := hc.exists_isMinOn ⟨x, hx⟩ hf
  obtain ⟨v, hv, hv'⟩ := hc.exists_isMaxOn ⟨x, hx⟩ hf
  have hg {z : ℂ} (hz : z ∈ K) := uniform_gap h hB hU hL hk (hr hz)
  have h₁ : firstRadius m n - approx m n k u ∈ Icc 0 (3 / L) :=
    ⟨sub_nonneg.mpr ((hu' hx).trans ((sub_nonneg.mp (hg hx).1).trans_eq hx')),
      (sub_le_sub (hmin (mem_image_of_mem _ hu)) le_rfl).trans (hg hu).2⟩
  have h₂ : overlapSuperRadius m n - approx m n k v ∈ Icc 0 (3 / L) := by
    refine ⟨sub_nonneg.mpr ((sub_nonneg.mp (hg hv).1).trans (hmax (mem_image_of_mem _ hv))), ?_⟩
    rw [← hy']
    exact (sub_le_sub le_rfl (hv' hy)).trans (hg hy).2
  refine ⟨_, _, ⟨⟨u, hu, rfl⟩, ?_⟩, ⟨⟨v, hv, rfl⟩, ?_⟩, h₁, h₂, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hu' hp
  · rintro _ ⟨p, hp, rfl⟩
    exact hv' hp
  · rw [superRadius_eq_max_two_overlapSuperRadius h]
    have hle := sub_nonneg.mp h₂.1
    exact ⟨sub_nonneg.mpr (max_le_max le_rfl hle), by
      have := h₂.2
      grind⟩

/-- Three simultaneous bounds on the fixed lens. -/
theorem threshold_gaps (h : Admissible m n) (hB : 2 ≤ B) (hU : overlapSuperRadius m n ≤ B)
    (hL : 1 ≤ L) (hk : coefficient (m.lcm n) B * L ^ exponent (m.lcm n) < (k : ℝ) + 2) :
    let V := approx m n k '' overlap (radius m n)
    ∃ a b : ℝ, IsLeast V a ∧ IsGreatest V b ∧ firstRadius m n - a ∈ Icc 0 (3 / L) ∧
      overlapSuperRadius m n - b ∈ Icc 0 (3 / L) ∧ superRadius m n - max 2 b ∈ Icc 0 (3 / L) := by
  exact threshold_gaps_on h hB hU hL hk (isCompact_overlap _) (subset_lens h) Subset.rfl

/-- The same three bounds on the closure of the finitely recognizable seed set. -/
theorem closure_gaps (h : Admissible m n) (hB : 2 ≤ B) (hU : overlapSuperRadius m n ≤ B)
    (hL : 1 ≤ L) (hk : coefficient (m.lcm n) B * L ^ exponent (m.lcm n) < (k : ℝ) + 2) :
    let V := approx m n k '' closure (rimSeeds m n)
    ∃ a b : ℝ, IsLeast V a ∧ IsGreatest V b ∧ firstRadius m n - a ∈ Icc 0 (3 / L) ∧
      overlapSuperRadius m n - b ∈ Icc 0 (3 / L) ∧ superRadius m n - max 2 b ∈ Icc 0 (3 / L) := by
  have hs := closure_minimal (subset_lens h) (isCompact_overlap _).isClosed
  exact threshold_gaps_on h hB hU hL hk
    ((isCompact_overlap _).of_isClosed_subset isClosed_closure hs) subset_closure hs

end TDCSG.CriticalRadius.FixedLens
