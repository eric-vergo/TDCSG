/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.Attainment

/-!
# A single word on a ball

For a nonidentity action, fitting an open seed ball into a single word domain subtracts
exactly the ball radius from the available activation radius. The supremal ball size is
therefore the positive part of the slack, including when the infimum is missed.
-/

@[expose] public section

open Metric
open scoped ENNReal

namespace TDCSG.Continuation

variable {n : ℕ} {r d : ℝ} {x c : ℂ} {w : List Letter} {g : ℂ → ℂ}

private theorem dist_le_sub_of_ball_subset (hd : 0 < d) (h : ball x d ⊆ closedBall c r) :
    dist x c ≤ r - d := by
  have h' : closedBall x d ⊆ closedBall c r := by
    rw [← closure_ball _ hd.ne']
    exact closure_minimal h isClosed_closedBall
  by_cases he : x = c
  · subst c
    have hm : x + d ∈ closedBall x d := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg hd.le]
    have hb := mem_closedBall.mp (h' hm)
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg hd.le] at hb
    simpa using sub_nonneg.mpr hb
  · let a := d / ‖x - c‖
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have ha : 0 ≤ a := div_nonneg hd.le hn.le
    have he' : a * ‖x - c‖ = d := div_mul_cancel₀ _ hn.ne'
    have hm : x + a • (x - c) ∈ closedBall x d := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg ha, he']
    have hb := mem_closedBall.mp (h' hm)
    rw [dist_eq_norm, show x + a • (x - c) - c = (1 + a) • (x - c) by
      rw [add_smul, one_smul]
      abel, norm_smul_of_nonneg (by positivity), add_mul, he'] at hb
    rw [dist_eq_norm]
    linarith

theorem wordValid_ball_iff (hd : 0 < d) :
    (∀ y ∈ ball x d, WordValid n r w y y) ↔ WordValid n (r - d) w x x := by
  induction w generalizing x with
  | nil => simp [WordValid]
  | cons l w ih =>
    have hi : Isometry (l.glob n) := (disks n).isometry l
    constructor
    · intro h
      have hm := dist_le_sub_of_ball_subset (x := x) (c := l.center) (r := r) hd
        (fun y hy ↦ (h y hy).1)
      refine ⟨hm, hm, ih.mp ?_⟩
      intro z hz
      have he : l.glob n (((disks n).back l).glob n z) = z :=
        Function.LeftInverse.rightInverse_of_injective ((disks n).undo l)
          ((disks n).isometry ((disks n).back l)).injective z
      have hz' : ((disks n).back l).glob n z ∈ ball x d := by
        rw [mem_ball, ← hi.dist_eq, he]
        exact hz
      simpa only [he] using (h _ hz').2.2
    · intro h y hy
      have hm : y ∈ closedBall l.center r := by
        rw [mem_closedBall]
        linarith [dist_triangle y x l.center, mem_ball.mp hy, mem_closedBall.mp h.1]
      exact ⟨hm, hm, ih.mpr h.2.2 _ (hi.mapsTo_ball _ _ hy)⟩

/-- One word represents the entire map and works at every seed of the ball. -/
def Patch (n : ℕ) (r : ℝ) (g : ℂ → ℂ) (x : ℂ) (d : ℝ) : Prop :=
  ∃ w, globalWord n w = g ∧ ∀ y ∈ ball x d, WordValid n r w y y

theorem patch_iff_active (hd : 0 < d) : Patch n r g x d ↔ Active n (r - d) g x := by
  simp only [Patch, Active, wordValid_ball_iff hd]

theorem patch_iff_wordCost (hne : g ≠ id) (hd : 0 < d) :
    Patch n r g x d ↔ ∃ w, globalWord n w = g ∧ wordCost n w x ≤ r - d := by
  rw [patch_iff_active hd]
  constructor
  · rintro ⟨w, rfl, hw⟩
    have hr : 0 ≤ r - d := by
      cases w with
      | nil => exact (hne rfl).elim
      | cons l w => exact dist_nonneg.trans (mem_closedBall.mp hw.1)
    exact ⟨w, rfl, (wordCost_le_iff hr).mpr hw⟩
  · rintro ⟨w, rfl, hw⟩
    exact ⟨w, rfl, (wordCost_le_iff ((wordCost_nonneg n w x).trans hw)).mp hw⟩

theorem patch_of_lt_slack (hg : ∃ w, globalWord n w = g) (hd : 0 < d)
    (hs : d < r - (radius n g x).toReal) : Patch n r g x d := by
  have hr : 0 < r - d := by linarith [ENNReal.toReal_nonneg (a := radius n g x)]
  apply (patch_iff_active hd).mpr
  apply active_of_radius_lt hr
  rw [← ENNReal.ofReal_toReal (radius_lt_top_iff.mpr hg).ne, ENNReal.ofReal_lt_ofReal_iff hr]
  linarith

theorem Patch.le_slack (h : Patch n r g x d) (hne : g ≠ id) (hd : 0 < d) :
    d ≤ r - (radius n g x).toReal := by
  obtain ⟨w, rfl, hw⟩ := (patch_iff_wordCost hne hd).mp h
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (radius_le_wordCost n w x)
  rw [ENNReal.toReal_ofReal (wordCost_nonneg n w x)] at hb
  linarith

theorem radius_lt_on_ball_of_le_slack (hg : ∃ w, globalWord n w = g)
    (hs : d ≤ r - (radius n g x).toReal) {y : ℂ} (hy : y ∈ ball x d) :
    radius n g y < ENNReal.ofReal r := by
  have ht : radius n g x ≠ ∞ := (radius_lt_top_iff.mpr hg).ne
  have h : (radius n g x).toReal + dist y x < r := by linarith [mem_ball.mp hy]
  apply (radius_le_add_dist n g y x).trans_lt
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_add ENNReal.toReal_nonneg dist_nonneg]
  exact (ENNReal.ofReal_lt_ofReal_iff
    ((add_nonneg ENNReal.toReal_nonneg dist_nonneg).trans_lt h)).mpr h

/-- Zero is adjoined to give the empty family of positive patches supremum zero. -/
def patchSizes (n : ℕ) (r : ℝ) (g : ℂ → ℂ) (x : ℂ) : Set ℝ :=
  insert 0 {d | 0 < d ∧ Patch n r g x d}

theorem isLUB_patchSizes (hg : ∃ w, globalWord n w = g) (hne : g ≠ id) (r : ℝ) (x : ℂ) :
    IsLUB (patchSizes n r g x) (max 0 (r - (radius n g x).toReal)) := by
  constructor
  · rintro d (rfl | ⟨hd, hp⟩)
    · exact le_max_left _ _
    · exact le_max_of_le_right (hp.le_slack hne hd)
  · intro b hb
    have hb₀ : 0 ≤ b := hb (Set.mem_insert _ _)
    refine max_le hb₀ (le_of_not_gt fun h ↦ ?_)
    obtain ⟨d, hd, hd'⟩ := exists_between h
    have hp := hb₀.trans_lt hd
    exact hd.not_ge (hb (Or.inr ⟨hp, patch_of_lt_slack hg hp hd'⟩))

theorem sSup_patchSizes (hg : ∃ w, globalWord n w = g) (hne : g ≠ id) (r : ℝ) (x : ℂ) :
    sSup (patchSizes n r g x) = max 0 (r - (radius n g x).toReal) :=
  (isLUB_patchSizes hg hne r x).csSup_eq ⟨0, Set.mem_insert _ _⟩

theorem patch_at_slack_iff (hg : ∃ w, globalWord n w = g)
    (hs : 0 < r - (radius n g x).toReal) :
    Patch n r g x (r - (radius n g x).toReal) ↔
      ∃ w, globalWord n w = g ∧ wordCost n w x = (radius n g x).toReal := by
  rw [patch_iff_active hs, sub_sub_cancel]
  exact active_iff_attained ENNReal.toReal_nonneg (ENNReal.ofReal_toReal
    (radius_lt_top_iff.mpr hg).ne).symm

end TDCSG.Continuation

end
