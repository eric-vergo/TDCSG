/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ModelDensity
public import TDCSG.Walls.DecagonRegular

/-!
# Geometry and repetitivity of rational switch limits

For p, q > 0 the limit at scale p/q is Delone, Meyer and aperiodic.
It is repetitive exactly when q does not divide p.
-/

@[expose] public section

open Filter
open scoped goldenRatio Topology Pointwise

namespace TDCSG.Five

/-- Distinct points have a common positive lower bound on their distance. -/
def UniformlyDiscrete (S : Set ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖x - y‖

/-- A Delone set has bounded gaps and positive separation. -/
def IsDelone (S : Set ℂ) : Prop := RelativelyDense S ∧ UniformlyDiscrete S

/-- A Meyer set has bounded gaps and uniformly discrete differences. -/
def IsMeyer (S : Set ℂ) : Prop := RelativelyDense S ∧ UniformlyDiscrete (S - S)

/-- No nonzero translation preserves the point set. -/
def IsAperiodic (S : Set ℂ) : Prop := ∀ t : ℂ, (∀ z : ℂ, z ∈ S ↔ z + t ∈ S) → t = 0

/-- Offsets preserving membership and nonmembership throughout the closed observation disk. -/
def patchReturns (S : Set ℂ) (c : ℂ) (r : ℝ) : Set ℂ :=
  {t | ∀ z : ℂ, ‖z - c‖ ≤ r → (z ∈ S ↔ z + t ∈ S)}

/-- Each patch recurs with bounded gaps, allowing arbitrary observation centres. -/
def IsRepetitive (S : Set ℂ) : Prop :=
  ∀ (c : ℂ) (r : ℝ), 0 ≤ r → RelativelyDense (patchReturns S c r)

namespace Label

private def BoundedLift (S : Set ℂ) (B : ℝ) : Prop :=
  ∀ z ∈ S, ∃ a : Label, weight a = 0 ∧ proj a = z ∧ ‖internal a‖ ≤ B

private theorem BoundedLift.sub {S : Set ℂ} {B : ℝ} (h : BoundedLift S B) :
    BoundedLift (S - S) (B + B) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨a, ha, rfl, hi⟩ := h x hx
  obtain ⟨b, hb, rfl, hj⟩ := h y hy
  exact ⟨a - b, by rw [map_sub, ha, hb, sub_zero], map_sub _ _ _,
    by rw [internal_sub]; exact (norm_sub_le _ _).trans (add_le_add hi hj)⟩

private theorem BoundedLift.discrete {S : Set ℂ} {B : ℝ} (h : BoundedLift S B) :
    UniformlyDiscrete S := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((B + B) / longChord) Real.one_lt_goldenRatio
  refine ⟨shortChord * (φ - 1) ^ k, mul_pos shortChord_pos
    (pow_pos (sub_pos.mpr Real.one_lt_goldenRatio) _), fun x hx y hy hne ↦ ?_⟩
  obtain ⟨a, ha, hp, hi⟩ := h.sub (x - y) ⟨x, hx, y, hy, rfl⟩
  have hn : a ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.mp (hp.symm.trans (map_zero _)))
  rw [← hp]
  by_contra! hlt
  have hm := (internal_lower_of_proj_lt k ha hn hlt).trans hi
  have hl := (div_lt_iff₀ longChord_pos).mp hk
  rw [mul_comm] at hl
  exact hl.not_ge ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (Nat.le_succ k)) longChord_pos.le).trans hm)

private theorem boundedLift_limit (p q : ℕ) (hq : 0 < q) :
    BoundedLift (rationalSwitchLimit p q) (2 * p * φ) := by
  rintro _ ⟨a, ha, rfl, hg⟩
  exact ⟨a, ha, rfl, norm_internal_le_of_labelGauge hq ha hg⟩

private theorem mem_limit_proj {p q : ℕ} {a : Label} (ha : weight a = 0) :
    proj a ∈ rationalSwitchLimit p q ↔
      (q : ℝ) * internalGauge (internal a) ≤ 2 * p * (2 + (φ - 1)) := by
  rw [← labelGauge_eq_internalGauge ha]
  constructor
  · rintro ⟨b, hb, he, hg⟩
    rwa [eq_of_weight_proj (hb.trans ha.symm) he] at hg
  · exact fun hg ↦ ⟨a, ha, rfl, hg⟩

theorem continuous_internalGauge : Continuous internalGauge := by
  unfold internalGauge
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
    (Complex.continuous_re.comp (continuous_id.mul continuous_const)).abs)

private theorem dense_limit (p q : ℕ) (hp : 0 < p) :
    RelativelyDense (rationalSwitchLimit p q) := by
  have ht : Continuous fun u ↦ (q : ℝ) * internalGauge u :=
    continuous_const.mul continuous_internalGauge
  have hg : (q : ℝ) * internalGauge 0 < 2 * p * (2 + (φ - 1)) := by
    simp only [internalGauge, zero_mul, Complex.zero_re, abs_zero, Finset.sum_const_zero, mul_zero]
    exact mul_pos (by positivity) (by linarith [Real.goldenRatio_pos])
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp
    (ht.continuousAt.eventually (gt_mem_nhds hg))
  apply (relativelyDense_internalDisk hε).mono
  rintro _ ⟨a, ha, rfl, hi⟩
  exact (mem_limit_proj ha).mpr (he (y := internal a) (by simpa using hi)).le

private theorem internal_inj_zero {a : Label} (ha : weight a = 0) (hi : internal a = 0) :
    a = 0 := by
  funext j
  have h := golden_residual_eq ha j
  rw [hi, zero_mul, Complex.zero_re, mul_zero] at h
  exact (eq_zero_of_add_mul_phi_eq_zero (a := -a j - goldenStep a j) (b := a j)
    (by push_cast; linarith)).2

/-- The internal projections of multiples of a period would all be bounded. -/
theorem rationalSwitchLimit_aperiodic (p q : ℕ) (hq : 0 < q) :
    IsAperiodic (rationalSwitchLimit p q) := by
  intro t ht
  have hz : 0 ∈ rationalSwitchLimit p q := by
    refine ⟨0, map_zero _, map_zero _, ?_⟩
    simp only [labelGauge, map_zero, Pi.zero_apply, Int.cast_zero, mul_zero, sub_zero, abs_zero,
      Finset.sum_const_zero]
    exact mul_nonneg (by positivity) (by linarith [Real.goldenRatio_pos])
  have hm (n : ℕ) : n • t ∈ rationalSwitchLimit p q := by
    induction n with
    | zero => rwa [zero_smul]
    | succ n ih => rw [succ_nsmul]; exact (ht _).mp ih
  obtain ⟨a, ha, hp, -⟩ := boundedLift_limit p q hq t (by simpa using hm 1)
  suffices hi : internal a = 0 by rw [← hp, internal_inj_zero ha hi, map_zero]
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (2 * p * φ / ‖internal a‖)
  obtain ⟨b, hb, he, hi⟩ := boundedLift_limit p q hq _ (hm n)
  have he' : b = n • a := eq_of_weight_proj (by rw [map_nsmul, ha, smul_zero, hb])
    (by rw [map_nsmul, hp, he])
  rw [he', internal_nsmul, norm_mul, Complex.norm_natCast] at hi
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hn').not_ge hi

private theorem stable_gauge {p q : ℕ} (h : ¬ q ∣ p) {a : Label} (ha : weight a = 0) :
    ∀ᶠ u : ℂ in 𝓝 0, (q : ℝ) * internalGauge (internal a) ≤ 2 * p * (2 + (φ - 1)) ↔
      (q : ℝ) * internalGauge (internal a + u) ≤ 2 * p * (2 + (φ - 1)) := by
  have hn : (q : ℝ) * internalGauge (internal a) ≠ 2 * p * (2 + (φ - 1)) := by
    rw [← labelGauge_eq_internalGauge ha]
    exact fun he ↦ h ((labelGauge_eq_budget_iff p q).mp ⟨a, ha, he⟩)
  have ht : Tendsto (fun u : ℂ ↦ (q : ℝ) * internalGauge (internal a + u)) (𝓝 0)
      (𝓝 ((q : ℝ) * internalGauge (internal a))) := by
    have hc : Continuous fun u : ℂ ↦ (q : ℝ) * internalGauge (internal a + u) :=
      continuous_const.mul (continuous_internalGauge.comp (continuous_const.add continuous_id))
    simpa using hc.tendsto 0
  rcases hn.lt_or_gt with hl | hg
  · exact (ht.eventually (gt_mem_nhds hl)).mono fun _ hu ↦ iff_of_true hl.le hu.le
  · exact (ht.eventually (lt_mem_nhds hg)).mono fun _ hu ↦ iff_of_false hg.not_ge hu.not_ge

private theorem stable_labels {p q : ℕ} (hq : 0 < q) (h : ¬ q ∣ p) (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b : Label, weight b = 0 → ‖internal b‖ < ε →
      ∀ a : Label, weight a = 0 → ‖proj a‖ ≤ R →
        (proj a ∈ rationalSwitchLimit p q ↔ proj (a + b) ∈ rationalSwitchLimit p q) := by
  let B := 2 * p * φ
  have hs := finite_window 0 R (B + 1)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_all_finite hs).mpr (fun _ ha ↦ stable_gauge h ha.1))
  refine ⟨min ε 1, lt_min hε zero_lt_one, fun b hb hi a ha hr ↦ ?_⟩
  have hab : weight (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
  by_cases hu : ‖internal a‖ ≤ B + 1
  · rw [mem_limit_proj ha, mem_limit_proj hab, internal_add]
    exact he (y := internal b) (by simpa using (lt_min_iff.mp hi).1) a ⟨ha, hr, hu⟩
  have hbound (d : Label) (hd : weight d = 0) (hm : proj d ∈ rationalSwitchLimit p q) :
      ‖internal d‖ ≤ B := by
    obtain ⟨e, hw, hp, hh⟩ := boundedLift_limit p q hq _ hm
    rwa [eq_of_weight_proj (hw.trans hd.symm) hp] at hh
  refine iff_of_false (fun hm ↦ hu ((hbound a ha hm).trans (le_add_of_nonneg_right zero_le_one)))
    (fun hm ↦ hu ?_)
  have hh := hbound _ hab hm
  rw [internal_add] at hh
  calc
    ‖internal a‖ = ‖internal a + internal b - internal b‖ := by rw [add_sub_cancel_right]
    _ ≤ B + 1 := (norm_sub_le _ _).trans (add_le_add hh (lt_min_iff.mp hi).2.le)

/-- Away from integral scales every bounded patch has relatively dense exact returns. -/
theorem rationalSwitchLimit_repetitive {p q : ℕ} (hq : 0 < q) (h : ¬ q ∣ p) :
    IsRepetitive (rationalSwitchLimit p q) := by
  intro c r _
  obtain ⟨ε, hε, he⟩ := stable_labels hq h (r + ‖c‖)
  apply (relativelyDense_internalDisk hε).mono
  rintro _ ⟨b, hb, rfl, hi⟩ z hz
  have hr : ‖z‖ ≤ r + ‖c‖ := by
    calc
      ‖z‖ = ‖z - c + c‖ := by rw [sub_add_cancel]
      _ ≤ r + ‖c‖ := (norm_add_le _ _).trans (add_le_add_left hz _)
  have hm (a : Label) (ha : weight a = 0) (hp : proj a = z) :
      z ∈ rationalSwitchLimit p q ↔ z + proj b ∈ rationalSwitchLimit p q := by
    have ht := he b hb hi a ha (by rwa [hp])
    rwa [map_add, hp] at ht
  constructor
  · intro hz'
    obtain ⟨a, ha, hp, -⟩ := boundedLift_limit p q hq _ hz'
    exact (hm a ha hp).mp hz'
  · intro hz'
    obtain ⟨a, ha, hp, -⟩ := boundedLift_limit p q hq _ hz'
    exact (hm (a - b) (by rw [map_sub, ha, hb, sub_zero])
      (by rw [map_sub, hp, add_sub_cancel_right])).mpr hz'

/-- The whole scaled pentagon fits inside one disk. Its unique occurrence precludes repetition. -/
theorem rationalSwitchLimit_not_repetitive (p q : ℕ) (hq : 0 < q) :
    ¬ IsRepetitive (rationalSwitchLimit (q * p) q) := by
  intro h
  obtain ⟨R, -, hR⟩ := h 0 (p * shortChord)
    (mul_nonneg (Nat.cast_nonneg _) shortChord_pos.le)
  obtain ⟨t, ht, hd⟩ := hR ((R + 1 : ℝ) : ℂ)
  have he : t = 0 := by
    apply (rational_adjacent_translate_iff p q hq t).mp
    intro i
    rw [add_comm]
    apply (ht _ ?_).mp
    · simpa using (rational_adjacent_translate_iff p q hq 0).mpr rfl i
    · rw [sub_zero, nsmul_eq_mul, norm_mul, Complex.norm_natCast, norm_proj_goldenRoot,
        pow_zero, mul_one]
  rw [he, sub_zero, Complex.norm_real, Real.norm_eq_abs] at hd
  linarith [le_abs_self (R + 1)]

theorem rationalSwitchLimit_repetitive_iff (p q : ℕ) (hq : 0 < q) :
    IsRepetitive (rationalSwitchLimit p q) ↔ ¬ q ∣ p := by
  refine ⟨fun hr hd ↦ ?_, rationalSwitchLimit_repetitive hq⟩
  obtain ⟨n, rfl⟩ := hd
  exact rationalSwitchLimit_not_repetitive n q hq hr

/-- The rational switch limits are aperiodic Meyer sets. Exactly the nonintegral
scales are repetitive, with equality of patches throughout each observation disk. -/
theorem rationalSwitchLimit_modelSet (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    IsDelone (rationalSwitchLimit p q) ∧ IsMeyer (rationalSwitchLimit p q) ∧
    IsAperiodic (rationalSwitchLimit p q) ∧ (IsRepetitive (rationalSwitchLimit p q) ↔ ¬ q ∣ p) := by
  have hd := dense_limit p q hp
  have hb := boundedLift_limit p q hq
  exact ⟨⟨hd, hb.discrete⟩, ⟨hd, hb.sub.discrete⟩, rationalSwitchLimit_aperiodic p q hq,
    rationalSwitchLimit_repetitive_iff p q hq⟩

end Label

end TDCSG.Five

end
