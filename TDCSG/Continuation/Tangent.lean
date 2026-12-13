/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.TangentPath

/-!
# A missed infimum for two circular disks

The turn about zero has infinite order. The turn about one has order eight.
-/

@[expose] public section

open scoped ENNReal

namespace TDCSG.Continuation.Tangent

/-- Above the threshold a single choice of free center suffices for the entire word. -/
theorem exists_below {s : ℝ} (hs : 9 / 10 < s) :
    ∃ w, disks.run w = shift ∧ disks.price w seed < s := by
  have ho : IsOpen {u : Circle | Fits s (u : ℂ)} := (open_fits s).preimage continuous_subtype_val
  obtain ⟨k, hk⟩ := dense_left.exists_mem_open ho
    ⟨⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩, trial hs⟩
  change Fits s (↑(left ^ k) : ℂ) at hk
  rw [Circle.coe_zpow] at hk
  exact path ⟨k, rfl⟩ (by rw [norm_seed]; linarith) hk

theorem bounded (S : System Step ℂ) (hc : ∀ i z, S.cost i z = ‖z - i.center‖)
    (hb : ∀ i, (S.back i).center = i.center) (w : List Step) (x : ℂ) (hx : ‖x‖ < 2)
    (hw : S.price w x < 1) : ‖S.run w x‖ < 2 := by
  induction w generalizing x with
  | nil => exact hx
  | cons i w ih =>
    rw [System.price, max_lt_iff] at hw
    apply ih _ _ hw.2
    have hd : ‖S.act i x - i.center‖ < 1 := by
      rw [← hb i, ← hc, S.reverse_cost]
      exact hw.1
    have hi : ‖i.center‖ ≤ 1 := by cases i <;> simp [Step.center]
    linarith [norm_sub_norm_le (S.act i x) i.center]

/-- Near-optimal words can all be taken in a single bounded region. -/
theorem bounded_of_exists (S : System Step ℂ)
    (hc : ∀ i z, S.cost i z = ‖z - i.center‖)
    (hb : ∀ i, (S.back i).center = i.center)
    (he : ∀ {s : ℝ}, 9 / 10 < s → ∃ w, S.run w = shift ∧ S.price w seed < s)
    {s : ℝ} (hs : 9 / 10 < s) :
    ∃ w, S.run w = shift ∧ S.price w seed < s ∧
      ∀ v : List Step, v <+: w → ‖S.run v seed‖ < 2 := by
  obtain ⟨w, he, hw⟩ := he (lt_min hs (by norm_num : (9 : ℝ) / 10 < 1))
  refine ⟨w, he, (lt_min_iff.mp hw).1, ?_⟩
  rintro v ⟨t, rfl⟩
  apply bounded S hc hb _ _ (by rw [norm_seed]; norm_num)
  rw [System.price_append] at hw
  exact (max_lt_iff.mp (lt_min_iff.mp hw).2).1

theorem bounded_witness {s : ℝ} (hs : 9 / 10 < s) :
    ∃ w, disks.run w = shift ∧ disks.price w seed < s ∧
      ∀ v : List Step, v <+: w → ‖disks.run v seed‖ < 2 :=
  bounded_of_exists disks (fun _ _ ↦ rfl) (by intro i; cases i <;> rfl) exists_below hs

/-- The only point of the seed circle inside the closed right disk would require
a left multiplier of minus one. -/
theorem no_switch (k : ℤ) : 9 / 10 < ‖q ^ k * seed - 1‖ := by
  by_contra! h
  apply avoid k
  have hn : ‖q ^ k‖ ^ 2 = 1 := by simp [norm_zpow]
  rw [Complex.sq_norm, Complex.normSq_apply] at hn
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hs
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, seed] at hs
  have he : (q ^ k).re = -1 := by nlinarith [sq_nonneg ((q ^ k).re + 1)]
  rw [he] at hn
  apply Complex.ext
  · simpa using he
  · simp only [Complex.neg_im, Complex.one_im]
    nlinarith

/-- Every closed-threshold path remains on the left seed circle. -/
theorem closed_orbit (w : List Step) (k : ℤ)
    (hw : disks.price w (q ^ k * seed) ≤ 9 / 10) :
    ‖disks.run w (q ^ k * seed)‖ = 1 / 10 := by
  induction w generalizing k with
  | nil => simp [System.run, norm_zpow, norm_seed]
  | cons i w ih =>
    rw [System.price, max_le_iff] at hw
    rw [System.run]
    obtain ⟨hc, ht⟩ := hw
    cases i with
    | a =>
      have he : disks.act .a (q ^ k * seed) = q ^ (1 + k) * seed := by
        simp [disks, turn, Step.center, Step.unit, zpow_add₀ q_ne_zero, mul_assoc]
      rw [he] at ht ⊢
      exact ih _ ht
    | aInv =>
      have he : disks.act .aInv (q ^ k * seed) = q ^ (-1 + k) * seed := by
        simp [disks, turn, Step.center, Step.unit, zpow_add₀ q_ne_zero, inv_q, mul_assoc]
      rw [he] at ht ⊢
      exact ih _ ht
    | c | cInv => exact False.elim ((no_switch k).not_ge hc)

/-- Even prescribing just the endpoint does not yield a minimizer. -/
theorem missed_endpoint (w : List Step) (h : disks.run w seed = shift seed) :
    9 / 10 < disks.price w seed := by
  by_contra! hc
  have he := closed_orbit w 0 (by simpa using hc)
  simp only [zpow_zero, one_mul, h] at he
  exact shift_outside.ne he.symm

theorem missed_motion (w : List Step) (h : disks.run w = shift) :
    9 / 10 < disks.price w seed := missed_endpoint w (congrFun h seed)

/-- The same positive infimum is missed for the translation and its endpoint. -/
theorem infima (S : System Step ℂ)
    (upper : ∀ {s : ℝ}, 9 / 10 < s → ∃ w, S.run w = shift ∧ S.price w seed < s)
    (lower : ∀ w, S.run w seed = shift seed → 9 / 10 < S.price w seed) :
    S.radius shift seed = ENNReal.ofReal (9 / 10) ∧
    S.endpoint seed (shift seed) = ENNReal.ofReal (9 / 10) := by
  have hp : (0 : ℝ) < 9 / 10 := by norm_num
  have hu : S.radius shift seed ≤ ENNReal.ofReal (9 / 10) := by
    apply le_of_forall_gt
    intro c hc
    obtain ⟨r, _, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
    have hr := ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hp).trans h₁)
    rw [ENNReal.ofReal_lt_ofReal_iff hr] at h₁
    exact ((S.radius_lt_ofReal_iff hr).mpr (upper h₁)).trans h₂
  have hl : ENNReal.ofReal (9 / 10) ≤ S.endpoint seed (shift seed) := by
    by_contra! h
    obtain ⟨w, hw, hc⟩ := S.endpoint_lt_iff.mp h
    rw [ENNReal.ofReal_lt_ofReal_iff hp] at hc
    exact hc.not_ge (lower w hw).le
  have hm := S.endpoint_le_radius shift seed
  exact ⟨hu.antisymm (hl.trans hm), (hm.trans hu).antisymm hl⟩

theorem radius_and_endpoint :
    disks.radius shift seed = ENNReal.ofReal (9 / 10) ∧
    disks.endpoint seed (shift seed) = ENNReal.ofReal (9 / 10) :=
  infima disks exists_below missed_endpoint

end TDCSG.Continuation.Tangent

end
