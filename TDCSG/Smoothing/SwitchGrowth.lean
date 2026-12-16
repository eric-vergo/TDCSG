/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.SwitchGrowthBasic

/-!
# Exponential separation by switching centers

The return map expands nearby displacements in the cone of nonnegative radial
coordinates. The fixed point and nearby seeds give finite pairs with
exponential distance growth, up to exit from a fixed neighborhood.
-/

@[expose] public section

namespace TDCSG.Smoothing.SwitchGrowth

open SharedCost (gain one_lt_gain word_distortion)
open scoped Real

noncomputable section

/-- A seed displaced from the fixed point along the left radial vector. -/
def seed (ε : ℝ) : ℂ := p + ε • p

private def InCone (z : ℂ) : Prop := 0 ≤ xCoord z ∧ 0 ≤ yCoord z

private theorem xCoord_apply (z : ℂ) : xCoord z = z.re + z.im := rfl

private theorem yCoord_apply (z : ℂ) : yCoord z = z.im - z.re := rfl

private theorem norm_le_coord_sum {z : ℂ} (hz : InCone z) :
    ‖z‖ ≤ xCoord z + yCoord z := by
  rcases hz with ⟨hx, hy⟩
  rw [xCoord_apply] at hx ⊢
  rw [yCoord_apply] at hy ⊢
  have hr : |z.re| ≤ z.im := abs_le.mpr ⟨by linarith, by linarith⟩
  have hi : 0 ≤ z.im := le_trans (abs_nonneg _) hr
  calc
    ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := by rw [abs_of_nonneg hi]; linarith

private theorem coord_sum_le_norm (z : ℂ) : xCoord z + yCoord z ≤ 2 * ‖z‖ := by
  rw [xCoord_apply, yCoord_apply]
  linarith [le_abs_self z.im, Complex.abs_im_le_norm z]

private theorem abs_coords_le_norm (z : ℂ) :
    |xCoord z| ≤ 2 * ‖z‖ ∧ |yCoord z| ≤ 2 * ‖z‖ := by
  rw [xCoord_apply, yCoord_apply]
  constructor
  · exact (abs_add_le _ _).trans (by linarith [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z])
  · have h : |z.im - z.re| ≤ |z.im| + |z.re| := by
      simpa only [abs_neg, ← sub_eq_add_neg] using abs_add_le z.im (-z.re)
    exact h.trans ((add_le_add (Complex.abs_im_le_norm z) (Complex.abs_re_le_norm z)).trans_eq
      (two_mul ‖z‖).symm)

private theorem seed_coords (ε : ℝ) :
    xCoord (seed ε - p) = ε ∧ yCoord (seed ε - p) = 0 := by
  rw [seed, add_sub_cancel_left, map_smul, map_smul]
  norm_num [xCoord_apply, yCoord_apply, p]

private theorem seed_dist_pos {ε : ℝ} (hε : 0 < ε) : 0 < dist (seed ε) p := by
  apply dist_pos.mpr
  intro h
  have hzero := (seed_coords ε).1
  rw [h, sub_self, map_zero] at hzero
  exact hε.ne' hzero.symm

private theorem seed_dist_le (ε : ℝ) (hε : 0 ≤ ε) : dist (seed ε) p ≤ ε := by
  have h := seed_coords ε
  rw [dist_eq_norm]
  refine (norm_le_coord_sum ⟨h.1.symm ▸ hε, h.2.symm ▸ le_rfl⟩).trans ?_
  rw [h.1, h.2, add_zero]

private theorem exists_cone_step :
    ∃ ρ > (0 : ℝ), ∀ {z : ℂ}, dist z p < ρ → InCone (z - p) →
      InCone (step z - p) ∧
        (3 / 2) * (xCoord (z - p) + yCoord (z - p)) ≤
          xCoord (step z - p) + yCoord (step z - p) := by
  have ho := hasFDerivAt_step.isLittleO.bound (show 0 < (1 : ℝ) / 8 by norm_num)
  obtain ⟨ρ, hρ, hrem⟩ := Metric.eventually_nhds_iff.mp ho
  refine ⟨ρ, hρ, fun {z} hz hc ↦ ?_⟩
  let u := z - p
  let v := step z - p
  have he : ‖v - derivative u‖ ≤ (1 / 8) * ‖u‖ := by simpa only [step_fix] using hrem hz
  have hnorm := norm_le_coord_sum hc
  have hcoords := abs_coords_le_norm (v - derivative u)
  have hx := (neg_le_abs (xCoord (v - derivative u))).trans hcoords.1
  have hy := (neg_le_abs (yCoord (v - derivative u))).trans hcoords.2
  rw [map_sub, (derivative_coords u).1] at hx
  rw [map_sub, (derivative_coords u).2] at hy
  rcases hc with ⟨hx₀, hy₀⟩
  change 0 ≤ xCoord u at hx₀
  change 0 ≤ yCoord u at hy₀
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

private theorem cone_iterate {ρ : ℝ}
    (hstep : ∀ {z : ℂ}, dist z p < ρ → InCone (z - p) →
      InCone (step z - p) ∧
        (3 / 2) * (xCoord (z - p) + yCoord (z - p)) ≤
          xCoord (step z - p) + yCoord (step z - p))
    {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ)
    (hsmall : ∀ k < m, dist (step^[k] (seed ε)) p < ρ) :
    InCone (step^[m] (seed ε) - p) ∧
      (3 / 2 : ℝ) ^ m * ε ≤
        xCoord (step^[m] (seed ε) - p) + yCoord (step^[m] (seed ε) - p) := by
  induction m with
  | zero =>
    change InCone (seed ε - p) ∧ _ ≤ xCoord (seed ε - p) + yCoord (seed ε - p)
    have h := seed_coords ε
    simp [InCone, h.1, h.2, hε]
  | succ m ih =>
    obtain ⟨hc, hs⟩ := ih fun k hk ↦ hsmall k (Nat.lt_succ_of_lt hk)
    obtain ⟨hc', hs'⟩ := hstep (hsmall m (Nat.lt_succ_self m)) hc
    rw [Function.iterate_succ_apply']
    refine ⟨hc', ?_⟩
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans hs'

@[simp] theorem forwardWord_word_fix (k : ℕ) :
    forwardWord left.turn right.turn (word k) p = p := by
  rw [forwardWord_word]
  exact Function.IsFixedPt.iterate step_fix k

private theorem iterate_bound (k : ℕ) (z : ℂ) :
    dist (step^[k] z) p ≤ gain left right ^ (8 * k) * dist z p := by
  have h := ((word_distortion left right (word k)).2 z p).1
  rwa [forwardWord_word_fix, forwardWord_word, length_word] at h

/-- For any prescribed number of blocks there are arbitrarily close distinct
seeds whose distance grows by at least half of `(3 / 2) ^ k`. -/
theorem exists_expansion (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), 0 < dist (seed ε) p ∧ dist (seed ε) p < η ∧
      ((3 / 2 : ℝ) ^ k / 2) * dist (seed ε) p ≤
        dist (forwardWord left.turn right.turn (word k) (seed ε)) p := by
  obtain ⟨ρ, hρ, hstep⟩ := exists_cone_step
  let G := gain left right ^ (8 * k)
  have hG : 0 < G := pow_pos ((one_lt_gain left right).trans' zero_lt_one) _
  let ε := min η (ρ / G) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : ε < η := by
    have := min_le_left η (ρ / G)
    dsimp [ε]
    linarith
  have hερ : G * ε < ρ := by
    have h := min_le_right η (ρ / G)
    have hlt : ε < ρ / G := by dsimp [ε]; linarith [div_pos hρ hG]
    exact mul_comm ε G ▸ (lt_div_iff₀ hG).mp hlt
  refine ⟨ε, hε, seed_dist_pos hε, (seed_dist_le ε hε.le).trans_lt hεη, ?_⟩
  obtain ⟨_, h⟩ := cone_iterate hstep hε.le k fun j hj ↦ by
    calc
      _ ≤ gain left right ^ (8 * j) * dist (seed ε) p := iterate_bound j _
      _ ≤ G * ε := by
        have hpow : gain left right ^ (8 * j) ≤ G :=
          pow_le_pow_right₀ (one_lt_gain left right).le (Nat.mul_le_mul_left 8 hj.le)
        exact mul_le_mul hpow (seed_dist_le ε hε.le) dist_nonneg hG.le
      _ < ρ := hερ
  rw [forwardWord_word, dist_eq_norm (step^[k] (seed ε)) p]
  have hs := h.trans (coord_sum_le_norm (step^[k] (seed ε) - p))
  have ht := mul_le_mul_of_nonneg_left (seed_dist_le ε hε.le)
    (show 0 ≤ (3 / 2 : ℝ) ^ k by positivity)
  linarith

/-- The same exit scale works for every positive radial perturbation. If the
geometric growth reaches twice that scale, some block has already separated the pair. -/
theorem exists_escape :
    ∃ ρ > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε →
      ∀ {m : ℕ}, 2 * ρ ≤ (3 / 2 : ℝ) ^ m * ε →
        ∃ k ≤ m, ρ ≤ dist (forwardWord left.turn right.turn (word k) (seed ε)) p := by
  obtain ⟨ρ, hρ, hstep⟩ := exists_cone_step
  refine ⟨ρ, hρ, fun {ε} hε {m} hm ↦ ?_⟩
  simp only [forwardWord_word]
  by_contra! h
  obtain ⟨_, hs⟩ := cone_iterate hstep hε.le m fun k hk ↦ h k hk.le
  have hnorm := coord_sum_le_norm (step^[m] (seed ε) - p)
  have hm' := h m le_rfl
  rw [dist_eq_norm] at hm'
  linarith

/-- A fixed positive separation is reached using a logarithmic number of letters. -/
theorem exists_logarithmic_escape :
    ∃ ρ > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε →
      ∃ l : List Bool,
        l.length ≤ 8 * ⌈Real.log (2 * ρ / dist (seed ε) p) / Real.log (3 / 2)⌉₊ ∧
          ρ ≤ dist (forwardWord left.turn right.turn l (seed ε))
            (forwardWord left.turn right.turn l p) := by
  obtain ⟨ρ, hρ, hescape⟩ := exists_escape
  refine ⟨ρ, hρ, fun {ε} hε ↦ ?_⟩
  let m := ⌈Real.log (2 * ρ / dist (seed ε) p) / Real.log (3 / 2)⌉₊
  have hd := seed_dist_pos hε
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h := (div_le_iff₀ hlog).mp
    (Nat.le_ceil (Real.log (2 * ρ / dist (seed ε) p) / Real.log (3 / 2)))
  change Real.log (2 * ρ / dist (seed ε) p) ≤ (m : ℝ) * Real.log (3 / 2) at h
  rw [← Real.log_pow] at h
  have h' := (Real.log_le_log_iff (by positivity) (by positivity)).mp h
  have hg := (div_le_iff₀ hd).mp h'
  obtain ⟨k, hk, hs⟩ := hescape hε
    (hg.trans (mul_le_mul_of_nonneg_left (seed_dist_le ε hε.le) (by positivity)))
  refine ⟨word k, ?_, ?_⟩
  · rw [length_word]
    exact Nat.mul_le_mul_left _ hk
  · simpa only [forwardWord_word_fix] using hs

/-- Any word reaching a specified separation satisfies the logarithmic lower bound. -/
theorem log_length_le_of_separation {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) {l : List Bool}
    (h : ρ ≤ dist (forwardWord left.turn right.turn l (seed ε))
      (forwardWord left.turn right.turn l p)) :
    Real.log (ρ / dist (seed ε) p) / Real.log (gain left right) ≤ l.length := by
  have hd := seed_dist_pos hε
  rw [div_le_iff₀ (Real.log_pos (one_lt_gain left right)), ← Real.log_pow]
  exact Real.log_le_log (div_pos hρ hd)
    ((div_le_iff₀ hd).mpr (h.trans ((word_distortion left right l).2 _ _).1))

/-- A pure run reaching the same scale has a length lower bound linear in
the reciprocal of the input distance. -/
theorem pure_length_le_of_separation {ε ρ : ℝ} (hε : 0 < ε) {d : Bool} {j : ℕ}
    (h : ρ ≤ dist (forwardWord left.turn right.turn (List.replicate j d) (seed ε))
      (forwardWord left.turn right.turn (List.replicate j d) p)) :
    (ρ / dist (seed ε) p - 1) / (π / 2 + 1 / 4) ≤ j := by
  have h' := (div_le_iff₀ (seed_dist_pos hε)).mpr (h.trans (pure_bound d j (seed ε) p))
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

end

end TDCSG.Smoothing.SwitchGrowth
