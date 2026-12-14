/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairFrame
import TDCSG.CriticalRadius.StrictOrbit

/-!
# A split pair of sites followed by a common translation

At order ten a left turn separates the two branches of a pair straddling
the left rim. Repeated pairs of half turns then translate both sites
by the same multiple of four. End tests suffice for the whole translation.
-/

public section

open Set Metric Equiv TDCSG.CriticalRadius

namespace TDCSG.Supercritical.PairFrame

open GoldenBridge GoldenOrbit

variable {r : ℝ} {x y z : ℂ} {k : ℕ}

private theorem segment {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : ‖x - 1‖ ≤ r) (ht : ‖x - (t : ℂ) - 1‖ ≤ r) : ‖x - (s : ℂ) - 1‖ ≤ r := by
  have hr := (norm_nonneg _).trans h
  rw [← sq_le_sq₀ (norm_nonneg _) hr] at h ht ⊢
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im] at h ht ⊢
  rcases le_total s (x.re - 1) with hle | hle
  · nlinarith only [h, mul_nonneg hs (sub_nonneg.mpr hle), sq_nonneg s]
  · nlinarith only [ht, mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hle), sq_nonneg (t - s)]

private theorem half_turn {c : ℂ} (hx : x ∈ closedBall c r) :
    (diskPerm 10 c r ^ 5) x = 2 * c - x := by
  have he : (η ^ 9) ^ 5 = -1 := by
    rw [← pow_mul, ← η_pow_mod]
    exact η_pow_five
  rw [Perm.coe_pow, show ⇑(diskPerm 10 c r) = diskRotation 10 c r from rfl,
    iterate_diskRotation_of_mem hx, iterate_rotation, Nat.cast_ofNat, clockwise, he]
  ring

private theorem shift_four (hx : ‖x - 1‖ ≤ r) (hx' : ‖x - 2 - 1‖ ≤ r) :
    (diskPerm 10 leftCenter r ^ 5) ((diskPerm 10 rightCenter r ^ 5) x) = x - 4 := by
  have hr : x ∈ closedBall rightCenter r := mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx)
  have hl : 2 * rightCenter - x ∈ closedBall leftCenter r := by
    rw [mem_closedBall, dist_eq_norm, rightCenter, leftCenter,
      show 2 * (1 : ℂ) - x - -1 = -(x - 2 - 1) by ring, norm_neg]
    exact hx'
  rw [half_turn hr, half_turn hl, leftCenter, rightCenter]
  ring

/-- One word implements the horizontal translation everywhere that both
endpoints are in the right disk. -/
theorem shift_ten (r : ℝ) (k : ℕ) :
    ∃ g : GG 10 10 r r, ∀ x : ℂ, ‖x - 1‖ ≤ r → ‖x - 4 * k - 1‖ ≤ r →
      g.val x = x - 4 * k := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    let l : GG 10 10 r r := ⟨diskPerm 10 leftCenter r, diskPerm_mem_GG_of_mem_centers (by simp)⟩
    let a : GG 10 10 r r := ⟨diskPerm 10 rightCenter r, diskPerm_mem_GG_of_mem_centers (by simp)⟩
    refine ⟨g * (l ^ 5 * a ^ 5), fun x hx hy ↦ ?_⟩
    have hseg (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 4 * (k + 1 : ℕ)) : ‖x - (s : ℂ) - 1‖ ≤ r := by
      apply segment hs hs' hx
      push_cast
      push_cast at hy
      exact hy
    have h2 : ‖x - 2 - 1‖ ≤ r := by
      simpa using hseg 2 (by norm_num) (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) k)])
    have h4 : ‖x - 4 - 1‖ ≤ r := by
      simpa using hseg 4 (by norm_num) (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) k)])
    change g.val ((diskPerm 10 leftCenter r ^ 5) ((diskPerm 10 rightCenter r ^ 5) x)) = _
    rw [shift_four hx h2, hg _ h4, Nat.cast_succ]
    · ring
    · rwa [show x - 4 - 4 * (k : ℂ) = x - 4 * (↑(k + 1 : ℕ) : ℂ) by push_cast; ring]

/-- Turn the second site alone, then translate the resulting pair together. -/
theorem split_shift_ten (hx : r < ‖x + 1‖) (hy : ‖y + 1‖ ≤ r)
    (hz : z = -1 + η ^ 9 * (y + 1))
    (hx₀ : ‖x - 1‖ ≤ r) (hz₀ : ‖z - 1‖ ≤ r)
    (hxk : ‖x - 4 * k - 1‖ ≤ r) (hzk : ‖z - 4 * k - 1‖ ≤ r) :
    ∃ g : GG 10 10 r r, g.val x = x - 4 * k ∧ g.val y = z - 4 * k := by
  obtain ⟨g, hg⟩ := shift_ten r k
  let l : GG 10 10 r r := ⟨diskPerm 10 leftCenter r, diskPerm_mem_GG_of_mem_centers (by simp)⟩
  have hex : l.val x = x := diskRotation_of_notMem (by
    simpa [mem_closedBall, dist_eq_norm, leftCenter] using hx)
  have hey : l.val y = z := by
    have hm : y ∈ closedBall leftCenter r := by
      simpa [mem_closedBall, dist_eq_norm, leftCenter] using hy
    change diskPerm 10 leftCenter r y = z
    rw [diskPerm_apply, diskRotation_of_mem hm, rotation, Nat.cast_ofNat, clockwise, leftCenter,
      sub_neg_eq_add, hz]
  exact ⟨g * l, (congrArg g.val hex).trans (hg x hx₀ hxk),
    (congrArg g.val hey).trans (hg z hz₀ hzk)⟩

end TDCSG.Supercritical.PairFrame
