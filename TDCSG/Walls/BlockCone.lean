/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.Basic
import TDCSG.Physics.ExteriorCuts
import TDCSG.Walls.FiniteErrors

/-!
# A forbidden cone for pairs with equal stabilizers

The test concerns two translates of a single oriented segment. Suppose
both pairs always move together internally. A sufficiently short translation
inside a narrow cone along the segment forces the two pairs to follow
exactly the same rotations, for every word.
-/

@[expose] public section

open Metric TDCSG.CriticalRadius

namespace TDCSG.Five.Label

/-- Exactly the same disk permutations fix the two points. -/
def SameStabilizer (r : ℝ) (p q : ℂ) : Prop :=
  ∀ g : GG 5 5 r r, g.val p = p ↔ g.val q = q

/-- A small forward displacement with transverse error below the
strict convexity margin of a radius-`r` disk. -/
def ChordCone (r : ℝ) (v δ : ℂ) : Prop :=
  (r < ‖v‖ → ‖δ‖ < ‖v‖ - r) ∧ ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧
    4 * (|r| + 1) * ‖δ - t * v‖ < t * ‖v‖ ^ 2

variable {r : ℝ} {p q v δ : ℂ}

theorem SameStabilizer.symm (h : SameStabilizer r p q) : SameStabilizer r q p :=
  fun g ↦ (h g).symm

/-- Equality of stabilizers persists throughout the ordered pair orbit. -/
theorem SameStabilizer.map (h : SameStabilizer r p q) (g : GG 5 5 r r) :
    SameStabilizer r (g.val p) (g.val q) := by
  intro f
  have hh := h (g⁻¹ * f * g)
  change (g.val⁻¹ (f.val (g.val p)) = p ↔ g.val⁻¹ (f.val (g.val q)) = q) at hh
  rw [Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.inv_eq_iff_eq] at hh
  exact hh

theorem ChordCone.rotate (hc : ChordCone r v δ) {u : ℂ} (hu : ‖u‖ = 1) :
    ChordCone r (u * v) (u * δ) := by
  obtain ⟨hs, t, ht, ht', he⟩ := hc
  refine ⟨by simpa only [norm_mul, hu, one_mul], t, ht, ht', ?_⟩
  rwa [mul_left_comm (t : ℂ), ← mul_sub, norm_mul, norm_mul, hu, one_mul, one_mul]

private theorem chord_square {x v : ℂ} {t : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖x + v‖ ≤ r)
    (ht : 0 < t) (ht' : t < 1 / 2) :
    ‖x + t * v‖ ^ 2 + t * (1 - t) * ‖v‖ ^ 2 ≤ r ^ 2 := by
  have he : ‖x + t * v‖ ^ 2 + t * (1 - t) * ‖v‖ ^ 2 =
      (1 - t) * ‖x‖ ^ 2 + t * ‖x + v‖ ^ 2 := by
    have hn (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      linarith [Complex.sq_norm_sub_sq_re z]
    simp only [hn, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [he]
  have h := add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (by linarith : 0 ≤ 1 - t))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) ht.le)
  linarith

/-- Moving both endpoints places the near end of a nearby segment
strictly inside the active disk. -/
private theorem ChordCone.interior (hc : ChordCone r v δ) {x : ℂ}
    (hx : ‖x‖ ≤ r) (hy : ‖x + v‖ ≤ r) : ‖x + δ‖ < r := by
  obtain ⟨-, t, ht, ht', he⟩ := hc
  have hh := chord_square hx hy ht ht'
  have hm : t / 2 * ‖v‖ ^ 2 ≤ t * (1 - t) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  have hmid : ‖x + t * v‖ ≤ r := by
    nlinarith [mul_nonneg (half_pos ht).le (sq_nonneg ‖v‖)]
  have hdist := norm_add_le (x + t * v) (δ - t * v)
  rw [show x + t * v + (δ - t * v) = x + δ by abel] at hdist
  by_contra! hfar
  have h₁ : r - ‖x + t * v‖ ≤ ‖δ - t * v‖ := by linarith
  have h₂ := mul_le_mul h₁ (show r + ‖x + t * v‖ ≤ 2 * (|r| + 1) by
    linarith [le_abs_self r]) (by positivity) (norm_nonneg _)
  linarith

theorem mem_closedBall_of_moved {l : Letter} (h : l.perm 5 r p ≠ p) :
    p ∈ closedBall l.center r := by
  by_contra hn
  have he : diskPerm 5 l.center r p = p := diskRotation_of_notMem hn
  apply h
  cases l
  · exact he
  · exact Equiv.Perm.inv_eq_iff_eq.mpr he.symm
  · exact he
  · exact Equiv.Perm.inv_eq_iff_eq.mpr he.symm

private theorem idle_center {l : Letter} (h : l.perm 5 r p = p)
    (hp : p ∈ closedBall l.center r) : p = l.center := by
  rw [Letter.perm_apply_of_mem hp, Letter.glob] at h
  by_contra hn
  apply mul_ne_zero (sub_ne_zero.mpr (Exterior.factor_ne_one (by decide : 1 < 5) l))
    (sub_ne_zero.mpr hn)
  linear_combination h

/-- The only way the near endpoint could stay fixed is to coincide
with the centre. Its stationary partner then lies outside, contradicting
the shortness of the displacement from a moving endpoint. -/
private theorem ChordCone.moves (hc : ChordCone r v δ) (hv : v ≠ 0)
    (hp : SameStabilizer r p (p + v)) (hq : SameStabilizer r (p + δ) (p + δ + v))
    {l : Letter} (hm : l.perm 5 r p ≠ p) : l.perm 5 r (p + δ) ≠ p + δ := by
  intro hf
  let g : GG 5 5 r r := ⟨_, l.perm_mem_GG 5 r⟩
  have hm' : l.perm 5 r (p + v) ≠ p + v := mt (hp g).mpr hm
  have hf' : l.perm 5 r (p + δ + v) = p + δ + v := (hq g).mp hf
  have hx := mem_closedBall.mp (mem_closedBall_of_moved hm)
  have hy := mem_closedBall.mp (mem_closedBall_of_moved hm')
  rw [dist_eq_norm] at hx hy
  rw [add_sub_right_comm] at hy
  have he : p + δ = l.center := by
    apply idle_center hf
    rw [mem_closedBall, dist_eq_norm, add_sub_right_comm]
    exact (hc.interior hx hy).le
  have ht : r < ‖v‖ := by
    by_contra! hle
    apply hv
    have hcenter := idle_center hf' (by
      rw [mem_closedBall, dist_eq_norm, he, add_sub_cancel_left]; exact hle)
    exact add_left_cancel (hcenter.trans (he.symm.trans (add_zero _).symm))
  have ht' := norm_add_le (p - l.center + v) δ
  rw [show p - l.center + v + δ = v by rw [← he]; abel] at ht'
  linarith [hc.1 ht]

private theorem ChordCone.same_action (hc : ChordCone r v δ) (hv : v ≠ 0)
    (hp : SameStabilizer r p (p + v)) (hq : SameStabilizer r (p + δ) (p + δ + v))
    (l : Letter) : l.perm 5 r p ≠ p ↔ l.perm 5 r (p + δ) ≠ p + δ := by
  refine ⟨hc.moves hv hp hq, fun h ↦ ?_⟩
  let g : GG 5 5 r r := ⟨_, l.perm_mem_GG 5 r⟩
  have hc' : ChordCone r (-v) (-δ) := by simpa using hc.rotate (u := -1) (by simp)
  have hne : l.perm 5 r (p + δ + v) ≠ p + δ + v := mt (hq g).mpr h
  have he : p + δ + v + -δ = p + v := by abel
  have hstep := hc'.moves (neg_ne_zero.mpr hv) (p := p + δ + v)
    (by simpa using hq.symm) (by rw [he]; simpa using hp.symm) hne
  rw [he] at hstep
  exact mt (hp g).mp hstep

private theorem ChordCone.step (hc : ChordCone r v δ) (hv : v ≠ 0)
    (hp : SameStabilizer r p (p + v)) (hq : SameStabilizer r (p + δ) (p + δ + v))
    (l : Letter) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ l.perm 5 r (p + v) = l.perm 5 r p + a * v ∧
      l.perm 5 r (p + δ) = l.perm 5 r p + a * δ ∧
      l.perm 5 r (p + δ + v) = l.perm 5 r (p + δ) + a * v := by
  let g : GG 5 5 r r := ⟨_, l.perm_mem_GG 5 r⟩
  by_cases hm : l.perm 5 r p = p
  · have hf : l.perm 5 r (p + δ) = p + δ := by
      by_contra hf
      exact (hc.same_action hv hp hq l).mpr hf hm
    have hm' : l.perm 5 r (p + v) = p + v := (hp g).mp hm
    have hf' : l.perm 5 r (p + δ + v) = p + δ + v := (hq g).mp hf
    exact ⟨1, by simp [hm, hm', hf, hf']⟩
  have hf := (hc.same_action hv hp hq l).mp hm
  have hm' : l.perm 5 r (p + v) ≠ p + v := mt (hp g).mpr hm
  have hf' : l.perm 5 r (p + δ + v) ≠ p + δ + v := mt (hq g).mpr hf
  refine ⟨l.factor 5, Letter.norm_factor _ _, ?_⟩
  rw [Letter.perm_apply_of_mem (mem_closedBall_of_moved hm),
    Letter.perm_apply_of_mem (mem_closedBall_of_moved hm'),
    Letter.perm_apply_of_mem (mem_closedBall_of_moved hf),
    Letter.perm_apply_of_mem (mem_closedBall_of_moved hf')]
  unfold Letter.glob
  exact ⟨by ring, by ring, by ring⟩

private theorem ChordCone.track_word (hc : ChordCone r v δ) (hv : v ≠ 0)
    (hp : SameStabilizer r p (p + v)) (hq : SameStabilizer r (p + δ) (p + δ + v))
    (w : List Letter) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ applyWord 5 r w (p + v) = applyWord 5 r w p + a * v ∧
      applyWord 5 r w (p + δ) = applyWord 5 r w p + a * δ ∧
      applyWord 5 r w (p + δ + v) = applyWord 5 r w (p + δ) + a * v := by
  induction w generalizing p v δ with
  | nil => exact ⟨1, by simp [applyWord]⟩
  | cons l w ih =>
    obtain ⟨u, hu, hu₁, hu₂, hu₃⟩ := hc.step hv hp hq l
    have hp' : SameStabilizer r (l.perm 5 r p) (l.perm 5 r (p + v)) :=
      hp.map ⟨_, l.perm_mem_GG 5 r⟩
    have hq' : SameStabilizer r (l.perm 5 r (p + δ)) (l.perm 5 r (p + δ + v)) :=
      hq.map ⟨_, l.perm_mem_GG 5 r⟩
    rw [hu₁] at hp'
    rw [hu₃, hu₂] at hq'
    have hu' := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero : ‖u‖ ≠ 0)
    obtain ⟨a, ha, he⟩ := ih (hc.rotate hu) (mul_ne_zero hu' hv) hp' hq'
    exact ⟨a * u, by rw [norm_mul, hu, ha, one_mul], by
      simpa only [applyWord, hu₁, hu₃, hu₂, mul_assoc] using he⟩

/-- Every group element rotates all three differences by the same multiplier. -/
theorem ChordCone.track (hc : ChordCone r v δ) (hv : v ≠ 0)
    (hp : SameStabilizer r p (p + v)) (hq : SameStabilizer r (p + δ) (p + δ + v))
    (g : GG 5 5 r r) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ g.val (p + v) = g.val p + a * v ∧
      g.val (p + δ) = g.val p + a * δ ∧
      g.val (p + δ + v) = g.val (p + δ) + a * v := by
  obtain ⟨w, rfl⟩ := FiniteErrors.exists_wordPerm_eq g
  simpa only [FiniteErrors.wordPerm_apply] using hc.track_word hv hp hq w

/-- Deleting the letters that fix the pair leaves a single unrestricted
word realizing both trajectories. -/
theorem SameStabilizer.exists_common_globalWord (h : SameStabilizer r p q) (w : List Letter) :
    ∃ t : List Letter, t.length ≤ w.length ∧ globalWord 5 t p = applyWord 5 r w p ∧
      globalWord 5 t q = applyWord 5 r w q := by
  induction w generalizing p q with
  | nil => exact ⟨[], le_rfl, rfl, rfl⟩
  | cons l w ih =>
    let g : GG 5 5 r r := ⟨_, l.perm_mem_GG 5 r⟩
    obtain ⟨t, ht, hp, hq⟩ := ih (p := l.perm 5 r p) (q := l.perm 5 r q) (h.map g)
    rw [applyWord, applyWord, ← hp, ← hq]
    by_cases hf : l.perm 5 r p = p
    · have hf' : l.perm 5 r q = q := (h g).mp hf
      rw [hf, hf']
      exact ⟨t, ht.trans (Nat.le_succ _), rfl, rfl⟩
    · have hf' : l.perm 5 r q ≠ q := mt (h g).mpr hf
      rw [Letter.perm_apply_of_mem (mem_closedBall_of_moved hf),
        Letter.perm_apply_of_mem (mem_closedBall_of_moved hf')]
      exact ⟨l :: t, Nat.succ_le_succ ht, rfl, rfl⟩

end TDCSG.Five.Label
