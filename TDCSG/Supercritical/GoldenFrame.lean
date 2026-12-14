/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.GoldenOrbit
public import TDCSG.Supercritical.GoldenExact
public import TDCSG.CriticalRadius.FrameThreshold
import TDCSG.CriticalRadius.SmallFrameRank

/-!
# Exact affine frames at order ten

A long edge in scaled coordinates changes the disk centre without changing
the linear coefficient. A pentagon removes the dependence on the final centre.
The exact component theorem then gives all frames with both endpoints in the
active core that satisfy the unrestricted arithmetic conditions.
-/

public section

open Complex Metric TDCSG.CriticalRadius
open scoped Real goldenRatio

namespace TDCSG.Supercritical

open GoldenBridge GoldenOrbit

variable {r s : ℝ} {p q u b : ℂ}

namespace GoldenFrame

variable {c d x y : ℂ}

local notation "G" => AddSubgroup.closure (Set.range fun j : ℕ ↦ 2 * η ^ j)

private theorem rotate_mem (i : ℕ) (hx : x ∈ G) : η ^ i * x ∈ G := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨j, rfl⟩ := h
    exact AddSubgroup.subset_closure ⟨i + j, by dsimp; rw [pow_add]; ring⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | neg _ _ ha => rw [mul_neg]; exact neg_mem ha

private theorem scale_mem (hx : x ∈ G) : (φ : ℂ) * x ∈ G := by
  induction hx using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨j, rfl⟩ := h
    rw [show (φ : ℂ) * (2 * η ^ j) = step j by unfold step; ring]
    exact step_mem j
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | neg _ _ ha => rw [mul_neg]; exact neg_mem ha

private theorem center_mem (hc : c = -1 ∨ c = 1) : c - 1 ∈ G := by
  rcases hc with rfl | rfl
  · exact AddSubgroup.subset_closure ⟨5, by dsimp; rw [η_pow_five]; ring⟩
  · rw [sub_self]; exact zero_mem _

private theorem factor_eq : Letter.factor 10 .a = η ^ 9 := by
  rw [Letter.factor, Nat.cast_ofNat, clockwise]

/-- The two arithmetic invariants of unrestricted words, independent of radius. -/
private theorem arithmetic {f : ℂ × ℂ} (hf : ReachableFrame 10 s p f) :
    (∃ i : ℕ, f.1 = η ^ i) ∧ f.2 + f.1 - 1 ∈ G := by
  induction hf with
  | one => exact ⟨⟨0, (pow_zero _).symm⟩, by simp⟩
  | @step u b c _ hc _ ih =>
    change c = -1 ∨ c = 1 at hc
    obtain ⟨⟨i, hi⟩, hb⟩ := ih
    change u = η ^ i at hi
    change b + u - 1 ∈ G at hb
    simp only [factor_eq]
    refine ⟨⟨9 + i, by rw [pow_add, hi]⟩, ?_⟩
    have h := center_mem hc
    convert add_mem h (rotate_mem 9 (sub_mem hb h)) using 1
    ring

private theorem active_rotate {R : ℝ} (hx : Active 0 R x) (i : ℕ) :
    Active 0 R (η ^ i * x) := by
  have rot (w : ℂ) (hw : w ∈ closedBall 0 R) : η ^ i * w ∈ closedBall 0 R := by
    simpa only [mem_closedBall_zero_iff, norm_mul, norm_pow, norm_η, one_pow, one_mul] using hw
  obtain ⟨hx, j, hj⟩ := hx
  refine ⟨rot _ hx, i + j, ?_⟩
  convert rot _ hj using 1
  rw [pow_add]
  ring

private theorem chart (hp : p ∈ activeCore 10 10 r) :
    ∃ c : ℂ, (c = -1 ∨ c = 1) ∧ Active 0 (φ * r) ((φ : ℂ) * (p - c)) := by
  obtain ⟨z, hz, h⟩ := hp
  have turn (c : ℂ) (hc : c = -1 ∨ c = 1) (ht : p ∈ rotOrbit 10 c z) :
      Active 0 (φ * r) ((φ : ℂ) * (p - c)) := by
    obtain ⟨i, rfl⟩ := ht
    dsimp only
    rw [iterate_rotation, Nat.cast_ofNat, clockwise, ← pow_mul, add_sub_cancel_left,
      mul_left_comm]
    exact active_rotate (active_offset hc hz) _
  rcases h with h | h
  · exact ⟨-1, .inl rfl, turn _ (.inl rfl) h⟩
  · exact ⟨1, .inr rfl, turn _ (.inr rfl) h⟩

private theorem switch (hc : c = -1 ∨ c = 1) (j : ℕ)
    (hx : x ∈ closedBall 0 (φ * r)) (hy : x + step j ∈ closedBall 0 (φ * r))
    (hf : ReachableFrame 10 r p (u, c + x / φ - u * p)) :
    ReachableFrame 10 r p (u, -c + (x + step j) / φ - u * p) := by
  let a := c - 2 * η ^ j
  have he : (x + step j) / (φ : ℂ) = x / φ + 2 * η ^ j := by
    have hφ := ofReal_ne_zero.mpr Real.goldenRatio_pos.ne'
    rw [add_div, step, show 2 * (φ : ℂ) * η ^ j = 2 * η ^ j * φ by ring,
      mul_div_cancel_right₀ _ hφ]
  have h₀ : ReachableFrame 10 r (c + x / φ) (1, c - c) := by
    rw [sub_self]
    exact .one
  have h₁ : ReachableFrame 10 r (c + x / φ) (1, -c - a) := by
    refine h₀.switch (by decide) hc (center_neg hc) ?_ ?_ ?_
    · rw [dist_eq_norm, add_sub_cancel_left]
      exact offset_norm hx
    · rw [dist_eq_norm, show c + x / φ - a = (x + step j) / φ by rw [he]; unfold a; ring]
      exact offset_norm hy
    · obtain ⟨i, hi⟩ := center_power hc j
      refine ⟨i, ?_⟩
      rw [Nat.cast_ofNat, clockwise, ← pow_mul]
      have hi' := inverse_power i
      rw [hi] at hi'
      have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
      unfold a
      linear_combination -2 * c * hi' + 2 * (η ^ (9 * i) * η ^ j) * hcc
  have h := hf.comp (g := (1, -c - a)) (by simpa using h₁)
  rw [he]
  convert h using 1
  apply Prod.ext <;> dsimp [a] <;> ring

/-- The pentagon interchanges the two centres with zero net change of offset and slope. -/
private theorem transport_frame (hR : 2 * √(4 - √5) ≤ φ * r)
    (hc : c = -1 ∨ c = 1) (hd : d = -1 ∨ d = 1)
    (hx : Active 0 (φ * r) x) (hy : Active 0 (φ * r) y) (hxy : y - x ∈ G)
    (hf : ReachableFrame 10 r p (u, c + x / φ - u * p)) :
    ReachableFrame 10 r p (u, d + y / φ - u * p) := by
  let F (v e : ℂ) := ReachableFrame 10 r p (u, e + v / φ - u * p)
  let P (v : ℂ) := v - x ∈ G ∧ ∃ e : ℂ, (e = -1 ∨ e = 1) ∧ F v e
  have hp : P x := ⟨by simp, c, hc, hf⟩
  have advance (v : ℂ) (j : ℕ) (hv : v ∈ closedBall 0 (φ * r))
      (hw : v + step j ∈ closedBall 0 (φ * r)) (h : P v) : P (v + step j) := by
    obtain ⟨hm, e, he, h⟩ := h
    refine ⟨?_, -e, center_neg he, switch he j hv hw h⟩
    rw [add_sub_right_comm]
    exact add_mem hm (step_mem j)
  have ha : Active 0 (φ * r) (-(φ : ℂ)) := by
    have h := pentagon (u := -(φ : ℂ)) hR (mem_ball_self (by norm_num))
    exact ⟨h.1, 0, h.2.1⟩
  have hnear := active_mem_closure transport hR advance hx hp ha
  have hb := isOpen_ball.inter_closure (s := ball (-(φ : ℂ)) (1 / 4))
    ⟨mem_ball_self (by norm_num), hnear⟩
  obtain ⟨v, hv, hav, hm, e, he, hf⟩ := closure_nonempty_iff.mp ⟨_, hb⟩
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := pentagon hR hv
  have h₁' := switch he 0 h₀ h₁ hf
  have h₂' := switch (center_neg he) 4 h₁ h₂ h₁'
  rw [neg_neg] at h₂'
  have h₃' := switch he 8 h₂ h₃ h₂'
  have h₄' := switch (center_neg he) 2 h₃ h₄ h₃'
  rw [neg_neg] at h₄'
  have h₅' := switch he 6 h₄ (h₅.symm ▸ h₀) h₄'
  rw [h₅] at h₅'
  let Q (w : ℂ) := ∀ a : ℂ, (a = -1 ∨ a = 1) → F w a
  have hv' : Q v := by
    intro a ha
    rcases he with rfl | rfl <;> rcases ha with rfl | rfl
    · exact hf
    · simpa [F] using h₅'
    · simpa [F] using h₅'
    · exact hf
  have hy' : y - v ∈ G := by simpa using sub_mem hxy hm
  suffices Q y from this d hd
  refine propagate_of_sub_mem hR hav hy hy' ?_ hv'
  intro w j hw hw' h a ha
  simpa only [neg_neg, F] using switch (center_neg ha) j hw hw' (h (-a) (center_neg ha))

private theorem realize (hR : 2 * √(4 - √5) ≤ φ * r)
    (hp : p ∈ activeCore 10 10 r) (hq : u * p + b ∈ activeCore 10 10 r)
    (hu : ∃ i : ℕ, u = η ^ i) (hb : b + u - 1 ∈ G) : ReachableFrame 10 r p (u, b) := by
  obtain ⟨c, hc, hx⟩ := chart hp
  obtain ⟨d, hd, hy⟩ := chart hq
  obtain ⟨i, rfl⟩ := hu
  have hφ := ofReal_ne_zero.mpr Real.goldenRatio_pos.ne'
  have hp' : p ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]
    simpa only [mul_div_cancel_left₀ _ hφ] using offset_norm hx.1
  have hf := reachableFrame_rotation_pow (n := 10) (c := c) hc hp' (9 * i)
  rw [factor_eq, ← pow_mul, show 9 * (9 * i) = i + 10 * (8 * i) by omega, pow_add, pow_mul,
    η_pow_ten, one_pow, mul_one] at hf
  have hxy : (φ : ℂ) * (η ^ i * p + b - d) - η ^ i * (φ * (p - c)) ∈ G := by
    convert scale_mem (sub_mem (add_mem hb (rotate_mem i (center_mem hc))) (center_mem hd))
      using 1
    ring
  have he : c + η ^ i * (φ * (p - c)) / (φ : ℂ) - η ^ i * p = c - η ^ i * c := by
    rw [mul_left_comm, mul_div_cancel_left₀ _ hφ]
    ring
  have h := transport_frame hR hc hd (active_rotate hx i) hy hxy (p := p) (u := η ^ i)
    (by rw [he]; exact hf)
  rwa [mul_div_cancel_left₀ _ hφ, add_sub_cancel, add_sub_cancel_left] at h

end GoldenFrame

/-- Exact arithmetic test for a prescribed affine frame at a seed in the active core. -/
theorem reachableFrame_ten_iff (hr : overlapSuperRadius 10 10 ≤ r)
    (hp : p ∈ activeCore 10 10 r) :
    ReachableFrame 10 r p (u, b) ↔
      u * p + b ∈ activeCore 10 10 r ∧ (∃ i : ℕ, u = η ^ i) ∧
        b + u - 1 ∈ AddSubgroup.closure (Set.range fun j : ℕ ↦ 2 * η ^ j) := by
  constructor
  · intro hf
    exact ⟨orbit_subset_activeCore hp hf.eval_mem_orbit, GoldenFrame.arithmetic hf⟩
  · rintro ⟨hq, hu, hb⟩
    refine GoldenFrame.realize ?_ hp hq hu hb
    rw [← superRadius_five, ← goldenRatio_mul_overlapSuperRadius_ten]
    exact mul_le_mul_of_nonneg_left hr Real.goldenRatio_pos.le

/-- Every frame reachable at any radius transfers to the given radius if both endpoints
belong to its active core. The new path may use a different word. -/
theorem reachableFrame_ten_of_activeCore (hr : overlapSuperRadius 10 10 ≤ r)
    (hp : p ∈ activeCore 10 10 r) (hq : u * p + b ∈ activeCore 10 10 r)
    (hf : ReachableFrame 10 s p (u, b)) : ReachableFrame 10 r p (u, b) :=
  (reachableFrame_ten_iff hr hp).mpr ⟨hq, GoldenFrame.arithmetic hf⟩

/-- The orbit of an active seed is the active part of a union of ten cyclotomic cosets. -/
theorem mem_orbit_ten_iff (hr : overlapSuperRadius 10 10 ≤ r)
    (hp : p ∈ activeCore 10 10 r) :
    q ∈ orbit 10 10 r r p ↔ q ∈ activeCore 10 10 r ∧
      ∃ i : ℕ, q - 1 - η ^ i * (p - 1) ∈ AddSubgroup.closure (Set.range fun j : ℕ ↦ 2 * η ^ j) := by
  rw [← image_reachableFrames_eq_orbit (by decide : 10 ≠ 0)]
  constructor
  · rintro ⟨⟨u, b⟩, hf, rfl⟩
    obtain ⟨hq, ⟨i, rfl⟩, hb⟩ := (reachableFrame_ten_iff hr hp).mp hf
    refine ⟨hq, i, ?_⟩
    convert hb using 1
    dsimp
    ring
  · rintro ⟨hq, i, hi⟩
    refine ⟨(η ^ i, q - η ^ i * p), (reachableFrame_ten_iff hr hp).mpr
      ⟨by simpa using hq, ⟨i, rfl⟩, ?_⟩, by simp⟩
    convert hi using 1
    ring

end TDCSG.Supercritical
