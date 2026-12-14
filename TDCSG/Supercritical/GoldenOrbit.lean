/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.ActiveCore
public import TDCSG.Supercritical.TenCoverExact
import TDCSG.Supercritical.GoldenBridge
public import TDCSG.Supercritical.GoldenDeflation

/-!
# The order-ten active core

In scaled coordinates about either disk center, a long edge gives a legal switch
to the other center. An odd pentagon allows both centers to represent the same
scaled offset. Golden deflation then approximates the whole active core.
-/

public section

open Complex Metric Set
open scoped Real goldenRatio

namespace TDCSG.Supercritical

open GoldenBridge

namespace GoldenOrbit

variable {r : ℝ} {p u c : ℂ}

private theorem phi_ne_zero : (φ : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr Real.goldenRatio_pos.ne'

/-- The clockwise order-ten rotation factor is the inverse of `η`. -/
theorem clockwise : exp (-(2 * π * I / 10)) = η ^ 9 := by
  rw [← conj_η, η, ← exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, conj_ofReal, conj_I]
  ring

/-- A clockwise power cancels the corresponding counterclockwise power. -/
theorem inverse_power (i : ℕ) : η ^ (9 * i) * η ^ i = 1 := by
  rw [← pow_add, show 9 * i + i = 10 * i by omega, pow_mul, η_pow_ten, one_pow]

/-- Negation exchanges the two disk centers. -/
theorem center_neg (hc : c = -1 ∨ c = 1) : -c = -1 ∨ -c = 1 := by
  rcases hc with rfl | rfl <;> simp

/-- A decagonal direction multiplied by either center is again a decagonal direction. -/
theorem center_power (hc : c = -1 ∨ c = 1) (j : ℕ) :
    ∃ i : ℕ, η ^ i = c * η ^ j := by
  rcases hc with rfl | rfl
  · refine ⟨j + 5, ?_⟩
    simp [pow_add, η_pow_five]
  · exact ⟨j, (one_mul _).symm⟩

/-- A scaled offset in the closed ball gives an unscaled offset of norm at most `r`. -/
theorem offset_norm (hu : u ∈ closedBall 0 (φ * r)) : ‖u / (φ : ℂ)‖ ≤ r := by
  rw [norm_div, Complex.norm_of_nonneg Real.goldenRatio_pos.le,
    div_le_iff₀ Real.goldenRatio_pos, mul_comm]
  exact mem_closedBall_zero_iff.mp hu

private theorem scale_mem (hu : ‖u‖ ≤ r) : (φ : ℂ) * u ∈ closedBall 0 (φ * r) := by
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg Real.goldenRatio_pos.le]
  exact mul_le_mul_of_nonneg_left hu Real.goldenRatio_pos.le

/-- A counterclockwise power is a legal iterate of the clockwise disk turn
when the offset is inside the disk. -/
theorem turn_offset (hc : c = -1 ∨ c = 1) (hu : ‖u‖ ≤ r)
    (hp : c + u ∈ orbit 10 10 r r p) (i : ℕ) :
    c + η ^ i * u ∈ orbit 10 10 r r p := by
  have hd : c + u ∈ closedBall c r := by
    simpa [mem_closedBall, dist_eq_norm] using hu
  have hg : diskPerm 10 c r ∈ GG 10 10 r r := by
    rcases hc with rfl | rfl
    · exact permA_mem_GG 10 10 r r
    · exact permB_mem_GG 10 10 r r
  have hm : MapsTo (diskRotation 10 c r) (orbit 10 10 r r p) (orbit 10 10 r r p) :=
    fun _ hz ↦ apply_mem_orbit hg hz
  have ht := hm.iterate (9 * i) hp
  rw [iterate_diskRotation_of_mem hd, iterate_rotation, Nat.cast_ofNat, clockwise, ← pow_mul,
    show 9 * (9 * i) = i + 10 * (8 * i) by omega, pow_add, pow_mul, η_pow_ten, one_pow,
    mul_one, add_sub_cancel_left] at ht
  exact ht

/-- Rotate into the overlap, change centers, and undo the rotation about the
other center. The two normalized endpoint tests make every turn legal. -/
theorem long_step (hc : c = -1 ∨ c = 1) (j : ℕ)
    (hu : u ∈ closedBall 0 (φ * r)) (hv : u + step j ∈ closedBall 0 (φ * r))
    (hp : c + u / (φ : ℂ) ∈ orbit 10 10 r r p) :
    -c + (u + step j) / (φ : ℂ) ∈ orbit 10 10 r r p := by
  obtain ⟨i, hi⟩ := center_power hc j
  have hci : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have he : η ^ (9 * i) * η ^ j = c := by
    calc
      η ^ (9 * i) * η ^ j = c * (η ^ (9 * i) * (c * η ^ j)) := by
        linear_combination -(η ^ (9 * i) * η ^ j) * hci
      _ = c := by rw [← hi, inverse_power, mul_one]
  have h := turn_offset hc (offset_norm hu) hp (9 * i)
  have hs : η ^ (9 * i) * ((u + step j) / (φ : ℂ)) =
      η ^ (9 * i) * (u / (φ : ℂ)) + 2 * c := by
    rw [add_div, mul_add, step,
      show 2 * (φ : ℂ) * η ^ j = (2 * η ^ j) * φ by ring,
      mul_div_cancel_right₀ _ phi_ne_zero]
    calc
      _ = η ^ (9 * i) * (u / (φ : ℂ)) + 2 * (η ^ (9 * i) * η ^ j) := by ring
      _ = _ := by rw [he]
  have h' : -c + η ^ (9 * i) * ((u + step j) / (φ : ℂ)) ∈ orbit 10 10 r r p := by
    convert h using 1
    rw [hs]
    ring
  have hn : ‖η ^ (9 * i) * ((u + step j) / (φ : ℂ))‖ ≤ r := by
    simpa [norm_mul, norm_pow, norm_η] using offset_norm hv
  have ht := turn_offset (center_neg hc) hn h' i
  rwa [← mul_assoc, mul_comm (η ^ i), inverse_power, one_mul] at ht

/-- An overlap point gives a scaled offset incident to a long edge about either center. -/
theorem active_offset {z : ℂ} (hc : c = -1 ∨ c = 1) (hz : z ∈ overlap r) :
    Active 0 (φ * r) ((φ : ℂ) * (z - c)) := by
  have h₁ : ‖z - (-1 : ℂ)‖ ≤ r := by
    simpa only [dist_eq_norm, leftCenter] using mem_closedBall.mp hz.1
  have h₂ : ‖z - 1‖ ≤ r := by
    simpa only [dist_eq_norm, rightCenter] using mem_closedBall.mp hz.2
  rcases hc with rfl | rfl
  · refine ⟨scale_mem h₁, 5, ?_⟩
    change (φ : ℂ) * (z - -1) + step 5 ∈ _
    rw [step, η_pow_five, show (φ : ℂ) * (z - -1) + 2 * (φ : ℂ) * -1 = φ * (z - 1)
      by ring]
    exact scale_mem h₂
  · refine ⟨scale_mem h₂, 0, ?_⟩
    change (φ : ℂ) * (z - 1) + step 0 ∈ _
    rw [step, pow_zero, show (φ : ℂ) * (z - 1) + 2 * (φ : ℂ) * 1 = φ * (z - -1)
      by ring]
    exact scale_mem h₁

/-- The pentagon through `-φ` remains inside the ball after any translation
of norm less than `1/4`. -/
theorem pentagon (hR : 2 * √(4 - √5) ≤ φ * r)
    (hu : u ∈ ball (-(φ : ℂ)) (1 / 4)) :
    let a := u + step 0
    let b := a + step 4
    let d := b + step 8
    let e := d + step 2
    u ∈ closedBall 0 (φ * r) ∧ a ∈ closedBall 0 (φ * r) ∧ b ∈ closedBall 0 (φ * r) ∧
      d ∈ closedBall 0 (φ * r) ∧ e ∈ closedBall 0 (φ * r) ∧ e + step 6 = u := by
  have h8 : step 8 = -step 3 := step_add_five 3
  have h6 : step 6 = -step 1 := step_add_five 1
  have hnorm (x y : ℝ) : ‖point x y‖ ^ 2 = x ^ 2 + height ^ 2 * y ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [point]
    ring
  have hφ : φ < 2 := Real.goldenRatio_lt_two
  have hp : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hd : height ^ 2 * (1 - φ) ^ 2 = 3 - φ := by
    rw [height_sq]
    linear_combination (φ + 1) * hp
  have hbound {x y : ℝ} (h : x ^ 2 + height ^ 2 * y ^ 2 ≤ 5) :
      u + (φ : ℂ) + point x y ∈ closedBall 0 (φ * r) := by
    rw [mem_closedBall_zero_iff]
    apply (norm_add_le _ _).trans
    have hshift : ‖u + (φ : ℂ)‖ < 1 / 4 := by
      simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add] using hu
    have hpoint : ‖point x y‖ ≤ 2.3 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2.3)).mp
      rw [hnorm]
      linarith
    linarith [radius_lower hR]
  have h₀ : u = u + (φ : ℂ) + point (-φ) 0 := by
    apply Complex.ext <;> simp [point]
  have h₁ : u + step 0 = u + (φ : ℂ) + point φ 0 := by
    rw [step_zero]
    apply Complex.ext <;> simp [point]
    ring
  have h₂ : u + step 0 + step 4 = u + (φ : ℂ) + point (-1) 1 := by
    rw [h₁, step_four]
    apply Complex.ext <;> simp [point]
    ring
  have h₃ : u + step 0 + step 4 + step 8 = u + (φ : ℂ) + point 0 (1 - φ) := by
    rw [h₂, h8, step_three]
    apply Complex.ext <;> simp [point]
    ring
  have h₄ : u + step 0 + step 4 + step 8 + step 2 = u + (φ : ℂ) + point 1 1 := by
    rw [h₃, step_two]
    apply Complex.ext <;> simp [point]
    ring
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h₀]
    exact hbound (by norm_num; nlinarith)
  · rw [h₁]
    exact hbound (by norm_num; nlinarith)
  · rw [h₂]
    exact hbound (by norm_num [height_sq]; linarith)
  · rw [h₃]
    exact hbound (by norm_num [hd]; linarith [Real.goldenRatio_pos])
  · rw [h₄]
    exact hbound (by norm_num [height_sq]; linarith)
  · rw [h₄, h6, step_one]
    apply Complex.ext <;> simp [point]

/-- An active orbit realizes some scaled offset about both disk centers. -/
theorem exists_paired_offset (hR : 2 * √(4 - √5) ≤ φ * r)
    (hp : p ∈ activeCore 10 10 r) :
    ∃ u, Active 0 (φ * r) u ∧
      ∀ c : ℂ, (c = -1 ∨ c = 1) → c + u / (φ : ℂ) ∈ orbit 10 10 r r p := by
  let P (u : ℂ) := ∃ c : ℂ, (c = -1 ∨ c = 1) ∧ c + u / (φ : ℂ) ∈ orbit 10 10 r r p
  obtain ⟨z, hz, hzo⟩ := mem_activeCore_iff.mp hp
  let w := (φ : ℂ) * (z - 1)
  have hw : Active 0 (φ * r) w := active_offset (Or.inr rfl) hzo
  have hwP : P w := by
    refine ⟨1, Or.inr rfl, ?_⟩
    convert hz using 1
    dsimp [w]
    rw [mul_comm (φ : ℂ), mul_div_cancel_right₀ _ phi_ne_zero]
    ring
  have hstep (u : ℂ) (j : ℕ) (hu : u ∈ closedBall 0 (φ * r))
      (hv : u + step j ∈ closedBall 0 (φ * r)) (hP : P u) : P (u + step j) := by
    obtain ⟨c, hc, hcP⟩ := hP
    exact ⟨-c, center_neg hc, long_step hc j hu hv hcP⟩
  have ha : Active 0 (φ * r) (-(φ : ℂ)) := by
    have he := pentagon (u := -(φ : ℂ)) hR (mem_ball_self (by norm_num))
    exact ⟨he.1, 0, he.2.1⟩
  have hb := active_mem_closure transport hR hstep hw hwP ha
  have hf := isOpen_ball.inter_closure (s := ball (-(φ : ℂ)) (1 / 4))
    ⟨mem_ball_self (by norm_num), hb⟩
  obtain ⟨u, hu, -, c, hc, hcP⟩ := closure_nonempty_iff.mp ⟨_, hf⟩
  obtain ⟨h₀, h₁, h₂, h₃, h₄, he⟩ := pentagon hR hu
  have hP₁ := long_step hc 0 h₀ h₁ hcP
  have hP₂ := long_step (center_neg hc) 4 h₁ h₂ hP₁
  rw [neg_neg] at hP₂
  have hP₃ := long_step hc 8 h₂ h₃ hP₂
  have hP₄ := long_step (center_neg hc) 2 h₃ h₄ hP₃
  rw [neg_neg] at hP₄
  have hP₅ := long_step hc 6 h₄ (he.symm ▸ h₀) hP₄
  rw [he] at hP₅
  have hboth (d : ℂ) (hd : d = -1 ∨ d = 1) :
      d + u / (φ : ℂ) ∈ orbit 10 10 r r p := by
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact hcP
    · simpa using hP₅
    · simpa using hP₅
    · exact hcP
  exact ⟨u, ⟨h₀, 0, h₁⟩, hboth⟩

private theorem paired_offsets (hR : 2 * √(4 - √5) ≤ φ * r)
    (hp : p ∈ activeCore 10 10 r) {v : ℂ} (hv : Active 0 (φ * r) v) :
    v ∈ closure {u | Active 0 (φ * r) u ∧
      ∀ c : ℂ, (c = -1 ∨ c = 1) → c + u / (φ : ℂ) ∈ orbit 10 10 r r p} := by
  obtain ⟨u, hu, hboth⟩ := exists_paired_offset hR hp
  refine active_mem_closure transport hR ?_ hu hboth hv
  intro x j hx hy h d hd
  simpa only [neg_neg, step] using long_step (center_neg hd) j hx hy (h (-d) (center_neg hd))

private theorem rotated_overlap_mem_closure (hR : 2 * √(4 - √5) ≤ φ * r)
    (hp : p ∈ activeCore 10 10 r) (hc : c = -1 ∨ c = 1) {z : ℂ}
    (hz : z ∈ overlap r) (i : ℕ) :
    (rotation 10 c)^[i] z ∈ closure (orbit 10 10 r r p) := by
  let f (u : ℂ) := c + η ^ (9 * i) * (u / (φ : ℂ))
  have hf : Continuous f := by fun_prop
  have hm := mem_closure_image hf.continuousAt
    (paired_offsets hR hp (active_offset hc hz))
  have hs : f '' {u | Active 0 (φ * r) u ∧
      ∀ c : ℂ, (c = -1 ∨ c = 1) → c + u / (φ : ℂ) ∈ orbit 10 10 r r p} ⊆
      orbit 10 10 r r p := by
    rintro _ ⟨u, ⟨hu, hP⟩, rfl⟩
    exact turn_offset hc (offset_norm hu.1) (hP c hc) _
  have he : f ((φ : ℂ) * (z - c)) = (rotation 10 c)^[i] z := by
    rw [iterate_rotation, Nat.cast_ofNat, clockwise, ← pow_mul]
    dsimp [f]
    rw [mul_comm (φ : ℂ), mul_div_cancel_right₀ _ phi_ne_zero]
  rw [← he]
  exact closure_mono hs hm

end GoldenOrbit

/-- At and above the order-ten overlap threshold, every active seed has orbit
closure equal to the active core. -/
theorem closure_orbit_eq_activeCore_ten {r : ℝ} {p : ℂ} (hr : overlapSuperRadius 10 10 ≤ r)
    (hp : p ∈ activeCore 10 10 r) : closure (orbit 10 10 r r p) = activeCore 10 10 r := by
  have hR : 2 * √(4 - √5) ≤ φ * r := by
    rw [← superRadius_five, ← goldenRatio_mul_overlapSuperRadius_ten]
    exact mul_le_mul_of_nonneg_left hr Real.goldenRatio_pos.le
  refine subset_antisymm (closure_minimal (orbit_subset_activeCore hp)
    (isCompact_activeCore _ _ _).isClosed) ?_
  rintro q ⟨z, hz, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
  · exact GoldenOrbit.rotated_overlap_mem_closure hR hp (Or.inl rfl) hz i
  · exact GoldenOrbit.rotated_overlap_mem_closure hR hp (Or.inr rfl) hz i

/-- At radius two every closed-union seed has a dense order-ten orbit. -/
theorem allDense_two_ten : AllDense 10 10 2 (closedUnion 2) := by
  have hr : overlapSuperRadius 10 10 ≤ 2 := by
    rw [overlapSuperRadius_ten]
    exact TenCover.radius_bounds.2.le.trans (by norm_num)
  have hcore := activeCore_eq_closedUnion (m := 10) (n := 10) (by decide) (by decide)
    (r := 2) le_rfl
  refine ⟨⟨leftCenter, Or.inl (mem_closedBall_self (by norm_num))⟩, fun p hp ↦ ?_⟩
  rw [DenseOrbit, ← hcore, closure_orbit_eq_activeCore_ten hr (hcore.symm ▸ hp)]

end TDCSG.Supercritical
