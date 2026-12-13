/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FramePair
import TDCSG.CriticalRadius.SeedThreshold
import TDCSG.CriticalRadius.WidthContacts
import TDCSG.Family.SegmentLine
import Mathlib.Tactic.LinearCombination

/-!
# Angles at overlapping frames

At a transcendental critical radius, every pair of distinct frame factors meeting
in the closure of one orbit with collinear short shifts has the same relative cosine.
Indeed, a boundary test gives a quadratic in the seed height whose leading coefficient
determines the cosine. This also excludes a triple overlap at a single point.
-/

public section

open Complex Set TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {p y z α β γ η V : ℂ} {δ : ℝ}

private theorem isAlgebraic_two : IsAlgebraic ℚ (2 : ℝ) := by
  simpa using isAlgebraic_natCast (R := ℚ) (A := ℝ) 2

private theorem re_ne_one_of_unit_ne_one {t : ℂ} (ht : ‖t‖ = 1) (hne : t ≠ 1) :
    t.re ≠ 1 := by
  intro hr
  have hi := sq_norm_sub_sq_re t
  rw [ht, hr, sub_self, eq_comm, sq_eq_zero_iff] at hi
  exact hne (Complex.ext hr hi)

private theorem exists_quadratic_of_frame_projections {x t : ℂ} {Y : ℝ}
    (ht : ‖t‖ = 1) (hta : IsAlgebraic ℚ t) (hne : t ≠ 1)
    (ha : IsAlgebraic ℚ (x.im - Y)) (hb : IsAlgebraic ℚ ((t * x).im - Y)) :
    ∃ b c : ℝ, IsAlgebraic ℚ b ∧ IsAlgebraic ℚ c ∧
      (1 + t.re) * ‖x‖ ^ 2 = 2 * Y ^ 2 + b * Y + c := by
  let u := x.im - Y
  let v := (t * x).im - Y
  have hd := isAlgebraic_re hta
  have hd₀ := sub_ne_zero.mpr (re_ne_one_of_unit_ne_one ht hne).symm
  refine ⟨2 * (u + v), (u ^ 2 + v ^ 2 - 2 * t.re * u * v) / (1 - t.re),
    isAlgebraic_two.mul (ha.add hb), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact (((ha.pow 2).add (hb.pow 2)).sub (((isAlgebraic_two.mul hd).mul ha).mul hb)).mul
      (isAlgebraic_one.sub hd).inv
  · have hs := sq_norm_sub_sq_re t
    rw [ht, one_pow] at hs
    apply mul_left_cancel₀ hd₀
    rw [mul_add (1 - t.re) _ (_ / _), mul_div_cancel₀ _ hd₀, Complex.sq_norm, normSq_apply]
    unfold u v
    rw [mul_im]
    linear_combination x.re ^ 2 * hs

private theorem eq_of_quadratic_at_transcendental {R Y d e b c f g : ℝ}
    (hY : Transcendental ℚ Y) (hd : IsAlgebraic ℚ d) (he : IsAlgebraic ℚ e)
    (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c) (hf : IsAlgebraic ℚ f)
    (hg : IsAlgebraic ℚ g) (h : d * R ^ 2 = 2 * Y ^ 2 + b * Y + c)
    (h' : e * R ^ 2 = 2 * Y ^ 2 + f * Y + g) : d = e := by
  by_contra hne
  let A := 2 * (d - e)
  let B := d * f - e * b
  let C := d * g - e * c
  have hA : IsAlgebraic ℚ A := isAlgebraic_two.mul (hd.sub he)
  have hB : IsAlgebraic ℚ B := (hd.mul hf).sub (he.mul hb)
  have hC : IsAlgebraic ℚ C := (hd.mul hg).sub (he.mul hc)
  have hA₀ : 2 * A ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne))
  have heq : A * Y ^ 2 + B * Y + C = 0 := by
    unfold A B C
    linear_combination e * h - d * h'
  -- Completing the square would make the seed height algebraic.
  have hs : IsAlgebraic ℚ (2 * A * Y + B) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    have hsq : (2 * A * Y + B) ^ 2 = B ^ 2 - 2 ^ 2 * A * C := by
      linear_combination 4 * A * heq
    rw [hsq]
    exact (hB.pow 2).sub (((isAlgebraic_two.pow 2).mul hA).mul hC)
  apply hY
  simpa only [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hA₀, one_mul] using
    (isAlgebraic_two.mul hA).inv.mul (hs.sub hB)

private theorem div_mul_frame {A B : ℂ} (hA : A ≠ 0) (hV : V ≠ 0) (x : ℂ) :
    A / B * (x / (A * V)) = x / (B * V) := by
  rw [← mul_div_mul_right A B hV, div_mul_eq_mul_div,
    mul_div_cancel₀ _ (mul_ne_zero hA hV)]

variable (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
  (hbase : ¬ HasSmallFrameBasis n (criticalRadius n) p)
  (ha : y ∈ closure (frameEndpoints n (criticalRadius n) p α))
  (hb : y ∈ closure (frameEndpoints n (criticalRadius n) p β)) (hab : α ≠ β)

include hp hbase ha hb hab

/-- Multiplication by one plus the relative cosine gives a quadratic in the seed
height with leading coefficient two. -/
theorem exists_quadratic_of_frame_overlap
    (htr : Transcendental ℚ (criticalRadius n)) (hV : ‖V‖ = 1) (hδ : 0 < δ)
    (hdir : ∀ v : ℂ, FrameShift n (criticalRadius n) p v → ‖v‖ < δ → (v / V).im = 0) :
    IsAlgebraic ℚ (1 + (α / β).re) ∧ ∃ b c : ℝ, IsAlgebraic ℚ b ∧ IsAlgebraic ℚ c ∧
      (1 + (α / β).re) * criticalRadius n ^ 2 =
        2 * (p / V).im ^ 2 + b * (p / V).im + c := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  have hfin := ((isAlgebraic_or_sq_mem_adjoin_frame_height_of_frame_overlap
    hp hbase ha hb hab).resolve_left htr).1
  have hy := infinite_orbit_of_mem_closure_orbit hp
    (closure_mono (frameEndpoints_subset_orbit hn) ha)
  obtain ⟨w, -, hw, -, he⟩ := exists_frameTestCenter_of_finite_strictOrbit hy hfin
  have hVa := (isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height hp hV hδ hdir).1
  have hproj {γ : ℂ} (hg : y ∈ closure (frameEndpoints n (criticalRadius n) p γ)) :
      IsAlgebraic ℚ (((y - w) / (γ * V)).im - (p / V).im) := by
    have hγ := isAlgebraic_of_pow_eq_one hn (pow_eq_one_of_mem_closure_frameEndpoints hn hg)
    rw [sub_div, sub_im, sub_right_comm, div_eq_mul_inv w]
    exact (isAlgebraic_im_sub_of_mem_closure_frameEndpoints hn hVa hδ hdir hg).sub
      (isAlgebraic_im ((isAlgebraic_of_mem_cyclotomicField hw).mul (hγ.mul hVa).inv))
  have hα := pow_eq_one_of_mem_closure_frameEndpoints hn ha
  have hβ := pow_eq_one_of_mem_closure_frameEndpoints hn hb
  have hαn := norm_eq_one_of_pow_eq_one hα hn
  have hβn := norm_eq_one_of_pow_eq_one hβ hn
  have ht : ‖α / β‖ = 1 := by rw [norm_div, hαn, hβn, div_one]
  have hta : IsAlgebraic ℚ (α / β) := by
    rw [div_eq_mul_inv]
    exact (isAlgebraic_of_pow_eq_one hn hα).mul (isAlgebraic_of_pow_eq_one hn hβ).inv
  have hne : α / β ≠ 1 := (div_eq_one_iff_eq
    (norm_ne_zero_iff.mp (hβn.trans_ne one_ne_zero))).not.mpr hab
  have hnorm : ‖(y - w) / (α * V)‖ = criticalRadius n := by
    rw [norm_div, norm_mul, hαn, hV, one_mul, div_one, ← dist_eq_norm, ← he]
  refine ⟨isAlgebraic_one.add (isAlgebraic_re hta), ?_⟩
  rw [← hnorm]
  apply exists_quadratic_of_frame_projections ht hta hne (hproj ha)
  rw [div_mul_frame (norm_ne_zero_iff.mp (hαn.trans_ne one_ne_zero))
    (norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero))]
  exact hproj hb

/-- At a transcendental critical radius all pairs of distinct overlapping frame factors
from the same seed have the same relative cosine, even at different endpoints. -/
theorem re_div_eq_of_frame_overlaps
    (hc : z ∈ closure (frameEndpoints n (criticalRadius n) p γ))
    (hd : z ∈ closure (frameEndpoints n (criticalRadius n) p η)) (hcd : γ ≠ η)
    (htr : Transcendental ℚ (criticalRadius n)) : (α / β).re = (γ / η).re := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hp hbase
  have hY : Transcendental ℚ (p / V).im := fun h ↦ htr
    ((isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height hp hV hδ hdir).2.mpr h)
  obtain ⟨hd₁, b, c, hb₁, hc₁, h₁⟩ :=
    exists_quadratic_of_frame_overlap hp hbase ha hb hab htr hV hδ hdir
  obtain ⟨hd₂, f, g, hf₂, hg₂, h₂⟩ :=
    exists_quadratic_of_frame_overlap hp hbase hc hd hcd htr hV hδ hdir
  exact add_left_cancel (eq_of_quadratic_at_transcendental hY hd₁ hd₂ hb₁ hc₁ hf₂ hg₂ h₁ h₂)

/-- Two distinct relative cosines at limiting frame overlaps force algebraicity. -/
theorem isAlgebraic_criticalRadius_of_frame_overlaps_of_re_div_ne
    (hc : z ∈ closure (frameEndpoints n (criticalRadius n) p γ))
    (hd : z ∈ closure (frameEndpoints n (criticalRadius n) p η)) (hcd : γ ≠ η)
    (hne : (α / β).re ≠ (γ / η).re) : IsAlgebraic ℚ (criticalRadius n) := by
  by_contra htr
  exact hne (re_div_eq_of_frame_overlaps hp hbase ha hb hab hc hd hcd htr)

/-- A common limiting endpoint of three distinct factors forces algebraicity. -/
theorem isAlgebraic_criticalRadius_of_triple_frame_overlap
    (hc : y ∈ closure (frameEndpoints n (criticalRadius n) p γ)) (hac : α ≠ γ) (hbc : β ≠ γ) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_contra htr
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨V, δ, hV, hδ, hdir⟩ := exists_direction_of_not_hasSmallFrameBasis hn hp hbase
  obtain ⟨hVa, hcrit⟩ := isAlgebraic_criticalRadius_iff_isAlgebraic_frame_height hp hV hδ hdir
  have hα := pow_eq_one_of_mem_closure_frameEndpoints hn ha
  have hβ := pow_eq_one_of_mem_closure_frameEndpoints hn hb
  have hαn := norm_eq_one_of_pow_eq_one hα hn
  have hβn := norm_eq_one_of_pow_eq_one hβ hn
  have hγn := norm_eq_one_of_pow_eq_one (pow_eq_one_of_mem_closure_frameEndpoints hn hc) hn
  have hα₀ := norm_ne_zero_iff.mp (hαn.trans_ne one_ne_zero)
  have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  let t := α / β
  let u := α / γ
  have ht : ‖t‖ = 1 := by rw [show t = α / β from rfl, norm_div, hαn, hβn, div_one]
  have hu : ‖u‖ = 1 := by rw [show u = α / γ from rfl, norm_div, hαn, hγn, div_one]
  have hne : t ≠ 1 := (div_eq_one_iff_eq
    (norm_ne_zero_iff.mp (hβn.trans_ne one_ne_zero))).not.mpr hab
  -- The two distinct unit quotients with equal real parts are conjugates.
  have hre : t.re = u.re := re_div_eq_of_frame_overlaps hp hbase ha hb hab ha hc hac htr
  have him : t.im = -u.im := by
    have he : t.im ^ 2 = u.im ^ 2 := by
      rw [← sq_norm_sub_sq_re, ← sq_norm_sub_sq_re, ht, hu, hre]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left fun h ↦ hbc ?_
    have he' : t = u := Complex.ext hre h
    simp only [t, u, div_eq_mul_inv] at he'
    exact inv_injective (mul_left_cancel₀ hα₀ he')
  have hd : IsAlgebraic ℚ t.re := by
    apply isAlgebraic_re
    rw [show t = α / β from rfl, div_eq_mul_inv]
    exact (isAlgebraic_of_pow_eq_one hn hα).mul (isAlgebraic_of_pow_eq_one hn hβ).inv
  have h₁ := isAlgebraic_im_sub_of_mem_closure_frameEndpoints hn hVa hδ hdir ha
  have h₂ := isAlgebraic_im_sub_of_mem_closure_frameEndpoints hn hVa hδ hdir hb
  have h₃ := isAlgebraic_im_sub_of_mem_closure_frameEndpoints hn hVa hδ hdir hc
  have hsum : IsAlgebraic ℚ (2 * (t.re - 1) * (p / V).im) := by
    rw [← div_mul_frame (B := β) hα₀ hV₀] at h₂
    rw [← div_mul_frame (B := γ) hα₀ hV₀] at h₃
    convert (h₂.add h₃).sub ((isAlgebraic_two.mul hd).mul h₁) using 1
    simp only [mul_im, show α / β = t from rfl, show α / γ = u from rfl, hre, him]
    ring
  have h₀ := mul_ne_zero two_ne_zero (sub_ne_zero.mpr (re_ne_one_of_unit_ne_one ht hne))
  apply htr (hcrit.mpr ?_)
  simpa only [← mul_assoc, inv_mul_cancel₀ h₀, one_mul] using
    (isAlgebraic_two.mul (hd.sub isAlgebraic_one)).inv.mul hsum

end TDCSG.Family
