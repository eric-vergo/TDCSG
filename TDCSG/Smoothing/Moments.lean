/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Basic

/-!
# Moments of radial rotations

For a finite set invariant under a small twist, the first two complex
moments vanish even with arbitrary radial weights. The opposite centre
is one unit away. The second and fourth moments there yield simultaneous
upper and lower bounds for the sum of squared radial deficits.
-/

@[expose] public section

open Finset

namespace TDCSG.Smoothing

noncomputable section

variable {c d : ℂ} {f g : ℝ → ℝ} {S : Set ℂ} {A : Finset ℂ} {R : ℝ}

/-- The first two harmonics cannot be fixed at positive radius. -/
theorem SmallTurns.phase_pow_ne_one (hf : SmallTurns f) {r : ℝ} (hr : 0 < r)
    {k : ℕ} (hk : k = 1 ∨ k = 2) : phase (f r) ^ k ≠ 1 := by
  obtain ⟨hp, hl⟩ := hf r hr
  rw [← phase_nat_mul]
  have hne : (k : ℝ) * f r ≠ 0 :=
    mul_ne_zero (by rcases hk with rfl | rfl <;> norm_num) (abs_pos.mp hp)
  intro he
  have h := one_le_abs_of_phase_eq_one hne he
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at h
  rcases hk with rfl | rfl <;> norm_num at h <;> linarith

/-- Invariance kills each of the first two angular harmonics independently
on every circle, with no need to find periods or enumerate polygons. -/
theorem sum_radial_mul_pow_eq_zero (hf : SmallTurns f)
    (ha : Set.MapsTo (twist c f) A A) (w : ℝ → ℂ) (v : ℂ)
    {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∑ z ∈ A, w ‖z - c‖ * ((z - c) * v) ^ k = 0 := by
  let F (z : ℂ) := w ‖z - c‖ * ((z - c) * v) ^ k / (1 - phase (f ‖z - c‖) ^ k)
  have hbij := (A.finite_toSet.injOn_iff_bijOn_of_mapsTo ha).mp (twist_injective c f).injOn
  have hperm : ∑ z ∈ A, F (twist c f z) = ∑ z ∈ A, F z :=
    sum_nbij (twist c f) (fun _ h ↦ ha h) hbij.injOn hbij.surjOn (fun _ _ ↦ rfl)
  calc
    _ = ∑ z ∈ A, (F z - F (twist c f z)) := by
      refine sum_congr rfl fun z _ ↦ ?_
      unfold F
      rw [norm_twist_sub, twist, add_sub_cancel_left, mul_assoc, mul_pow (phase _) _ _,
        ← sub_div]
      by_cases h : z = c
      · subst z
        rcases hk with rfl | rfl <;> simp
      have hn := sub_ne_zero.mpr (hf.phase_pow_ne_one (norm_sub_pos_iff.mpr h) hk).symm
      rw [eq_div_iff hn]
      ring
    _ = 0 := by rw [sum_sub_distrib, hperm, sub_self]

private theorem fourth (u : ℂ) :
    ‖u - 1‖ ^ 4 - ‖u‖ ^ 4 =
      1 + 4 * ‖u‖ ^ 2 + 2 * (u ^ 2).re - 4 * ((↑(‖u‖ ^ 2 + 1 : ℝ) : ℂ) * u).re := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    sq u]
  ring

private theorem second (u : ℂ) :
    ‖u - 1‖ ^ 2 - ‖u‖ ^ 2 = 1 - 2 * u.re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

/-- Exact second and fourth moments about a point one unit from the centre. -/
theorem twist_moments (hf : SmallTurns f) (ha : Set.MapsTo (twist c f) A A)
    (hd : ‖d - c‖ = 1) :
    (∑ z ∈ A, (‖z - d‖ ^ 2 - ‖z - c‖ ^ 2)) = (A.card : ℝ) ∧
    (∑ z ∈ A, (‖z - d‖ ^ 4 - ‖z - c‖ ^ 4)) =
      (A.card : ℝ) + 4 * ∑ z ∈ A, ‖z - c‖ ^ 2 := by
  let v := (d - c)⁻¹
  let u (z : ℂ) := (z - c) * v
  have hv : ‖v‖ = 1 := by simp [v, hd]
  have hc (z : ℂ) : ‖u z‖ = ‖z - c‖ := by simp [u, hv]
  have hne : d - c ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; norm_num)
  have hd' (z : ℂ) : ‖u z - 1‖ = ‖z - d‖ := by
    have he : u z - 1 = (z - d) * v := by
      unfold u
      rw [show (1 : ℂ) = (d - c) * v from (mul_inv_cancel₀ hne).symm, ← sub_mul]
      ring
    rw [he, norm_mul, hv, mul_one]
  have h1 : ∑ z ∈ A, u z = 0 := by
    simpa only [one_mul, pow_one] using
      sum_radial_mul_pow_eq_zero hf ha (fun _ ↦ 1) v (.inl rfl)
  have h2 : ∑ z ∈ A, (u z) ^ 2 = 0 := by
    simpa only [one_mul] using sum_radial_mul_pow_eq_zero hf ha (fun _ ↦ 1) v (.inr rfl)
  have h3 : ∑ z ∈ A, (↑(‖z - c‖ ^ 2 + 1 : ℝ) : ℂ) * u z = 0 := by
    simpa only [pow_one] using
      sum_radial_mul_pow_eq_zero hf ha (fun r ↦ ↑(r ^ 2 + 1 : ℝ)) v (.inl rfl)
  constructor
  · simp_rw [← hd', ← hc, second, sum_sub_distrib, ← mul_sum, ← Complex.re_sum, h1]
    simp
  · simp_rw [← hd', ← hc, fourth, hc, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      ← Complex.re_sum, h2, h3]
    simp

/-- No finite nonempty set can be invariant under both twists. -/
theorem Forward.infinite (hs : Forward f g S) (hf : SmallTurns f) (hg : SmallTurns g)
    (hne : S.Nonempty) : S.Infinite := by
  intro h
  have h₀ : Set.MapsTo (twist 0 f) h.toFinset h.toFinset := by simpa using hs.1
  have h₁ : Set.MapsTo (twist 1 g) h.toFinset h.toFinset := by simpa using hs.2
  have a := (twist_moments hf h₀ (d := 1) (by simp)).1
  have b := (twist_moments hg h₁ (d := 0) (by simp)).1
  have hp : (0 : ℝ) < h.toFinset.card := by
    exact_mod_cast card_pos.mpr (by simpa using hne : h.toFinset.Nonempty)
  rw [sum_sub_distrib] at a b
  linarith

namespace FiniteOnBalls

variable (h : FiniteOnBalls S)

/-- The truncation around one centre. -/
def cut (c : ℂ) (R : ℝ) : Finset ℂ := (h c R).toFinset

@[simp] theorem mem_cut {z : ℂ} : z ∈ h.cut c R ↔ z ∈ S ∧ ‖z - c‖ ≤ R :=
  (h c R).mem_toFinset

theorem cut_mono (c : ℂ) {r : ℝ} (hr : r ≤ R) : h.cut c r ⊆ h.cut c R := by
  intro z hz
  rw [mem_cut] at hz ⊢
  exact ⟨hz.1, hz.2.trans hr⟩

theorem mapsTo_cut (hs : Set.MapsTo (twist c f) S S) (R : ℝ) :
    Set.MapsTo (twist c f) (h.cut c R) (h.cut c R) := by
  intro z hz
  simp only [mem_coe, mem_cut, norm_twist_sub] at hz ⊢
  exact ⟨hs hz.1, hz.2⟩

/-- Number of point-centre pairs of radius at most R. -/
def pairCount (R : ℝ) : ℝ := ((h.cut 0 R).card : ℝ) + (h.cut 1 R).card

/-- Sum of squared radial deficits over those pairs. -/
def deficit (R : ℝ) : ℝ :=
  (∑ z ∈ h.cut 0 R, (R ^ 2 - ‖z - 0‖ ^ 2)) +
    ∑ z ∈ h.cut 1 R, (R ^ 2 - ‖z - 1‖ ^ 2)

private theorem crossing_ineq (hR : 1 ≤ R) (hd : ‖d - c‖ = 1) :
    (R ^ 2 + (R - 1) ^ 2) * (∑ z ∈ h.cut c R \ h.cut d R, (‖z - d‖ ^ 2 - ‖z - c‖ ^ 2)) ≤
      ∑ z ∈ h.cut c R \ h.cut d R, (‖z - d‖ ^ 4 - ‖z - c‖ ^ 4) ∧
    (∑ z ∈ h.cut c R \ h.cut d R, (‖z - d‖ ^ 4 - ‖z - c‖ ^ 4)) ≤
      (R ^ 2 + (R + 1) ^ 2) * ∑ z ∈ h.cut c R \ h.cut d R, (‖z - d‖ ^ 2 - ‖z - c‖ ^ 2) := by
  have hpt (z : ℂ) (hz : z ∈ h.cut c R \ h.cut d R) :
      R ^ 2 + (R - 1) ^ 2 ≤ ‖z - d‖ ^ 2 + ‖z - c‖ ^ 2 ∧
      ‖z - d‖ ^ 2 + ‖z - c‖ ^ 2 ≤ R ^ 2 + (R + 1) ^ 2 ∧
      0 ≤ ‖z - d‖ ^ 2 - ‖z - c‖ ^ 2 := by
    simp only [mem_sdiff, mem_cut] at hz
    have hc := hz.1.2
    have hs : R < ‖z - d‖ := lt_of_not_ge fun he ↦ hz.2 ⟨hz.1.1, he⟩
    have ht := norm_sub_le_norm_sub_add_norm_sub z c d
    rw [norm_sub_rev c d, hd] at ht
    have h₁ : R ^ 2 ≤ ‖z - d‖ ^ 2 := by gcongr
    have h₂ : ‖z - c‖ ^ 2 ≤ R ^ 2 := by gcongr
    refine ⟨add_le_add h₁ ?_, add_le_add h₂ ?_ |>.trans' (le_of_eq (add_comm _ _)),
      sub_nonneg.mpr (h₂.trans h₁)⟩
    · gcongr; linarith
    · gcongr; linarith
  rw [mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun z hz ↦ ?_
    linarith only [mul_le_mul_of_nonneg_right (hpt z hz).1 (hpt z hz).2.2]
  · refine sum_le_sum fun z hz ↦ ?_
    linarith only [mul_le_mul_of_nonneg_right (hpt z hz).2.1 (hpt z hz).2.2]

private theorem cancel_interior (A B : Finset ℂ) (a b : ℂ → ℝ) :
    (∑ z ∈ A \ B, (a z - b z)) + (∑ z ∈ B \ A, (b z - a z)) =
    (∑ z ∈ A, (a z - b z)) + ∑ z ∈ B, (b z - a z) := by
  simp_rw [show ∀ z, b z - a z = -(a z - b z) from fun z ↦ (neg_sub _ _).symm,
    sum_neg_distrib, ← sub_eq_add_neg]
  exact sum_sdiff_sub_sum_sdiff

/-- Two-sided comparison of the quadratic deficit and the number of pairs. -/
theorem deficit_bounds (hs : Forward f g S) (hf : SmallTurns f) (hg : SmallTurns g)
    (hR : 1 ≤ R) :
    R * (R - 1) * h.pairCount R ≤ 2 * h.deficit R ∧
    2 * h.deficit R ≤ R * (R + 1) * h.pairCount R := by
  have h₀ : ‖(1 : ℂ) - 0‖ = 1 := by simp
  have h₁ : ‖(0 : ℂ) - 1‖ = 1 := by simp
  obtain ⟨a, b⟩ := twist_moments hf (h.mapsTo_cut hs.1 R) h₀
  obtain ⟨a', b'⟩ := twist_moments hg (h.mapsTo_cut hs.2 R) h₁
  obtain ⟨l, u⟩ := h.crossing_ineq hR h₀
  obtain ⟨l', u'⟩ := h.crossing_ineq hR h₁
  have lo := add_le_add l l'
  have hi := add_le_add u u'
  have he (n : ℕ) := cancel_interior (h.cut 0 R) (h.cut 1 R)
    (fun z ↦ ‖z - 1‖ ^ n) (fun z ↦ ‖z - 0‖ ^ n)
  rw [← mul_add, he 2, he 4, a, b, a', b'] at lo hi
  simp only [pairCount, deficit, sum_sub_distrib, sum_const, nsmul_eq_mul]
  constructor <;> linarith

end FiniteOnBalls

end

end TDCSG.Smoothing
