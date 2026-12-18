/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.BoxHeightRoots

/-!
# Annulus tests on a sector

A cell is a rectangle in the coordinates `x` and `t` of the point
`x + i*x*t`. The farthest distance to a fixed site occurs at a corner.
For the nearest distance we use the enclosing Cartesian rectangle.
-/

@[expose] public section

namespace TDCSG.Supercritical.Height.Mixed.Boxes

/-- Denominator of products of two tabulated directions. -/
def Q : ℤ := S * S

/-- Endpoints measured in units of 1/4000 on the real axis and 1/400 in slope. -/
structure Cell where
  lo : ℤ
  hi : ℤ
  bot : ℤ
  top : ℤ
deriving Repr

def corner (x t : ℤ) : Gauss := ⟨x * 2500000000000, x * t * 6250000000⟩

def gap (l h u : ℤ) : ℤ := max 0 (max (l - u) (u - h))

def nearGap (c : Cell) (p : Gauss) : Gauss :=
  let l := corner c.lo c.bot
  let h := corner c.hi c.top
  ⟨gap l.x h.x p.x, gap l.y h.y p.y⟩

def close (p q : Gauss) : Bool := decide ((p.sub q).normSq ≤ 19790000000000000 ^ 2)

/-- Certify the distances with a margin of 0.001 at each boundary. -/
def within (c : Cell) (p : Gauss) : Bool :=
  close p (corner c.lo c.bot) && close p (corner c.lo c.top) &&
  close p (corner c.hi c.bot) && close p (corner c.hi c.top) &&
  decide (510000000000000 ^ 2 ≤ (nearGap c p).normSq)

/-- Membership with unscaled coordinates. -/
def Contains (c : Cell) (z : ℂ) : Prop :=
  0 ≤ c.lo ∧ 0 ≤ c.bot ∧
  ∃ t : ℝ, c.lo / 4000 ≤ z.re ∧ z.re ≤ c.hi / 4000 ∧
    c.bot / 400 ≤ t ∧ t ≤ c.top / 400 ∧ z.im = z.re * t

private def distSq (p : ℂ) (x t : ℝ) : ℝ := (p.re - x) ^ 2 + (p.im - x * t) ^ 2

private theorem at_corner {p : Gauss} {x t : ℤ} (h : close p (corner x t)) :
    distSq (p.val Q) (x / 4000) (t / 400) ≤ 1.979 ^ 2 := by
  have h' : (((p.sub (corner x t)).normSq : ℤ) : ℝ) ≤ (19790000000000000 : ℝ) ^ 2 := by
    exact_mod_cast (show (p.sub (corner x t)).normSq ≤ 19790000000000000 ^ 2 from
      of_decide_eq_true h)
  norm_num [Gauss.sub, Gauss.normSq, Gauss.val, corner, distSq, Q, S] at h' ⊢
  linarith only [h']

private theorem interpolate {a b x R : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (f : ℝ → ℝ) (hf : (b - x) * f a + (x - a) * f b - (b - a) * f x ≥ 0)
    (hl : f a ≤ R) (hu : f b ≤ R) : f x ≤ R := by
  rcases ha.eq_or_lt with h | h
  · exact h ▸ hl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (h.trans_le hb))
  linarith only [hf, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha)]

private theorem upper {c : Cell} {p : Gauss} {z : ℂ} (hz : Contains c z) (h : within c p) :
    ‖p.val Q - z‖ ≤ 1.979 := by
  obtain ⟨-, -, t, hl, hu, hb, ht, hy⟩ := hz
  simp only [within, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, -⟩ := h
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hy,
    ← sq, ← sq]
  have edge (x : ℝ) (h₁ : distSq (p.val Q) x (c.bot / 400) ≤ 1.979 ^ 2)
      (h₂ : distSq (p.val Q) x (c.top / 400) ≤ 1.979 ^ 2) :
      distSq (p.val Q) x t ≤ 1.979 ^ 2 := by
    apply interpolate hb ht _ _ h₁ h₂
    unfold distSq
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ht))
      (mul_nonneg (sub_nonneg.mpr (hb.trans ht)) (sq_nonneg x))]
  apply interpolate hl hu (fun x ↦ distSq (p.val Q) x t) _
    (edge _ (at_corner h₁) (at_corner h₂)) (edge _ (at_corner h₃) (at_corner h₄))
  unfold distSq
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
    (mul_nonneg (sub_nonneg.mpr (hl.trans hu)) (show 0 ≤ 1 + t ^ 2 by positivity))]

private theorem gap_sq {l h u : ℤ} {x : ℝ} (hl : l ≤ x * (Q : ℝ)) (hh : x * (Q : ℝ) ≤ h) :
    ((gap l h u : ℝ) / Q) ^ 2 ≤ (u / (Q : ℝ) - x) ^ 2 := by
  have hQ : (0 : ℝ) < Q := by norm_num [Q, S]
  rw [sq_le_sq, abs_of_nonneg (div_nonneg (by unfold gap; positivity) hQ.le)]
  rw [div_le_iff₀ hQ, gap, Int.cast_max, Int.cast_max, Int.cast_zero, Int.cast_sub,
    Int.cast_sub, ← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, sub_mul, div_mul_cancel₀ _ hQ.ne']
  exact max_le (abs_nonneg _) (max_le (by linarith [neg_le_abs ((u : ℝ) - x * Q)])
    (by linarith [le_abs_self ((u : ℝ) - x * Q)]))

private theorem lower {c : Cell} {p : Gauss} {z : ℂ} (hz : Contains c z) (h : within c p) :
    0.051 ≤ ‖p.val Q - z‖ := by
  obtain ⟨hx, ht, t, hl, hu, hb, ht', hy⟩ := hz
  have h₁ : 0 ≤ (c.lo : ℝ) / 4000 := by positivity
  have h₂ : 0 ≤ (c.bot : ℝ) / 400 := by positivity
  have h₃ := mul_le_mul hl hb h₂ (h₁.trans hl)
  have h₄ := mul_le_mul hu ht' (h₂.trans hb) (h₁.trans (hl.trans hu))
  have hx' := gap_sq (l := (corner c.lo c.bot).x) (h := (corner c.hi c.top).x)
    (u := p.x) (x := z.re) (by norm_num [corner, Q, S]; linarith)
      (by norm_num [corner, Q, S]; linarith)
  have hy' := gap_sq (l := (corner c.lo c.bot).y) (h := (corner c.hi c.top).y)
    (u := p.y) (x := z.im) (by norm_num [corner, Q, S]; linarith)
      (by norm_num [corner, Q, S]; linarith)
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← sq, ← sq]
  refine le_trans ?_ (add_le_add hx' hy')
  have h' : (510000000000000 : ℝ) ^ 2 ≤ (nearGap c p).normSq := by
    exact_mod_cast (show 510000000000000 ^ 2 ≤ (nearGap c p).normSq from
      of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)
  norm_num [Q, S, nearGap, Gauss.normSq] at h' ⊢
  linarith only [h']

theorem safe_of_within {c : Cell} {z u : ℂ} {p : Gauss} (hz : Contains c z)
    (hp : within c p) (hu : ‖p.val Q - u‖ ≤ 0.001) : Safe (u - z) := by
  have h := abs_norm_sub_norm_le (p.val Q - z) (u - z)
  rw [sub_sub_sub_cancel_right] at h
  obtain ⟨hl, hh⟩ := abs_le.mp (h.trans hu)
  exact ⟨by linarith [lower hz hp], by linarith [upper hz hp]⟩

end TDCSG.Supercritical.Height.Mixed.Boxes
