/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.GoldenBridgeBasic

/-!
# The two critical configurations for the golden bridge

Scale the vertical coordinate by the height of the first long step.
Then every coordinate and squared distance is defined over ℚ(√5).
-/

@[expose] public section

open scoped goldenRatio

namespace TDCSG.Supercritical.GoldenBridge

/-- Squared distance from a centre (x,y) to a vertex (u,v), in scaled coordinates. -/
noncomputable def d (x y u v : ℝ) : ℝ := (x - u) ^ 2 + (φ + 2) * (y - v) ^ 2

private theorem bounds : 1.61 < φ ∧ φ < 1.62 := by
  rw [Real.goldenRatio]
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h' := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private theorem cube : φ ^ 3 = 2 * φ + 1 := by
  rw [pow_succ, Real.goldenRatio_sq]
  nlinarith only [Real.goldenRatio_sq]

variable {x y r : ℝ}

/-- Above the western endpoint, the disks at B and D' meet at (2φ−3,0).
A line through that point separates the two sufficient tests. -/
private theorem west_split (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1) (hy' : y ≤ 0.18)
    (hr : 20 - 8 * φ ≤ r) :
    d x y (-φ) 1 ≤ r ∨ d x y (φ + 1) (1 - φ) ≤ r := by
  obtain ⟨hl, hu⟩ := bounds
  rcases le_total x (2 * φ - 3 + 7 / 5 * y) with h | h
  · left
    have h₁ := mul_le_mul_of_nonneg_right h
      (by linarith : 0 ≤ x + (2 * φ - 3) + 2 * φ)
    have h₂ := mul_le_mul_of_nonneg_left
      (show 7 / 5 * (x + (2 * φ - 3) + 2 * φ) ≤ (φ + 2) * (2 - y) by
        nlinarith only [hx', hl, hu, hy', mul_le_mul_of_nonneg_left hy' (by linarith : 0 ≤ φ)])
      hy
    unfold d
    linarith only [h₁, h₂, hr, Real.goldenRatio_sq]
  · right
    have h₁ := mul_le_mul_of_nonneg_right h
      (by linarith : 0 ≤ 2 * (φ + 1) - (2 * φ - 3) - x)
    have h₂ := mul_le_mul_of_nonneg_left
      (show (φ + 2) * (2 * φ - 2 + y) ≤ 7 / 5 * (2 * (φ + 1) - (2 * φ - 3) - x) by
        nlinarith only [hx', hu, hy', Real.goldenRatio_sq,
          mul_le_mul_of_nonneg_left hy' (by linarith : 0 ≤ φ)]) hy
    unfold d
    linarith only [h₁, h₂, hr, Real.goldenRatio_sq, cube]

/-- If G is covered but B fails, the five interior points of the western route
are covered. -/
theorem west (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 20 - 8 * φ ≤ r)
    (hg : d x y (1 - 2 * φ) 0 ≤ r) (hb : r < d x y (-φ) 1) :
    d x y φ 1 ≤ r ∧ d x y (φ + 1) (1 - φ) ≤ r ∧
    d x y (1 - φ) (1 - φ) ≤ r ∧ d x y (2 - φ) 1 ≤ r := by
  obtain ⟨hl, hu⟩ := bounds
  have h : (φ - 1) * x + (φ + 2) * y < φ - 1 := by
    unfold d at hg hb
    linarith only [hg, hb, Real.goldenRatio_sq]
  have hx' : x ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < φ - 1 by linarith)
    nlinarith only [h, mul_nonneg (by linarith : 0 ≤ φ + 2) hy]
  have hy' : y ≤ 0.18 := by
    nlinarith only [h, hu, mul_nonneg (by linarith : 0 ≤ φ - 1) hx,
      mul_le_mul_of_nonneg_right hl.le hy]
  have hd := (west_split hx hy hx' hy' hr).resolve_left hb.not_ge
  have inside (u v : ℝ) (hu' : -φ ≤ x - u) (hu'' : x - u ≤ φ)
      (hv : -1 ≤ y - v) (hv' : y - v ≤ 1) : d x y u v ≤ r := by
    have h₁ : (x - u) ^ 2 ≤ φ ^ 2 := sq_le_sq' hu' hu''
    have h₂ : (y - v) ^ 2 ≤ 1 ^ 2 := sq_le_sq' hv hv'
    unfold d
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ φ + 2),
      Real.goldenRatio_sq, hr, hu]
  refine ⟨inside _ _ ?_ ?_ ?_ ?_, hd, inside _ _ ?_ ?_ ?_ ?_, inside _ _ ?_ ?_ ?_ ?_⟩ <;>
    linarith only [hx, hx', hy, hy', hl, hu]

/-- The weighted mean of the squared distances to C, H and L is the squared
circumradius minus the squared distance to their circumcentre. The weights
are the unnormalized barycentric coordinates of (x,y). -/
private theorem triangle_identity (x y : ℝ) :
    (2 + 2 * φ - 2 * x + 2 * y) * d x y 0 φ +
    ((φ + 2) * (φ - y) - (φ - 1) * x) * d x y φ (-1) +
    ((φ + 1) * x - φ * (φ - y)) * d x y (φ + 2) 1 =
    (4 * φ + 2) * (20 - 8 * φ - d x y (2 * φ - 2) (2 - φ)) := by
  unfold d
  have hf : φ ^ 4 = 3 * φ + 2 := by
    rw [show 4 = 3 + 1 by decide, pow_succ, cube]
    nlinarith only [Real.goldenRatio_sq]
  have ht := cube
  have hs := Real.goldenRatio_sq
  generalize φ = g at *
  ring_nf
  simp only [hf, ht, hs]
  ring

/-- If C, H and L all fail, the centre cannot lie in their triangle. -/
private theorem triangle (hy : 0 ≤ y) (hx : 1 < x) (hy' : y < 1)
    (hx' : x < 1 + 2 * y) (hr : 20 - 8 * φ ≤ r)
    (hc : r < d x y 0 φ) (hh : r < d x y φ (-1))
    (hl : r < d x y (φ + 2) 1) : False := by
  obtain ⟨h₁, h₂⟩ := bounds
  have wc : 0 < 2 + 2 * φ - 2 * x + 2 * y := by linarith
  have wh : 0 < (φ + 2) * (φ - y) - (φ - 1) * x := by
    nlinarith only [h₁, h₂, hy', hx', Real.goldenRatio_sq,
      mul_le_mul_of_nonneg_left (show x ≤ 3 by linarith) (by linarith : 0 ≤ φ - 1),
      mul_le_mul_of_nonneg_left hy'.le (by linarith : 0 ≤ φ + 2)]
  have wl : 0 < (φ + 1) * x - φ * (φ - y) := by
    nlinarith only [Real.goldenRatio_sq, mul_nonneg Real.goldenRatio_pos.le hy,
      mul_lt_mul_of_pos_left hx (by linarith : 0 < φ + 1)]
  have hO : 0 ≤ d x y (2 * φ - 2) (2 - φ) := by
    unfold d
    have := Real.goldenRatio_pos
    positivity
  have h := mul_le_mul_of_nonneg_left (show 20 - 8 * φ - d x y (2 * φ - 2) (2 - φ) ≤ r by
    linarith) (by linarith : 0 ≤ 4 * φ + 2)
  linarith only [triangle_identity x y, h, mul_lt_mul_of_pos_left hc wc,
    mul_lt_mul_of_pos_left hh wh, mul_lt_mul_of_pos_left hl wl,
    congrArg (fun t : ℝ ↦ t * r) Real.goldenRatio_sq]

/-- A covered eastern neighbour of the right endpoint forces the centre
strictly east of that endpoint, unless C is already covered. -/
theorem east (hy : 0 ≤ y) (hc : r < d x y 0 φ)
    (he : d x y 2 φ ≤ r ∨ d x y (φ + 2) 1 ≤ r ∨ d x y (1 + 2 * φ) 0 ≤ r) :
    1 < x := by
  have h := mul_nonneg (sub_nonneg.mpr Real.one_lt_goldenRatio.le) hy
  have h' := mul_nonneg Real.goldenRatio_pos.le hy
  unfold d at he hc
  rcases he with hk | hl | hm
  · linarith only [hk, hc]
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ φ + 2 by linarith [Real.goldenRatio_pos])
    linarith only [hl, hc, Real.goldenRatio_sq, cube, h, h', hy,
      congrArg (fun t : ℝ ↦ t * y) Real.goldenRatio_sq]
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1 + 2 * φ by linarith [Real.goldenRatio_pos])
    linarith only [hm, hc, Real.goldenRatio_sq, cube, h', hy,
      congrArg (fun t : ℝ ↦ t * y) Real.goldenRatio_sq]

/-- The eastern approaches via A, I and J. -/
theorem approaches (hy : 0 ≤ y) (hx : 1 < x) (hp : d x y (-1) 0 ≤ r) :
    d x y φ 1 ≤ r ∧ d x y (φ + 1) (φ - 1) ≤ r ∧ d x y (1 - φ) (φ - 1) ≤ r := by
  have h₁ := mul_lt_mul_of_pos_left hx Real.goldenRatio_pos
  have h₂ := mul_nonneg Real.goldenRatio_pos.le hy
  have h₃ := mul_lt_mul_of_pos_left hx (sub_pos.mpr Real.goldenRatio_lt_two)
  have h₄ := mul_nonneg (sub_nonneg.mpr Real.one_lt_goldenRatio.le) hy
  unfold d at hp ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hp, hx, hy, h₁, h₂, h₃, h₄, cube,
    Real.goldenRatio_sq, congrArg (fun t : ℝ ↦ t * y) Real.goldenRatio_sq]

/-- The route through L automatically allows its predecessor D'. -/
theorem via_l (hp : d x y (-1) 0 ≤ r) (hc : r < d x y 0 φ)
    (hl : d x y (φ + 2) 1 ≤ r) : d x y (φ + 1) (1 - φ) ≤ r := by
  unfold d at *
  linarith only [hp, hc, hl, Real.goldenRatio_sq, cube]

/-- If only K remains on the east, H must also be available. -/
theorem via_k (hy : 0 ≤ y) (hx : 1 < x) (hr : 20 - 8 * φ ≤ r)
    (hp : d x y (-1) 0 ≤ r) (hc : r < d x y 0 φ)
    (hl : r < d x y (φ + 2) 1) : d x y φ (-1) ≤ r := by
  by_contra! hh
  have hy' : y < 1 := by
    unfold d at hp hc
    have h := mul_nonneg Real.goldenRatio_pos.le hy
    have h' := mul_nonneg (sub_nonneg.mpr Real.one_lt_goldenRatio.le) hy
    linarith only [hc, hp, hx, h, h', Real.goldenRatio_sq, cube, bounds.2,
      congrArg (fun t : ℝ ↦ t * y) Real.goldenRatio_sq]
  have hx' : x < 1 + 2 * y := by
    apply lt_of_mul_lt_mul_left _ (by linarith [Real.goldenRatio_pos] : 0 ≤ φ + 1)
    unfold d at hh hp
    linarith only [hp, hh, Real.goldenRatio_sq, mul_nonneg Real.goldenRatio_pos.le hy]
  exact triangle hy hx hy' hx' hr hc hh hl

end TDCSG.Supercritical.GoldenBridge
