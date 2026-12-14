/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-!
# Simultaneous selectors in Fourier coordinates

The real symmetric seed has diagonal one with off-diagonal entries `x,y,z`
opposite the Fourier amplitudes `a,b,c`. A scalar mixture gives the exact
minimum of the larger squared error. This file works after symmetry reduction.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.CyclicSelector

variable {a b c d P Q E : ℝ}

/-- First invariant of the squared amplitudes. -/
def pairs (a b c : ℝ) := a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2

/-- Product of the three probabilities. -/
def prod (a b c : ℝ) := a ^ 2 * b ^ 2 * c ^ 2

/-- Invariants with at least two occupied modes. -/
structure Frame (a b c P Q : ℝ) : Prop where
  unit : a ^ 2 + b ^ 2 + c ^ 2 = 1
  pair : pairs a b c = P
  triple : prod a b c = Q
  pos : 0 < P

/-- Quadratic part of the error mixture. -/
def quad (a b c d x y z : ℝ) :=
  (b ^ 2 + c ^ 2) * x ^ 2 + (c ^ 2 + a ^ 2) * y ^ 2 + (a ^ 2 + b ^ 2) * z ^ 2 +
    2 * d * (a * b * x * y + b * c * y * z + c * a * z * x)

/-- Nine times the mixed squared error. The correct column has weight `(1+2*d)/3`. -/
def mix (a b c d x y z : ℝ) :=
  2 * (1 + d) - 4 * (1 + d) * (b * c * x + c * a * y + a * b * z) +
    quad a b c d x y z

/-- Worst squared error of the three columns. Both wrong columns have the same error. -/
def loss (a b c x y z : ℝ) :=
  max (mix a b c 1 x y z) (mix a b c (-1 / 2) x y z) / 9

/-- Simultaneous optimum over the three independent entries of the seed. -/
def Best (a b c E : ℝ) := IsLeast {e | ∃ x y z, loss a b c x y z ≤ e} E

/-- Determinant of the quadratic matrix. -/
def det (P Q d : ℝ) := (1 - d ^ 2) * P + (1 + d) ^ 2 * (2 * d - 1) * Q

/-- Lower bound from a single scalar mixture. -/
def bound (P Q d : ℝ) :=
  (2 * (1 + d) - 4 * (1 + d) ^ 2 * ((1 - d ^ 2) * P ^ 2 + (2 * d - 1) ^ 2 * Q) /
    det P Q d) / 9

/-- First entry of the minimizing seed. The other two are cyclic permutations. -/
def edge (a b c P Q d : ℝ) :=
  2 * (1 + d) * b * c *
    ((1 - d ^ 2) * P + (2 * d - 1) * a ^ 2 * (d - (1 + d) * a ^ 2)) / det P Q d

theorem Frame.nonneg (h : Frame a b c P Q) : 0 ≤ Q := by
  rw [← h.triple, prod]
  positivity

theorem Frame.ineq (h : Frame a b c P Q) : 9 * Q ≤ P := by
  rw [← h.triple, ← h.pair, ← one_mul (pairs a b c), ← h.unit]
  unfold pairs prod
  linarith only [sq_nonneg (a * (b ^ 2 - c ^ 2)), sq_nonneg (b * (a ^ 2 - c ^ 2)),
    sq_nonneg (c * (a ^ 2 - b ^ 2))]

theorem Frame.det_pos (h : Frame a b c P Q) (hl : -1 / 2 ≤ d) (hr : d < 1) :
    0 < det P Q d := by
  have ht : 0 < 1 + d := by linarith
  have ht' : 0 < 1 - d := by linarith
  have hm : 0 < (1 - d) * (P - 3 * Q) :=
    mul_pos ht' (by linarith [h.pos, h.ineq])
  have hn : 0 ≤ ((1 + d) * (2 * d - 1) + 3 * (1 - d)) * Q :=
    mul_nonneg (by nlinarith [sq_nonneg (d - 1)]) h.nonneg
  unfold det
  linarith only [mul_pos ht (add_pos_of_pos_of_nonneg hm hn)]

private theorem normal (h : Frame a b c P Q) (hd : det P Q d ≠ 0) :
    (b ^ 2 + c ^ 2) * edge a b c P Q d + d * a * b * edge b c a P Q d +
      d * c * a * edge c a b P Q d = 2 * (1 + d) * b * c := by
  unfold edge
  field_simp
  rw [det, ← h.triple, ← h.pair, pairs, prod]
  linear_combination (1 + d) * b * c * ((1 - d ^ 2) *
    (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) -
    (2 * d - 1) * d * a ^ 2 * (1 + d) * (b ^ 2 + c ^ 2)) * h.unit

private theorem rotate (h : Frame a b c P Q) : Frame b c a P Q := by
  refine ⟨by linarith only [h.unit], ?_, ?_, h.pos⟩
  · rw [← h.pair, pairs, pairs]
    ring
  rw [← h.triple, prod, prod]
  ring

private theorem value (h : Frame a b c P Q) (hd : det P Q d ≠ 0) :
    2 * (1 + d) - 2 * (1 + d) * (b * c * edge a b c P Q d +
      c * a * edge b c a P Q d + a * b * edge c a b P Q d) = 9 * bound P Q d := by
  unfold edge bound
  field_simp
  rw [← h.triple, ← h.pair, pairs, prod]
  linear_combination 4 * (1 + d) ^ 3 * (2 * d - 1) * a ^ 2 * b ^ 2 * c ^ 2 * h.unit

private theorem complete (h : Frame a b c P Q) (hd : det P Q d ≠ 0) (x y z : ℝ) :
    let X := edge a b c P Q d
    let Y := edge b c a P Q d
    let Z := edge c a b P Q d
    mix a b c d x y z = 9 * bound P Q d + quad a b c d (x - X) (y - Y) (z - Z) := by
  intro X Y Z
  unfold mix quad
  linear_combination (2 * x - X) * normal h hd + (2 * y - Y) * normal (rotate h) hd +
    (2 * z - Z) * normal (rotate (rotate h)) hd + value h hd

private theorem quad_nonneg (a b c x y z : ℝ) (hl : -1 / 2 ≤ d) (hr : d ≤ 1) :
    0 ≤ quad a b c d x y z := by
  have hm := mul_nonneg (show 0 ≤ 1 + d by linarith)
    (add_nonneg (add_nonneg (sq_nonneg (b * x + a * y)) (sq_nonneg (c * y + b * z)))
      (sq_nonneg (a * z + c * x)))
  have hn := mul_nonneg (sub_nonneg.mpr hr)
    (add_nonneg (add_nonneg (sq_nonneg (b * x - a * y)) (sq_nonneg (c * y - b * z)))
      (sq_nonneg (a * z - c * x)))
  unfold quad
  linarith only [hm, hn]

/-- Slope in the mixture parameter, evaluated on a fixed seed. -/
def slope (a b c x y z : ℝ) := 2 - 4 * (b * c * x + c * a * y + a * b * z) +
  2 * (a * b * x * y + b * c * y * z + c * a * z * x)

private theorem affine (a b c x y z d t : ℝ) :
    mix a b c t x y z = mix a b c d x y z + (t - d) * slope a b c x y z := by
  unfold mix quad slope
  ring

private theorem below (a b c x y z : ℝ) (hl : -1 / 2 ≤ d) (hr : d ≤ 1) :
    mix a b c d x y z ≤ 9 * loss a b c x y z := by
  unfold loss
  rcases le_total (slope a b c x y z) 0 with hs | hs
  · linarith only [affine a b c x y z d (-1 / 2),
      le_max_right (mix a b c 1 x y z) (mix a b c (-1 / 2) x y z),
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl) hs]
  linarith only [affine a b c x y z d 1,
    le_max_left (mix a b c 1 x y z) (mix a b c (-1 / 2) x y z),
    mul_nonneg (sub_nonneg.mpr hr) hs]

/-- The explicit bound holds for every real seed. -/
theorem lower (h : Frame a b c P Q) (hl : -1 / 2 ≤ d) (hr : d ≤ 1)
    (hd : det P Q d ≠ 0) (x y z : ℝ) : bound P Q d ≤ loss a b c x y z := by
  have hm := below a b c x y z hl hr
  rw [complete h hd] at hm
  exact le_of_mul_le_mul_left ((le_add_of_nonneg_right
    (quad_nonneg _ _ _ _ _ _ hl hr)).trans hm) (by norm_num : (0 : ℝ) < 9)

/-- Slope at the explicit minimizing seed. -/
def test (a b c P Q d : ℝ) :=
  slope a b c (edge a b c P Q d) (edge b c a P Q d) (edge c a b P Q d)

private theorem saddle (h : Frame a b c P Q) (hl : -1 / 2 ≤ d) (hr : d ≤ 1)
    (hd : det P Q d ≠ 0) (hs : test a b c P Q d = 0 ∨
      d = -1 / 2 ∧ test a b c P Q d ≤ 0 ∨ d = 1 ∧ 0 ≤ test a b c P Q d) :
    Best a b c (bound P Q d) := by
  let x := edge a b c P Q d
  let y := edge b c a P Q d
  let z := edge c a b P Q d
  have hm : mix a b c d x y z = 9 * bound P Q d := by
    rw [complete h hd]
    simp [x, y, z, quad]
  refine ⟨⟨x, y, z, ?_⟩, ?_⟩
  · change slope a b c x y z = 0 ∨ d = -1 / 2 ∧ slope a b c x y z ≤ 0 ∨
      d = 1 ∧ 0 ≤ slope a b c x y z at hs
    unfold loss
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 9), max_le_iff,
      affine a b c x y z d 1, affine a b c x y z d (-1 / 2), hm]
    rcases hs with hs | ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · rw [hs]
      constructor <;> ring_nf <;> exact le_rfl
    all_goals constructor <;> linarith only [hs]
  rintro _ ⟨X, Y, Z, he⟩
  exact (lower h hl hr hd X Y Z).trans he

private theorem continuous_test {l r : ℝ} (hd : ∀ t ∈ Set.Icc l r, det P Q t ≠ 0) :
    ContinuousOn (test a b c P Q) (Set.Icc l r) := by
  unfold test slope edge det
  fun_prop (disch := exact hd)

/-- Halfway test determining which side of the phase transition applies. -/
theorem test_half (h : Frame a b c P Q) : test a b c P Q (1 / 2) = 2 - 12 * P + 54 * Q := by
  have he (u v w : ℝ) : edge u v w P Q (1 / 2) = 3 * v * w := by
    have hp := h.pos
    unfold edge det
    norm_num
    field_simp
  rw [test, slope, he, he, he, ← h.pair, ← h.triple, pairs, prod]
  ring

/-- When the slope at one half is nonpositive, a mixture at or below one half
attains the optimum. The result includes the singular two-mode boundary. -/
theorem optimal (h : Frame a b c P Q) (hs : 2 - 12 * P + 54 * Q ≤ 0) :
    ∃ d ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), Best a b c (bound P Q d) ∧
      (d = 1 / 2 → 2 - 12 * P + 54 * Q = 0) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) : det P Q t ≠ 0 :=
    (h.det_pos ht.1 (by linarith [ht.2])).ne'
  by_cases ht : test a b c P Q (-1 / 2) ≤ 0
  · exact ⟨_, ⟨le_rfl, by norm_num⟩, saddle h le_rfl (by norm_num) (hd _ ⟨le_rfl, by norm_num⟩)
      (.inr (.inl ⟨rfl, ht⟩)), by norm_num⟩
  obtain ⟨d, hmem, hz⟩ := intermediate_value_Icc' (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    (continuous_test (a := a) (b := b) (c := c) hd)
    (show 0 ∈ Set.Icc _ _ from ⟨(test_half h).trans_le hs, (not_le.mp ht).le⟩)
  refine ⟨d, hmem, saddle h hmem.1 (by linarith [hmem.2]) (hd d hmem) (.inl hz), ?_⟩
  rintro rfl
  exact (test_half h).symm.trans hz

private theorem wrong_nonneg (h : Frame a b c P Q) (x y z : ℝ) :
    0 ≤ mix a b c (-1 / 2) x y z := by
  unfold mix quad
  linarith only [h.unit, sq_nonneg (2 * a - b * z - c * y), sq_nonneg (b * z - c * y),
    sq_nonneg (2 * b - c * x - a * z), sq_nonneg (c * x - a * z),
    sq_nonneg (2 * c - a * y - b * x), sq_nonneg (a * y - b * x)]

/-- On the other branch, three occupied modes ensure that the upper endpoint
has a nonsingular quadratic matrix. -/
theorem optimal_upper (h : Frame a b c P Q) (hq : 0 < Q) (hs : 0 ≤ 2 - 12 * P + 54 * Q) :
    ∃ d ∈ Set.Icc (1 / 2 : ℝ) 1, Best a b c (bound P Q d) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) : det P Q t ≠ 0 := by
    rcases ht.2.eq_or_lt with rfl | hr
    · norm_num [det, hq.ne']
    exact (h.det_pos (by linarith [ht.1]) hr).ne'
  have ht : test a b c P Q 1 ≤ 0 := by
    let x := edge a b c P Q 1
    let y := edge b c a P Q 1
    let z := edge c a b P Q 1
    have hm : mix a b c 1 x y z = 0 := by
      have hb : bound P Q 1 = 0 := by
        norm_num [bound, det]
        field_simp
        ring
      rw [complete h (hd 1 ⟨by norm_num, le_rfl⟩)]
      simp [x, y, z, quad, hb]
    change slope a b c x y z ≤ 0
    linarith only [wrong_nonneg h x y z, affine a b c x y z 1 (-1 / 2), hm]
  obtain ⟨d, hmem, hz⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (continuous_test (a := a) (b := b) (c := c) hd)
    (show 0 ∈ Set.Icc _ _ from ⟨ht, hs.trans_eq (test_half h).symm⟩)
  exact ⟨d, hmem, saddle h (by linarith [hmem.1]) hmem.2 (hd d hmem) (.inl hz)⟩

/-- With just two occupied modes, no inversion at the correct-only endpoint
is necessary. The missing amplitude is placed last by a cyclic permutation. -/
theorem two_mode (ha : a ^ 2 + b ^ 2 = 1) (hp : 0 < a ^ 2 * b ^ 2) :
    Best a b 0 (if a ^ 2 * b ^ 2 ≤ 1 / 8 then (4 - 16 * (a ^ 2 * b ^ 2)) / 9
      else 1 / (36 * (a ^ 2 * b ^ 2))) := by
  let p := a ^ 2 * b ^ 2
  have h : Frame a b 0 p 0 := ⟨by simpa, by simp [pairs, p], by simp [prod], hp⟩
  have hw (z : ℝ) : loss a b 0 0 0 z =
      max (4 - 8 * a * b * z + z ^ 2) (1 - 2 * a * b * z + z ^ 2) / 9 := by
    unfold loss mix quad
    rw [ha]
    congr 2 <;> ring
  split
  next ht =>
    refine ⟨⟨0, 0, 4 * a * b, ?_⟩, ?_⟩
    · rw [hw, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 9), max_le_iff]
      constructor <;> linarith only [ht]
    rintro _ ⟨x, y, z, he⟩
    refine le_trans ?_ he
    have hm := below a b 0 x y z (by norm_num : (-1 / 2 : ℝ) ≤ 1) le_rfl
    unfold mix quad at hm
    rw [ha] at hm
    linarith only [hm, sq_nonneg (z - 4 * a * b), sq_nonneg (b * x + a * y)]
  next ht =>
    have hab : a * b ≠ 0 := by
      intro he
      rw [← mul_pow, he] at hp
      norm_num at hp
    refine ⟨⟨0, 0, 1 / (2 * (a * b)), ?_⟩, ?_⟩
    · rw [hw, ← mul_pow]
      have hz : 2 * a * b * (1 / (2 * (a * b))) = 1 := by
        rw [mul_assoc 2 a b, mul_one_div, div_self (mul_ne_zero (by norm_num) hab)]
      rw [show 8 * a * b * (1 / (2 * (a * b))) = 4 by linarith only [hz], hz]
      norm_num
      exact le_of_eq (by ring)
    rintro _ ⟨x, y, z, he⟩
    let t := 1 / (4 * p) - 1
    have hl : -1 / 2 ≤ t := by
      have hu : p ≤ 1 / 4 := by
        unfold p
        nlinarith [sq_nonneg (a ^ 2 - b ^ 2), congrArg (· ^ 2) ha]
      have hm : 1 ≤ 1 / (4 * p) :=
        (le_div_iff₀ (by unfold p; positivity)).mpr (by linarith)
      unfold t
      linarith
    have hr : t < 1 := by
      have hm : 1 / (4 * p) < 2 :=
        (div_lt_iff₀ (by unfold p; positivity)).mpr (by unfold p; linarith)
      unfold t
      linarith
    have hd := (h.det_pos hl hr).ne'
    have hb : bound p 0 t = 1 / (36 * p) := by
      have ht' : 1 - t ^ 2 ≠ 0 := by nlinarith
      simp only [bound, det, mul_zero, add_zero]
      have hp' : p ≠ 0 := hp.ne'
      field_simp
      unfold t
      field_simp
      ring
    exact hb ▸ (lower h hl hr.le hd x y z).trans he

/-- Coincident labels. -/
theorem one_mode : Best 1 0 0 (4 / 9) := by
  refine ⟨⟨0, 0, 0, by norm_num [loss, mix, quad]⟩, ?_⟩
  rintro _ ⟨x, y, z, he⟩
  have hm := below 1 0 0 x y z (by norm_num : (-1 / 2 : ℝ) ≤ 1) le_rfl
  unfold mix quad at hm
  nlinarith

private theorem diag_pos (h : Frame a b c P Q) : 0 < b ^ 2 + c ^ 2 := by
  by_contra! hn
  have hb : b ^ 2 = 0 := by nlinarith
  have hc : c ^ 2 = 0 := by nlinarith
  have hp := h.pos
  simp [← h.pair, pairs, hb, hc] at hp

private theorem vanish (h : Frame a b c P Q) {x y z : ℝ}
    (he : quad a b c (1 / 2) x y z ≤ 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hm := quad_nonneg a b c x y z (by norm_num : (-1 / 2 : ℝ) ≤ 1) le_rfl
  unfold quad at he hm
  have h₁ := diag_pos h
  have h₂ := diag_pos (rotate h)
  have h₃ := diag_pos (rotate (rotate h))
  have h0 : (b ^ 2 + c ^ 2) * x ^ 2 + (c ^ 2 + a ^ 2) * y ^ 2 +
      (a ^ 2 + b ^ 2) * z ^ 2 ≤ 0 := by linarith only [he, hm]
  have hn₁ := mul_nonneg h₁.le (sq_nonneg x)
  have hn₂ := mul_nonneg h₂.le (sq_nonneg y)
  have hn₃ := mul_nonneg h₃.le (sq_nonneg z)
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hne
  · linarith only [h0, hn₂, hn₃, mul_pos h₁ (sq_pos_of_ne_zero hne)]
  · linarith only [h0, hn₁, hn₃, mul_pos h₂ (sq_pos_of_ne_zero hne)]
  linarith only [h0, hn₁, hn₂, mul_pos h₃ (sq_pos_of_ne_zero hne)]

/-- Sharp universal floor, with an exact test for equality. -/
theorem floor_iff (h : Frame a b c P Q) (he : Best a b c E) :
    (1 - 3 * P) / 3 ≤ E ∧ (E = (1 - 3 * P) / 3 ↔ 2 - 12 * P + 54 * Q = 0) := by
  have hl : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  have hr : (1 / 2 : ℝ) < 1 := by norm_num
  have hd := (h.det_pos hl hr).ne'
  have hb : bound P Q (1 / 2) = (1 - 3 * P) / 3 := by
    have hp := h.pos
    norm_num [bound, det]
    field_simp
    ring
  obtain ⟨x, y, z, hx⟩ := he.1
  refine ⟨hb ▸ (lower h hl hr.le hd x y z).trans hx, ?_, ?_⟩
  · intro hh
    have hm := below a b c x y z hl hr.le
    have heq := complete h hd x y z
    dsimp only at heq
    obtain ⟨h₁, h₂, h₃⟩ := vanish h (show quad a b c (1 / 2)
      (x - edge a b c P Q (1 / 2)) (y - edge b c a P Q (1 / 2))
      (z - edge c a b P Q (1 / 2)) ≤ 0 by linarith only [hh, hx, hb, hm, heq])
    rw [sub_eq_zero.mp h₁, sub_eq_zero.mp h₂, sub_eq_zero.mp h₃] at heq
    rw [← test_half h, test, ← sub_eq_zero.mp h₁, ← sub_eq_zero.mp h₂, ← sub_eq_zero.mp h₃]
    rw [← sub_eq_zero.mp h₁, ← sub_eq_zero.mp h₂, ← sub_eq_zero.mp h₃] at heq
    simp only [sub_self, quad, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero] at heq
    linarith only [heq, hb, hx, hh, below a b c x y z (by norm_num : (-1 / 2 : ℝ) ≤ 1) le_rfl,
      below a b c x y z le_rfl (by norm_num : (-1 / 2 : ℝ) ≤ 1),
      affine a b c x y z (1 / 2) 1, affine a b c x y z (1 / 2) (-1 / 2)]
  intro hs
  exact (he.unique (saddle h hl hr.le hd (.inl ((test_half h).trans hs)))).trans hb

/-- For two occupied coordinates the positive seed is parametrized by an
edge in the unit interval with either sign. Here `r` is the amplitude product. -/
theorem positive_two_mode {r : ℝ} (hr : 0 < r) (hu : r ≤ 1 / 2) :
    IsLeast {e : ℝ | ∃ t : ℝ, |t| ≤ 1 ∧
      max (4 - 8 * r * t + t ^ 2) (1 - 2 * r * t + t ^ 2) / 9 ≤ e}
      (if r ≤ 1 / 4 then (4 - 16 * r ^ 2) / 9 else (5 - 8 * r) / 9) := by
  have hm (t : ℝ) (ht : |t| ≤ 1) :
      1 - 2 * r * t + t ^ 2 ≤ 4 - 8 * r * t + t ^ 2 := by
    linarith only [hu, mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hr.le]
  split
  next h =>
    have ht : |4 * r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨⟨4 * r, ht, ?_⟩, ?_⟩
    · rw [max_eq_left (hm _ ht)]
      exact le_of_eq (by ring)
    rintro _ ⟨t, ht', he⟩
    rw [max_eq_left (hm t ht')] at he
    linarith only [he, sq_nonneg (t - 4 * r)]
  next h =>
    have ht : |(1 : ℝ)| ≤ 1 := by norm_num
    refine ⟨⟨1, ht, ?_⟩, ?_⟩
    · rw [max_eq_left (hm 1 ht)]
      exact le_of_eq (by ring)
    rintro _ ⟨t, ht', he⟩
    rw [max_eq_left (hm t ht')] at he
    have hu' := (abs_le.mp ht').2
    linarith only [he, mul_nonneg (sub_nonneg.mpr hu')
      (show 0 ≤ 8 * r - 1 - t by linarith)]

end TDCSG.Physics.CyclicSelector
