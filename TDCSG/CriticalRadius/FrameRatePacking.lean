/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FrameRateCompression
public import TDCSG.CriticalRadius.FrameRateSeparation
import Mathlib.Algebra.Polynomial.Roots

/-!
# Counting mixed frames by two grids

A coarse grid bounds the conjugate size needed for a generating set of small
differences. The resulting separation makes the fine grid injective.
-/

@[expose] public section

open Complex Metric Polynomial Set Submodule TDCSG.CriticalRadius.ProjectionHeight

namespace TDCSG.CriticalRadius.FrameRate

variable {m n : ℕ} {p : ℂ} {r B L : ℝ} {f g : ℂ × ℂ}

private theorem offset_le (hN : m.lcm n ≠ 0) (hr : r ≤ B) (hB : 2 ≤ B)
    (hf : f ∈ frames m n (closedBall p r)) : ‖offset f‖ ≤ 3 * B := by
  obtain ⟨i, hi⟩ := hf
  by_cases hp : p ∈ diskUnion r r
  · have hu := norm_eq_one_of_pow_eq_one (hi.bounds hN).1 hN
    have hx : f.1 * p + f.2 ∈ diskUnion r r := by
      obtain ⟨g, hg, he⟩ := hi.eval_mem_orbit hN Subset.rfl
      rw [← he]
      exact apply_mem_diskUnion hg hp
    rw [offset, norm_div, hu, div_one]
    have h := norm_sub_le (f.1 * p + f.2) (f.1 * p)
    rw [add_sub_cancel_left, norm_mul, hu, one_mul] at h
    have hp' := norm_le_of_mem_diskUnion hp
    have hx' := norm_le_of_mem_diskUnion hx
    rw [max_self] at hp' hx'
    linarith
  have he : f = (1, 0) := by
    induction hi with
    | one => rfl
    | @step i j u b c _ ht ha ih =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ih
      simp only [sub_zero, div_one, mem_closedBall, dist_comm c] at ha
      exfalso
      apply hp
      rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact .inl (mem_closedBall.mpr ha)
      · exact .inr (mem_closedBall.mpr ha)
  rw [he]
  simp only [offset, zero_div, norm_zero]
  linarith

/-- Labels combine slope and a square grid of side length `1 / (2L)`. -/
theorem grid (hN : m.lcm n ≠ 0) (hr : r ≤ B) (hB : 2 ≤ B) (hL : 1 ≤ L) (p : ℂ) :
    ∃ (T : Finset (ℂ × ℕ × ℕ)) (color : ℂ × ℂ → ℂ × ℕ × ℕ),
      (T.card : ℝ) ≤ (m.lcm n : ℝ) * (1 + 12 * B) ^ 2 * L ^ 2 ∧
      (∀ f ∈ frames m n (closedBall p r), color f ∈ T) ∧
      ∀ f ∈ frames m n (closedBall p r), ∀ g ∈ frames m n (closedBall p r),
        color f = color g → f.1 = g.1 ∧ ‖offset f - offset g‖ < 1 / L := by
  classical
  let idx (x : ℝ) := ⌊(x + 3 * B) * (2 * L)⌋₊
  let J := Finset.range (⌊12 * B * L⌋₊ + 1)
  have hL₀ : 0 < L := by linarith
  have hB₀ : 0 < B := by linarith
  have mem {x : ℝ} (hx : |x| ≤ 3 * B) : idx x ∈ J := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (by
      nlinarith only [mul_le_mul_of_nonneg_right (le_trans (le_abs_self x) hx) hL₀.le]))
  have close {x y : ℝ} (hx : |x| ≤ 3 * B) (hy : |y| ≤ 3 * B)
      (he : idx x = idx y) : |x - y| * (2 * L) < 1 := by
    have h (z : ℝ) (hz : |z| ≤ 3 * B) :
        (idx z : ℝ) ≤ (z + 3 * B) * (2 * L) ∧
        (z + 3 * B) * (2 * L) < (idx z : ℝ) + 1 :=
      ⟨Nat.floor_le (mul_nonneg (by linarith [abs_le.mp hz]) (by positivity)),
        Nat.lt_floor_add_one _⟩
    have h' := h x hx
    rw [he] at h'
    rw [← abs_of_pos (show 0 < 2 * L by positivity), ← abs_mul, abs_lt]
    constructor <;> linarith only [h', h y hy]
  let roots := nthRootsFinset (m.lcm n) (1 : ℂ)
  refine ⟨roots ×ˢ (J ×ˢ J), fun f ↦ (f.1, idx (offset f).re, idx (offset f).im), ?_, ?_, ?_⟩
  · simp only [roots, J, Finset.card_product, Finset.card_range,
      (isPrimitiveRoot_factor hN).card_nthRootsFinset, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [← sq, mul_assoc _ _ (L ^ 2), ← mul_pow]
    gcongr
    linarith [Nat.floor_le (show 0 ≤ 12 * B * L by positivity)]
  · intro f hf
    have hb := offset_le hN hr hB hf
    obtain ⟨i, hi⟩ := hf
    exact Finset.mem_product.mpr ⟨(mem_nthRootsFinset (Nat.pos_of_ne_zero hN) _).mpr
      (hi.bounds hN).1, Finset.mem_product.mpr ⟨mem ((abs_re_le_norm _).trans hb),
        mem ((abs_im_le_norm _).trans hb)⟩⟩
  intro f hf g hg he
  obtain ⟨hu, he'⟩ := Prod.mk.inj he
  have hf' := offset_le hN hr hB hf
  have hg' := offset_le hN hr hB hg
  have hx := close ((abs_re_le_norm _).trans hf') ((abs_re_le_norm _).trans hg')
    (Prod.mk.inj he').1
  have hy := close ((abs_im_le_norm _).trans hf') ((abs_im_le_norm _).trans hg')
    (Prod.mk.inj he').2
  refine ⟨hu, (norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  rw [sub_re, sub_im, lt_div_iff₀ hL₀]
  linarith

/-- The bound on the number of coarse labels at unit scale. -/
noncomputable def cells (N : ℕ) (B : ℝ) := N * (1 + 12 * B) ^ 2

private theorem offset_size (hN : m.lcm n ≠ 0) {A : Set ℂ} (hf : f ∈ frames m n A) :
    ∃ R, CyclotomicSize (m.lcm n) R (offset f) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨hu, hb⟩ := hi.bounds hN
  rw [offset, div_eq_mul_inv]
  exact ⟨_, hb.mul (CyclotomicSize.of_pow_eq_one hN (by rw [inv_pow, hu, inv_one]))⟩

/-- Same-slope differences at most `1 / L` in norm have a uniform lower bound,
even across coarse grid cells. -/
theorem small_gap (hN : 3 ≤ m.lcm n) (hr : r ≤ B) (hB : 2 ≤ B) (hL : 1 ≤ L)
    (hfin : (orbit m n (r + 3 * (1 / L)) (r + 3 * (1 / L)) p).Finite)
    (hf : f ∈ frames m n (closedBall p r)) (hg : g ∈ frames m n (closedBall p r))
    (hu : f.1 = g.1) (hle : ‖offset f - offset g‖ ≤ 1 / L) (hne : f ≠ g) :
    1 ≤ ‖offset f - offset g‖ *
      (4 * (4 * (cells (m.lcm n) B * L ^ 2)) ^ 2) ^ ((m.lcm n).totient / 2 - 1) := by
  have hN₀ : m.lcm n ≠ 0 := by omega
  have hL₀ : 0 < L := by linarith
  obtain ⟨v, w, hd, hp⟩ := small_span hN₀ (by positivity) hfin
  obtain ⟨T, color, hcard, hT, hc⟩ := grid hN₀ hr hB hL p
  have hP (x) (hx : x ∈ frames m n (closedBall p r)) (y)
      (hy : y ∈ frames m n (closedBall p r)) (he : color x = color y) :
      offset x - offset y ∈ span ℚ ({v, w} : Set ℂ) :=
    hp x hx y hy (hc x hx y hy he).1 (hc x hx y hy he).2.le
  have hgen := short_generators hN₀ hT hP hf hg (hp f hf g hg hu hle)
  have hpos : (1 : ℝ) ≤ T.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨_, hT _ hf⟩ : 1 ≤ T.card)
  obtain ⟨_, h₁⟩ := offset_size hN₀ hf
  obtain ⟨_, h₂⟩ := offset_size hN₀ hg
  have hn : offset f - offset g ≠ 0 := by
    intro he
    obtain ⟨i, hi⟩ := hg
    have hg₀ := norm_ne_zero_iff.mp ((norm_eq_one_of_pow_eq_one
      (hi.bounds hN₀).1 hN₀).trans_ne one_ne_zero)
    rw [sub_eq_zero, offset, offset, hu, div_left_inj₀ hg₀] at he
    exact hne (Prod.ext hu he)
  refine (span_gap hN (by linarith) hd hgen (h₁.sub h₂) hn).trans ?_
  unfold cells
  gcongr

end TDCSG.CriticalRadius.FrameRate

end
