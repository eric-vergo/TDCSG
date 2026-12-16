/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Finiteness
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting translated lattice points and unit factors in the two crystal lattices -/

public noncomputable section

open Complex Finset
open scoped ComplexConjugate

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthUpper

variable {η z : ℂ} {R : ℝ}

/-- Imaginary projection along a unit side of the lattice, in lattice coordinates. -/
private def coord (η z : ℂ) := z.im / η.im

private theorem coord_bound (hi : 6 / 7 ≤ |η.im|) (hz : ‖z‖ ≤ R) :
    |coord η z| ≤ 7 / 6 * R := by
  rw [coord, abs_div, div_le_iff₀ (by linarith : 0 < |η.im|)]
  nlinarith [abs_im_le_norm z, norm_nonneg z]

private theorem coordinates (hi : 6 / 7 ≤ |η.im|) (hu : ‖η‖ = 1) (c : ℂ) (x y : ℤ)
    (hz : ‖c + (x + y * η)‖ ≤ R) :
    |(x : ℝ) + -coord η (c * conj η)| ≤ 7 / 6 * R ∧
      |(y : ℝ) + coord η c| ≤ 7 / 6 * R := by
  have hη : η.im ≠ 0 := abs_pos.mp (by linarith)
  have he : η * conj η = 1 := by rw [mul_comm]; exact conj_mul_self_of_norm_eq_one hu
  constructor
  · have ht : ‖(c + (x + y * η)) * conj η‖ ≤ R := by
      rw [norm_mul, RCLike.norm_conj, hu, mul_one]
      exact hz
    rw [show (x : ℝ) + -coord η (c * conj η) =
        -coord η ((c + (x + y * η)) * conj η) by
          rw [add_mul, add_mul, mul_assoc, he, mul_one]
          simp only [coord, add_im, intCast_im, mul_im, intCast_re, conj_im, zero_mul, add_zero]
          field_simp
          ring, abs_neg]
    exact coord_bound hi ht
  · rw [show (y : ℝ) + coord η c = coord η (c + (x + y * η)) by
          simp only [coord, add_im, intCast_im, mul_im, intCast_re, zero_mul, zero_add, add_zero]
          field_simp
          ring]
    exact coord_bound hi hz

private def interval (R t : ℝ) := Icc ⌈-(7 / 6 * R) - t⌉ ⌊7 / 6 * R - t⌋

private theorem mem_interval {x : ℤ} {t : ℝ} (h : |(x : ℝ) + t| ≤ 7 / 6 * R) :
    x ∈ interval R t := by
  rw [interval, mem_Icc, Int.ceil_le, Int.le_floor]
  exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

private theorem interval_count (R t : ℝ) :
    (interval R t).card ≤ ⌊7 / 3 * R⌋₊ + 1 := by
  rw [interval, Int.card_Icc, Int.toNat_le]
  have hd : ⌊7 / 6 * R - t⌋ - ⌈-(7 / 6 * R) - t⌉ ≤ ⌊7 / 3 * R⌋ := by
    rw [Int.le_floor, Int.cast_sub]
    linarith [Int.floor_le (7 / 6 * R - t), Int.le_ceil (-(7 / 6 * R) - t)]
  rw [← Int.floor_toNat]
  omega

private def embed (η : ℂ) (p : ℤ × ℤ) : ℂ := p.1 + p.2 * η

private def patch (η c : ℂ) (R : ℝ) :=
  ((interval R (-coord η (c * conj η))) ×ˢ interval R (coord η c)).image
    fun p ↦ c + embed η p

private theorem patch_count (η c : ℂ) (R : ℝ) :
    (patch η c R).card ≤ (⌊7 / 3 * R⌋₊ + 1) ^ 2 := by
  refine card_image_le.trans ?_
  rw [card_product, sq]
  exact Nat.mul_le_mul (interval_count _ _) (interval_count _ _)

private def units (p : ℤ) :=
  ((Icc (-1 : ℤ) 1) ×ˢ Icc (-1 : ℤ) 1).filter fun q ↦
    q.1 ^ 2 + p * q.1 * q.2 + q.2 ^ 2 = 1

private theorem small {x : ℤ} (h : |(x : ℝ)| ≤ 7 / 6 * 1) :
    x ∈ Icc (-1 : ℤ) 1 := by
  have hx : |x| < 2 := by exact_mod_cast (show |(x : ℝ)| < 2 by linarith)
  rw [abs_lt] at hx
  rw [mem_Icc]
  omega

private theorem mem_units {p : ℤ} (hi : 6 / 7 ≤ |η.im|) (hu : ‖η‖ = 1)
    (hc : conj η = p - η) (x y : ℤ) (hz : ‖(x : ℂ) + y * η‖ = 1) : (x, y) ∈ units p := by
  have hb := coordinates hi hu 0 x y (R := 1) (by simp [hz])
  simp only [zero_mul, coord, zero_im, zero_div, neg_zero, add_zero] at hb
  refine mem_filter.mpr ⟨mem_product.mpr ⟨small hb.1, small hb.2⟩, ?_⟩
  have he : (x : ℂ) ^ 2 + p * (x : ℂ) * y + (y : ℂ) ^ 2 = 1 := by
    have H := conj_mul_self_of_norm_eq_one hz
    rw [map_add, map_mul, map_intCast, map_intCast] at H
    linear_combination H - ((x : ℂ) * y) * hc - (y : ℂ) ^ 2 * (conj_mul_self_of_norm_eq_one hu)
  exact_mod_cast he

/-- The image of a fixed seed has at most six linear parts. For each part the
translation coordinates lie in shifted intervals of length at most seven thirds
of the radius enclosing the images. -/
theorem encard_of_affine {S : Set ℂ} {p : ℤ} (hp : p = 0 ∨ p = 1)
    (hi : 6 / 7 ≤ |η.im|) (hu : ‖η‖ = 1) (hc : conj η = p - η)
    (hs : ∀ w ∈ S, ‖w‖ ≤ R ∧ ∃ u ∈ intLattice η, ‖u‖ = 1 ∧
      ∃ t ∈ intLattice η, w = u * z + t) :
    S.encard ≤ ↑(6 * (⌊7 / 3 * R⌋₊ + 1) ^ 2 : ℕ) := by
  let f := fun q ↦ patch η (embed η q * z) R
  have h : S ⊆ ↑((units p).biUnion f) := by
    intro w hw
    obtain ⟨hb, u, ⟨a, b, rfl⟩, h₁, t, ⟨x, y, rfl⟩, rfl⟩ := hs w hw
    have ht := coordinates hi hu _ x y hb
    exact mem_biUnion.mpr ⟨(a, b), mem_units hi hu hc _ _ h₁,
      mem_image.mpr ⟨(x, y), mem_product.mpr ⟨mem_interval ht.1, mem_interval ht.2⟩, rfl⟩⟩
  refine (Set.encard_le_encard h).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast]
  have hcard : (units p).card ≤ 6 := by rcases hp with rfl | rfl <;> decide
  exact (card_biUnion_le_card_mul _ f _ (fun _ _ ↦ patch_count _ _ _)).trans
    (Nat.mul_le_mul_right _ hcard)

end TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity.GrowthUpper
