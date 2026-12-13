/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.PairedChordSample
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.Floor
import TDCSG.Walls.RhombStar

/-!
# Indexing Penrose vertices by a square quadrant

Use the half-open squares of side one third, then interlace positive and
negative indices on each axis. The same index works on every Penrose side.
-/

@[expose] public section

open Set Complex
open scoped goldenRatio ComplexConjugate

namespace TDCSG.Five.Label

private theorem rhomb_diagonals {i j : Fin 5} (h : i ≠ j) :
    1 / 2 ≤ ‖dir i + dir j‖ ∧ 1 / 2 ≤ ‖dir i - dir j‖ := by
  have hφ : φ < 5 / 3 := by
    by_contra! hn
    nlinarith [Real.goldenRatio_sq, mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ φ + 2 / 3 by linarith)]
  have hd : -(5 / 6) ≤ (dir i * conj (dir j)).re ∧ (dir i * conj (dir j)).re ≤ 5 / 6 := by
    rw [dir_mul_conj_dir]
    have hn := sub_ne_zero.mpr h
    generalize i - j = k at hn ⊢
    fin_cases k
    · exact (hn rfl).elim
    all_goals
      change -(5 / 6) ≤ (zeta ^ _).re ∧ (zeta ^ _).re ≤ 5 / 6
      norm_num [re_zeta, re_zeta_sq, re_zeta_pow_three, re_zeta_pow_four]
      constructor <;> linarith [Real.one_lt_goldenRatio]
  have hp := normSq_add (dir i) (dir j)
  have hm := normSq_sub (dir i) (dir j)
  simp only [← Complex.sq_norm, norm_dir] at hp hm
  constructor
  · nlinarith [norm_nonneg (dir i + dir j)]
  · nlinarith [norm_nonneg (dir i - dir j)]

/-- Distinct vertices are at least half a unit apart, on every side. -/
theorem penroseSide_half_le {k : ℕ} {p q : ℂ} (hp : p ∈ penroseSide k)
    (hq : q ∈ penroseSide k) (hne : p ≠ q) : 1 / 2 ≤ ‖p - q‖ := by
  have ht := penroseSide_rhombTiling k
  obtain ⟨T, hT, hpT⟩ := ht.covers p
  by_cases hqT : q ∈ T
  · obtain ⟨z, i, j, hij, hs, rfl⟩ := hT
    have hp' := (ht.corners z i j hij hs).subset ⟨hp, hpT⟩
    have hq' := (ht.corners z i j hij hs).subset ⟨hq, hqT⟩
    have hd := rhomb_diagonals hij
    simp only [rhombVertices, mem_insert_iff, mem_singleton_iff] at hp' hq'
    rcases hp' with rfl | rfl | rfl | rfl <;>
      rcases hq' with rfl | rfl | rfl | rfl
    all_goals first
      | exact (hne rfl).elim
      | simpa [add_assoc, norm_dir] using (show (1 : ℝ) / 2 ≤ 1 by norm_num)
      | rw [norm_sub_rev]; simpa [add_assoc, norm_dir] using (show (1 : ℝ) / 2 ≤ 1 by norm_num)
      | simpa [add_assoc] using hd.1
      | rw [norm_sub_rev]; simpa [add_assoc] using hd.1
      | simpa using hd.2
      | rw [norm_sub_rev]; simpa using hd.2
  · exact ht.separated_from_tile hq hT hqT hpT

/-- Interleave nonnegative and negative indices as even and odd naturals. -/
def zigzag (a : ℤ) : ℕ :=
  if a < 0 then (-2 * a - 1).toNat else (2 * a).toNat

private theorem zigzag_injective : Function.Injective zigzag := by
  intro a b h
  unfold zigzag at h
  split_ifs at h <;> omega

/-- Integer cell coordinates interlaced onto the two natural axes.
The side parameter records which vertex set is being indexed. -/
noncomputable def penroseIndex (_k : ℕ) (z : ℂ) : ℕ × ℕ :=
  (zigzag ⌊3 * z.re⌋, zigzag ⌊3 * z.im⌋)

theorem measurable_penroseIndex (k : ℕ) : Measurable (penroseIndex k) := by
  have h := measurable_of_countable zigzag
  have hc : Measurable (fun _ : ℂ ↦ (3 : ℝ)) := measurable_const
  exact (h.comp ((hc.mul continuous_re.measurable).floor)).prodMk
    (h.comp ((hc.mul continuous_im.measurable).floor))

private theorem same_cell {x y : ℝ} (h : zigzag ⌊3 * x⌋ = zigzag ⌊3 * y⌋) :
    (x - y) ^ 2 < 1 / 9 := by
  have he := zigzag_injective h
  have hlo := Int.floor_le (3 * x)
  have hhi := Int.lt_floor_add_one (3 * x)
  rw [he] at hlo hhi
  have hlt := Int.lt_floor_add_one (3 * y)
  have hle := Int.floor_le (3 * y)
  nlinarith [mul_pos (show 0 < 1 / 3 - (x - y) by linarith)
    (show 0 < 1 / 3 + (x - y) by linarith)]

theorem penroseIndex_injOn (k : ℕ) : InjOn (penroseIndex k) (penroseSide k) := by
  intro p hp q hq e
  by_contra hne
  have h := penroseSide_half_le hp hq hne
  have hs := Complex.sq_norm (p - q)
  rw [normSq_apply, sub_re, sub_im] at hs
  have h₁ : (p.re - q.re) ^ 2 < 1 / 9 := same_cell (congrArg Prod.fst e)
  have h₂ : (p.im - q.im) ^ 2 < 1 / 9 := same_cell (congrArg Prod.snd e)
  nlinarith

private theorem index_le {x y : ℝ} (h : |x - y| ≤ 1) :
    zigzag ⌊3 * x⌋ ≤ zigzag ⌊3 * y⌋ + 6 := by
  have bound {u v : ℝ} (huv : u - v ≤ 1) : ⌊3 * u⌋ ≤ ⌊3 * v⌋ + 3 := by
    rw [← Int.floor_add_intCast]
    exact Int.floor_mono (by push_cast; linarith)
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  have ha := bound h₂
  have hb := bound (u := y) (v := x) (by linarith)
  unfold zigzag
  split_ifs <;> omega

/-- Each index changes by at most six along a unit step, including
steps that cross a coordinate axis. -/
theorem penroseIndex_step {k : ℕ} {p q : ℂ} (h : PenroseEdge k p q) :
    (penroseIndex k p).1 ≤ (penroseIndex k q).1 + 6 ∧
    (penroseIndex k q).1 ≤ (penroseIndex k p).1 + 6 ∧
    (penroseIndex k p).2 ≤ (penroseIndex k q).2 + 6 ∧
    (penroseIndex k q).2 ≤ (penroseIndex k p).2 + 6 := by
  have hd : ‖p - q‖ = 1 := by
    obtain ⟨i, rfl | rfl⟩ := h.2.2
    · rw [norm_sub_rev, add_sub_cancel_left, norm_dir]
    · rw [add_sub_cancel_left, norm_dir]
  have hr : |p.re - q.re| ≤ 1 := (abs_re_le_norm (p - q)).trans_eq hd
  have hi : |p.im - q.im| ≤ 1 := (abs_im_le_norm (p - q)).trans_eq hd
  exact ⟨index_le hr, index_le ((abs_sub_comm _ _).trans_le hr),
    index_le hi, index_le ((abs_sub_comm _ _).trans_le hi)⟩

/-- Uniform bound on the number of quadrant steps per directed Penrose edge. -/
def penroseBudget (_k : ℕ) : ℕ := 12

end TDCSG.Five.Label

end
