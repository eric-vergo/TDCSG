/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FrameRatePacking
public import TDCSG.CriticalRadius.MixedFrameGap
import TDCSG.CriticalRadius.DenseCosetOrders

/-!
# A polynomial modulus for the first infinite-orbit radius

At any seed, exceeding the frame cutoff forces an infinite orbit at that same
seed after a radius increase of `3 / L`. Applied at an attaining seed this bounds
the error of the mixed frame threshold, including at equal orders.
-/

@[expose] public section

open Metric Set TDCSG.Supercritical TDCSG.CriticalRadius.ProjectionHeight

namespace TDCSG.CriticalRadius.FrameRate

/-- Power of the reciprocal tolerance in the frame count. -/
def exponent (N : ℕ) := 8 * (N.totient / 2 - 1)

/-- Explicit coefficient in the frame count, for a radius at most `B`. -/
noncomputable def coefficient (N : ℕ) (B : ℝ) :=
  cells N B * ((4 * (4 * cells N B) ^ 2) ^ (N.totient / 2 - 1)) ^ 2

variable {m n k : ℕ} {B L r : ℝ} {p : ℂ}

private theorem degree (h : Admissible m n) : 1 ≤ (m.lcm n).totient / 2 - 1 := by
  have hp := h.lcm
  by_cases he : m.lcm n = 7 ∨ m.lcm n = 9 ∨ m.lcm n = 11 ∨ 13 ≤ m.lcm n
  · have := four_lt_totient_iff.mpr he
    omega
  have : m.lcm n = 5 ∨ m.lcm n = 8 ∨ m.lcm n = 10 ∨ m.lcm n = 12 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> decide

theorem exponent_pos (h : Admissible m n) : 0 < exponent (m.lcm n) :=
  Nat.mul_pos (by decide) (degree h)

theorem coefficient_nonneg (N : ℕ) (B : ℝ) : 0 ≤ coefficient N B := by
  unfold coefficient cells
  positivity

/-- A count bound requiring finiteness only at the given seed at the enlarged
radius. The seed may be outside the disks. -/
theorem count (h : Admissible m n) (hr : r ≤ B) (hB : 2 ≤ B) (hL : 1 ≤ L)
    (hfin : (orbit m n (r + 3 / L) (r + 3 / L) p).Finite)
    (hk : (k : ℕ∞) ≤ (frames m n (closedBall p r)).encard) :
    (k : ℝ) ≤ coefficient (m.lcm n) B * L ^ exponent (m.lcm n) := by
  let N := m.lcm n
  let e := N.totient / 2 - 1
  let A := 4 * (4 * cells N B) ^ 2
  let K := A ^ e * L ^ (4 * e)
  have hN : 3 ≤ N := three_le_lcm h
  have hN₀ : m.lcm n ≠ 0 := by change N ≠ 0; omega
  have hpow : 1 ≤ A := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hc : 1 ≤ cells N B := one_le_mul_of_one_le_of_one_le hn
      (one_le_pow₀ (by linarith : 1 ≤ 1 + 12 * B))
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
  have he : 1 ≤ e := degree h
  have hLK : L ≤ K := by
    exact (le_self_pow₀ hL (show 4 * e ≠ 0 by omega)).trans
      (le_mul_of_one_le_left (zero_le_one.trans (one_le_pow₀ hL)) (one_le_pow₀ hpow))
  have hK : 0 < K := zero_lt_one.trans_le (hL.trans hLK)
  obtain ⟨T, color, hcard, hT, hc⟩ := grid hN₀ hr hB (hL.trans hLK) p
  have hinj : InjOn color (frames m n (closedBall p r)) := by
    intro f hf g hg heq
    obtain ⟨hu, ht⟩ := hc _ hf _ hg heq
    by_contra hne
    have hsmall := ht.le.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le hL) hLK)
    rw [show 3 / L = 3 * (1 / L) by ring] at hfin
    have hg' := small_gap hN hr hB hL hfin hf hg hu hsmall hne
    have hk' : (4 * (4 * (cells N B * L ^ 2)) ^ 2) ^ e = K := by
      rw [show 4 * (4 * (cells N B * L ^ 2)) ^ 2 = A * L ^ 4 by unfold A; ring,
        mul_pow, ← pow_mul]
    exact (lt_div_iff₀ hK).mp ht |>.not_ge (hg'.trans_eq (congrArg (_ * ·) hk'))
  have hcount := hk.trans (encard_le_encard_of_injOn (t := (T : Set _))
    (fun f hf ↦ hT f hf) hinj)
  rw [encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast] at hcount
  refine (Nat.cast_le.mpr hcount).trans (hcard.trans_eq ?_)
  change cells N B * K ^ 2 = cells N B * (A ^ e) ^ 2 * L ^ (8 * e)
  unfold K
  rw [mul_pow, ← pow_mul L, show 4 * e * 2 = 8 * e by omega, mul_assoc]

/-- A finite test at the seed certifies infinitude at the slightly larger radius. -/
theorem infinite_of_count_lt (h : Admissible m n) (hr : r ≤ B) (hB : 2 ≤ B) (hL : 1 ≤ L)
    (hk : coefficient (m.lcm n) B * L ^ exponent (m.lcm n) < (k : ℝ))
    (hframes : (k : ℕ∞) ≤ (frames m n (closedBall p r)).encard) :
    (orbit m n (r + 3 / L) (r + 3 / L) p).Infinite :=
  fun hfin ↦ hk.not_ge (count h hr hB hL hfin hframes)

/-- A tolerance-first version using only natural powers. -/
theorem threshold_gap (h : Admissible m n) (hB : 2 ≤ B) (hF : firstRadius m n ≤ B)
    (hL : 1 ≤ L) (hk : coefficient (m.lcm n) B * L ^ exponent (m.lcm n) < (k : ℝ) + 2) :
    firstRadius m n - threshold m n k ≤ 3 / L := by
  obtain ⟨p, hp⟩ := (isLeast_threshold h k).1
  have hs := (threshold_lt_firstRadius h k).le.trans hF
  have hi := infinite_of_count_lt h hs hB hL (by push_cast; exact hk) hp
  have ht := (hasInfinite_iff_firstRadius_le h).mp
    (hasInfinite_closedUnion_iff.mpr (infinite_GG_of_infinite_orbit hi))
  linarith

/-- A closed error bound in the frame index. -/
theorem upper_modulus (h : Admissible m n) (hB : 2 ≤ B) (hF : firstRadius m n ≤ B)
    (hk : coefficient (m.lcm n) B < (k : ℝ) + 2) :
    0 < firstRadius m n - threshold m n k ∧
    firstRadius m n - threshold m n k ≤ 4 *
      (coefficient (m.lcm n) B / ((k : ℝ) + 2)) ^ ((exponent (m.lcm n) : ℝ)⁻¹) := by
  let δ := firstRadius m n - threshold m n k
  have hδ : 0 < δ := sub_pos.mpr (threshold_lt_firstRadius h k)
  have hsmall : δ ≤ 3 / 1 := threshold_gap h hB hF le_rfl (by simpa using hk)
  have hL : 1 ≤ 4 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hcount : (k : ℝ) + 2 ≤ coefficient (m.lcm n) B * (4 / δ) ^ exponent (m.lcm n) := by
    by_contra! hlt
    have ht : δ ≤ 3 / (4 / δ) := threshold_gap h hB hF hL hlt
    rw [div_div_eq_mul_div] at ht
    linarith
  have hd := coefficient_nonneg (m.lcm n) B
  have he : (0 : ℝ) < exponent (m.lcm n) := by exact_mod_cast exponent_pos h
  refine ⟨hδ, ?_⟩
  rw [mul_comm 4, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 4),
    Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) he, Real.rpow_natCast,
    le_div_iff₀ (by positivity)]
  rw [show 4 / δ = (δ / 4)⁻¹ by rw [inv_div], inv_pow, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)] at hcount
  exact (mul_comm _ _).le.trans hcount

end TDCSG.CriticalRadius.FrameRate

end
