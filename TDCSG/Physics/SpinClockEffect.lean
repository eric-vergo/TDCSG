/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SpinClockDesign
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive measurements for the odd spin clock

Each edge contributes a two-site positive matrix, a weighted sum of two
rank-one operators. The inverse square roots of the degrees make the
diagonal contributions sum to the identity.
-/

@[expose] public section

open ZMod Finset Complex Matrix TDCSG.Continuation
open scoped ComplexConjugate ComplexOrder

namespace TDCSG.Physics.SpinClock

noncomputable section

variable {N M : ℕ} [NeZero N] {V : Type*}

/-- The rank-one operator `u vᴴ`. -/
def outer (u v : V → ℂ) := vecMulVec u (star v)

/-- Unscaled effect of an oriented edge with detector phase `z`. -/
def edge (u v : V → ℂ) (a : ℝ) (z : ℂ) : Matrix V V ℂ :=
  outer u u + outer v v + (a : ℂ) • (z • outer u v + conj z • outer v u)

theorem edge_pos (u v : V → ℂ) {a : ℝ} (ha : |a| ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    (edge u v a z).PosSemidef := by
  let w := conj z • v
  have h : edge u v a z =
      (((1 + a) / 2 : ℝ) : ℂ) • outer (u + w) (u + w) +
      (((1 - a) / 2 : ℝ) : ℂ) • outer (u - w) (u - w) := by
    ext i j
    simp only [edge, outer, w, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, Pi.star_apply, star_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      map_add, map_sub, map_mul, starRingEnd_self_apply, ofReal_div, ofReal_add, ofReal_sub,
      ofReal_one, ofReal_ofNat]
    have hz' : z * conj z = 1 := by rw [mul_conj', hz]; norm_num
    linear_combination -v i * conj (v j) * hz'
  rw [h]
  apply PosSemidef.add
  · exact (posSemidef_vecMulVec_self_star _).smul
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr (div_nonneg
        (by linarith [(abs_le.mp ha).1]) (by norm_num)))
  · exact (posSemidef_vecMulVec_self_star _).smul
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr (div_nonneg
        (by linarith [(abs_le.mp ha).2]) (by norm_num)))

private theorem sum_edge (h : N = 2 * M + 1) (u v : V → ℂ) (a : ℝ) (i : Fin M) :
    ∑ j : ZMod N, edge u v a (label j i) = (N : ℂ) • (outer u u + outer v v) := by
  simp only [edge, sum_add_distrib, sum_const, card_univ, ZMod.card, ← smul_sum, ← sum_smul,
    ← map_sum, label_sum h, map_zero, zero_smul, add_zero, smul_zero,
    Nat.cast_smul_eq_nsmul, smul_add]

namespace Design

variable [DecidableEq V] (D : Design M V)

/-- Incidence degree, counting both ends. -/
def degree (v : V) : ℕ :=
  ∑ i, ((if D.src i = v then 1 else 0) + (if D.dst i = v then 1 else 0))

theorem degree_pos (v : V) : 0 < D.degree v := by
  obtain ⟨i, hi⟩ := D.active v
  exact sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, mem_univ _, by split_ifs <;> grind⟩

/-- A coordinate vector divided by the square root of its degree. -/
def axis (v w : V) : ℂ := if v = w then (Real.sqrt (D.degree v) : ℂ)⁻¹ else 0

private theorem axis_diag (v a b : V) :
    outer (D.axis v) (D.axis v) a b =
      if a = b then (if v = a then (1 : ℕ) else 0 : ℕ) / (D.degree a : ℂ) else 0 := by
  by_cases hva : v = a
  · subst a
    by_cases hvb : v = b
    · subst b
      simp only [outer, vecMulVec_apply, Pi.star_apply, star_def, axis, ite_true, map_inv₀,
        conj_ofReal, ← sq, inv_pow, ← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        ofReal_natCast, Nat.cast_one, one_div]
    simp [outer, vecMulVec_apply, axis, hvb]
  simp [outer, vecMulVec_apply, axis, hva]

theorem resolution :
    ∑ i, (outer (D.axis (D.src i)) (D.axis (D.src i)) +
      outer (D.axis (D.dst i)) (D.axis (D.dst i))) = (1 : Matrix V V ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.add_apply, axis_diag, Matrix.one_apply]
  by_cases he : a = b
  · simp only [he, ite_true, ← add_div, ← sum_div, ← Nat.cast_add, ← Nat.cast_sum]
    exact div_self (Nat.cast_ne_zero.mpr (D.degree_pos b).ne')
  simp [he]

/-- The fixed effect at outcome `j`. Its parameter is the visibility of the site law. -/
def effect (ε : ℝ) (j : ZMod N) : Matrix V V ℂ :=
  (N : ℂ)⁻¹ • ∑ i, edge (D.axis (D.src i)) (D.axis (D.dst i)) (2 * M * ε) (label j i)

theorem positive {ε : ℝ} (hε : 2 * (M : ℝ) * |ε| ≤ 1) (j : ZMod N) :
    (D.effect ε j).PosSemidef := by
  apply PosSemidef.smul
  · apply posSemidef_sum
    intro i _
    exact edge_pos _ _ (by rwa [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (M : ℝ))])
      (ThermalCover.norm_phase _)
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)

theorem complete (h : N = 2 * M + 1) (ε : ℝ) :
    ∑ j : ZMod N, D.effect ε j = 1 := by
  unfold effect
  rw [← smul_sum, sum_comm]
  simp only [sum_edge h, ← smul_sum, resolution, inv_smul_smul₀ (NeZero.ne (N : ℂ))]

/-- Cyclic character carried by each energy coordinate, with half computed modulo N. -/
def color (N : ℕ) (v : V) : ZMod N := -((M : ZMod N) + 1) * D.freq v

omit [NeZero N] [DecidableEq V] in
theorem color_gap (h : N = 2 * M + 1) (i : Fin M) :
    D.color N (D.src i) - D.color N (D.dst i) = -index N i := by
  have he : 2 * (M : ZMod N) + 1 = 0 := by
    calc
      _ = ((2 * M + 1 : ℕ) : ZMod N) := by push_cast; rfl
      _ = 0 := by rw [← h, ZMod.natCast_self]
  rw [color, color, D.gap, index, Nat.cast_sub i.isLt.le]
  push_cast
  linear_combination (i.val + 1 : ZMod N) * he

private theorem outer_shift (a b v w : V) (l : ZMod N) :
    stdAddChar ((D.color N a - D.color N b) * l) * outer (D.axis v) (D.axis w) a b =
    stdAddChar ((D.color N v - D.color N w) * l) * outer (D.axis v) (D.axis w) a b := by
  by_cases ha : v = a
  · by_cases hb : w = b
    · rw [ha, hb]
    · simp [outer, vecMulVec_apply, axis, hb]
  simp [outer, vecMulVec_apply, axis, ha]

/-- Covariance by diagonal unitaries commuting with the time evolution. -/
theorem covariance (h : N = 2 * M + 1) (ε : ℝ) (j l : ZMod N) (a b : V) :
    D.effect ε (j + l) a b = stdAddChar ((D.color N a - D.color N b) * l) *
      D.effect ε j a b := by
  rw [effect, effect, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm (stdAddChar _) _, Matrix.sum_apply, Matrix.sum_apply, mul_sum _ _ (stdAddChar _)]
  congr 1
  apply sum_congr rfl
  intro i _
  have hl : label (j + l) i = label j i * label l i := by
    simp only [label, mul_add, neg_add, AddChar.map_add_eq_mul]
  have hc : stdAddChar ((D.color N (D.dst i) - D.color N (D.src i)) * l) =
      conj (label l i) := by
    rw [← neg_sub, D.color_gap h, neg_mul, neg_mul, label,
      ← Complex.inv_eq_conj (ThermalCover.norm_phase _), ← AddChar.map_neg_eq_inv]
  simp only [edge, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    mul_left_comm (stdAddChar ((D.color N a - D.color N b) * l)) _ (outer _ _ _ _),
    mul_left_comm (stdAddChar ((D.color N a - D.color N b) * l)) ((2 * M * ε : ℝ) : ℂ),
    hl, map_mul]
  rw [D.outer_shift a b (D.src i) (D.src i), D.outer_shift a b (D.dst i) (D.dst i),
    D.outer_shift a b (D.src i) (D.dst i), D.outer_shift a b (D.dst i) (D.src i), hc,
    D.color_gap h, sub_self, sub_self, zero_mul, AddChar.map_zero_eq_one]
  unfold label
  rw [neg_mul]
  ring

end Design

end

end TDCSG.Physics.SpinClock
