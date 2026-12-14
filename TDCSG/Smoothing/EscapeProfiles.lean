/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Escape

/-!
# Logistic and cubic escape rates

A letter independently selects its profile, order, sign and radius.
The weighted squared-radius gap doubles for a cubic letter.
-/

@[expose] public section

open Filter Set Topology

namespace TDCSG.Smoothing.Escape

noncomputable section

/-- A finite-order disk turn and the choice of activation at its rim. -/
structure Disk where
  sign : ℝ
  unit : |sign| = 1
  order : ℕ
  pos : 0 < order
  radius : ℝ
  cubic : Bool

namespace Disk

/-- Closed disk action, in revolutions. -/
def hard (A : Disk) (r : ℝ) : ℝ :=
  if r ^ 2 ≤ A.radius ^ 2 then A.sign / A.order else 0

/-- Symmetric smoothing in the squared radius. -/
def smooth (A : Disk) (h : ℝ) : ℝ → ℝ :=
  if A.cubic then cubicLogisticTurns (· ^ 2) A.sign A.order A.radius h
  else logisticTurns (· ^ 2) A.sign A.order A.radius h

/-- The exponential barrier for one test. -/
def gap (A : Disk) (r : ℝ) : ℝ :=
  (if A.cubic then 2 else 1) * |r ^ 2 - A.radius ^ 2|

end Disk

/-- The proposed exponent is positive and attained at a noncentral test. -/
def Minimum (A : Bool → Disk) (p : ℂ) (D : ℝ) : Prop :=
  0 < D ∧ IsLeast {d | ∃ x ∈ sites (fun i ↦ (A i).hard) p, ∃ i,
    x ≠ center i ∧ (A i).gap ‖x - center i‖ = d} D

namespace Disk

private def factor (A : Disk) (x : ℝ) : ℝ :=
  (if A.cubic then (3 + x) / (1 + x) ^ 3 else 1 / (1 + x)) / A.order

private theorem tail_of_factor (A : Disk) (r s : ℝ) (hs : |s| = 1)
    (d : ℝ → ℝ) (hd : Continuous d) (hp : 0 < d r)
    (he : A.gap r = (if A.cubic then 2 else 1) * d r)
    (hf : ∀ h y, s * (A.smooth h y - A.hard r) =
      A.factor (Real.exp (-(d y / h))) *
        Real.exp (-((if A.cubic then 2 else 1) * d y / h))) :
    Tail A.smooth r (A.hard r) (A.gap r) := by
  let L := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 r
  let m : ℝ := if A.cubic then 2 else 1
  let v (x : ℝ × ℝ) := Real.exp (-(d x.2 / x.1))
  have h₁ : Tendsto Prod.fst L (𝓝[>] (0 : ℝ)) := tendsto_fst
  have h₂ : Tendsto (fun x ↦ d x.2) L (𝓝 (d r)) := (hd.tendsto r).comp tendsto_snd
  have hv : Tendsto v L (𝓝 0) := by
    simp only [v, div_eq_mul_inv]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (h₂.pos_mul_atTop hp (tendsto_inv_nhdsGT_zero.comp h₁)))
  have hn : (0 : ℝ) < A.order := by exact_mod_cast A.pos
  have hc : ContinuousAt A.factor 0 := by
    unfold factor
    split <;> fun_prop (disch := norm_num)
  have ht : Tendsto (fun x ↦ A.factor (v x)) L (𝓝 (A.factor 0)) := hc.tendsto.comp hv
  have hpos : 0 < A.factor 0 := by unfold factor; split <;> positivity
  have h₀ := ht.eventually_const_lt hpos
  refine ⟨s, hs, ?_, ?_⟩
  · filter_upwards [h₀] with x hx
    rw [hf]
    exact mul_pos hx (Real.exp_pos _)
  · have hm := ((h₁.mono_right nhdsWithin_le_nhds).mul (ht.log hpos.ne')).sub (h₂.const_mul m)
    rw [zero_mul, zero_sub] at hm
    rw [he]
    refine hm.congr' ?_
    filter_upwards [h₀, h₁.eventually eventually_mem_nhdsWithin] with x hx h
    have hx' : 0 < x.1 := h
    change x.1 * Real.log (A.factor (v x)) - m * d x.2 =
      x.1 * Real.log (s * (A.smooth x.1 x.2 - A.hard r))
    rw [hf, Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp [v, m]
    field_simp
    ring

private theorem square (A : Disk) : A.sign * A.sign = 1 := by
  simpa [sq] using (sq_abs A.sign).symm.trans (congrArg (· ^ 2) A.unit)

/-- Off the rim the cubic error decays with twice the logarithmic rate. -/
theorem tail (A : Disk) (r : ℝ) (hr : 0 < A.gap r) :
    Tail A.smooth r (A.hard r) (A.gap r) := by
  have hn : (0 : ℝ) < A.order := by exact_mod_cast A.pos
  have hne : r ^ 2 ≠ A.radius ^ 2 := by
    intro h
    simp [gap, h] at hr
  rcases lt_or_gt_of_ne hne with hi | hi
  · apply A.tail_of_factor r (-A.sign) (by rw [abs_neg, A.unit])
      (fun y ↦ A.radius ^ 2 - y ^ 2) (by fun_prop) (sub_pos.mpr hi)
      (by rw [gap, abs_sub_comm, abs_of_pos (sub_pos.mpr hi)])
    intro h y
    have he : y ^ 2 - A.radius ^ 2 = -(A.radius ^ 2 - y ^ 2) := by ring
    let x := Real.exp (-((A.radius ^ 2 - y ^ 2) / h))
    have hx : 0 < x := Real.exp_pos _
    have he₂ : Real.exp (-(2 * (A.radius ^ 2 - y ^ 2) / h)) = x ^ 2 := by
      rw [show -(2 * (A.radius ^ 2 - y ^ 2) / h) =
        -((A.radius ^ 2 - y ^ 2) / h) + -((A.radius ^ 2 - y ^ 2) / h) by ring,
        Real.exp_add, sq x]
    rw [hard, ite_eq_left hi.le]
    cases hA : A.cubic <;>
      simp only [smooth, factor, hA, Bool.false_eq_true, ↓reduceIte, cubicLogisticTurns,
        cubicActivation, logisticTurns, he, neg_div, he₂, Nat.cast_one, one_mul] <;>
      try dsimp only [x]
    all_goals
      field_simp
      ring_nf
      simp [A.square, sq]
  · apply A.tail_of_factor r A.sign A.unit (fun y ↦ y ^ 2 - A.radius ^ 2)
      (by fun_prop) (sub_pos.mpr hi) (by rw [gap, abs_of_pos (sub_pos.mpr hi)])
    intro h y
    let x := Real.exp (-((y ^ 2 - A.radius ^ 2) / h))
    have hx : 0 < x := Real.exp_pos _
    have he : Real.exp ((y ^ 2 - A.radius ^ 2) / h) = x⁻¹ := by
      rw [show x = _ from Real.exp_neg _, inv_inv]
    have he₂ : Real.exp (-(2 * (y ^ 2 - A.radius ^ 2) / h)) = x ^ 2 := by
      rw [show -(2 * (y ^ 2 - A.radius ^ 2) / h) =
        -((y ^ 2 - A.radius ^ 2) / h) + -((y ^ 2 - A.radius ^ 2) / h) by ring,
        Real.exp_add, sq x]
    rw [hard, ite_eq_right hi.not_ge]
    cases hA : A.cubic <;>
      simp only [smooth, factor, hA, Bool.false_eq_true, ↓reduceIte, cubicLogisticTurns,
        cubicActivation, logisticTurns, he, he₂, Nat.cast_one, one_mul] <;>
      dsimp only [x]
    all_goals
      field_simp
      ring_nf
      simp [A.square, sq]

theorem period (A : Disk) (r : ℝ) : phase (A.order * A.hard r) = 1 := by
  have hn : (0 : ℝ) < A.order := by exact_mod_cast A.pos
  rw [hard]
  split
  · rw [mul_div_cancel₀ _ hn.ne']
    apply phase_eq_one_iff.mpr
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp A.unit with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  · simp

end Disk

/-- The first forward exit for any mixture of logistic and cubic letters. -/
theorem profiles {A : Bool → Disk} {p : ℂ} {D : ℝ}
    (hF : (sites (fun i ↦ (A i).hard) p).Finite) (hD : Minimum A p D) :
    Law (sites (fun i ↦ (A i).hard) p) p (fun h i ↦ (A i).smooth h) D := by
  apply law hF hD.1
  constructor
  · intro x hx i hi
    have hd := hD.2.2 (show (A i).gap ‖x - center i‖ ∈ _ from ⟨x, hx, i, hi, rfl⟩)
    exact ⟨_, hd, (A i).tail _ (hD.1.trans_le hd)⟩
  · obtain ⟨x, hx, i, hi, he⟩ := hD.2.1
    exact ⟨x, hx, i, hi, he ▸ (A i).tail _ (he.symm ▸ hD.1),
      (A i).order, (A i).pos, (A i).period _⟩

end

end TDCSG.Smoothing.Escape
