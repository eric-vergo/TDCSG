/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleFilterAction
public import TDCSG.Walls.TriangleBalance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Three complex taps at arbitrary phases
-/

@[expose] public section

namespace TDCSG.Walls.TriangleFilter

open Finset AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

def symbol (u v w : ℂ) : Poly :=
  single 0 u + single (1, 0) v + single (0, 1) w

def dual (u v w : ℂ) : Poly :=
  single 0 (conj u) + single (-1, 0) (conj v) + single (0, -1) (conj w)

variable {u v w p q X Y : ℂ} {hX : ‖X‖ = 1} {hY : ‖Y‖ = 1} {a b c : ℝ}

theorem symbol_act (f : ℂ → ℂ) (x : ℂ) :
    act p q (symbol u v w) f x = u * f x + v * f (x + p) + w * f (x + q) := by
  simp [symbol, act_add, address]

theorem symbol_ev : ev X Y hX hY (symbol u v w) = u + v * X + w * Y := by simp [symbol]

theorem dual_ev : ev X Y hX hY (dual u v w) = conj (ev X Y hX hY (symbol u v w)) := by
  simp [dual, symbol_ev, Complex.inv_eq_conj hX, Complex.inv_eq_conj hY]

private theorem inside_symbol (u v w : ℂ) : Inside (symbol u v w) 1 :=
  ((inside_single (by simp [box])).add (inside_single (by simp [box]))).add
    (inside_single (by simp [box]))

private theorem inside_dual (u v w : ℂ) : Inside (dual u v w) 1 :=
  ((inside_single (by simp [box])).add (inside_single (by simp [box]))).add
    (inside_single (by simp [box]))

theorem symbol_bound (hu : ‖u‖ = a) (hv : ‖v‖ = b) (hw : ‖w‖ = c)
    (hs : a + b + c = 1) : ‖ev X Y hX hY (symbol u v w)‖ ≤ 1 := by
  rw [symbol_ev, ← hs]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans ?_) ?_)
  · rw [norm_mul, hu, hv, hX, mul_one]
  · rw [norm_mul, hw, hY, mul_one]

private theorem phase (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : ‖u‖ = a) (hv : ‖v‖ = b) (hw : ‖w‖ = c) :
    ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ∀ X Y : ℂ,
      ‖u + v * X + w * Y‖ = ‖(a : ℂ) + b * (α * X) + c * (β * Y)‖ := by
  have hu₀ : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ ha)
  refine ⟨v * a / (b * u), w * a / (c * u), ?_, ?_, ?_⟩
  · rw [norm_div, norm_mul, norm_mul, hu, hv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, div_self (by positivity)]
  · rw [norm_div, norm_mul, norm_mul, hu, hw, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hc, div_self (by positivity)]
  intro X Y
  have hb₀ : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc₀ : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [show (a : ℂ) + b * (v * a / (b * u) * X) + c * (w * a / (c * u) * Y) =
      (a / u : ℂ) * (u + v * X + w * Y) by field_simp,
    norm_mul, norm_div, hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
    div_self ha.ne', one_mul]

/-- A single-coordinate pointwise bound, allowing the two centres
to depend on the scale. -/
def Majorizes (a b c A : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ z w : ℂ, ‖z‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧
    ∀ X Y : ℂ, ‖X‖ = 1 → ‖Y‖ = 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (n : ℝ) ^ 2 * ‖(a : ℂ) + b * X + c * Y‖ ^ 2 * t ≤ 1 →
        (n : ℝ) ^ 2 * t ≤ A * (‖∑ k ∈ range n, (z * X) ^ k‖ ^ 2 + ‖∑ k ∈ range n, (w * X) ^ k‖ ^ 2)

theorem symbol_decay (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a + b + c = 1)
    (hu : ‖u‖ = a) (hv : ‖v‖ = b) (hw : ‖w‖ = c)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (h₁ : Majorizes a b c A) (h₂ : Majorizes a c b B) :
    Decay (symbol u v w) (dual u v w) (4 * A * B) := by
  obtain ⟨α, β, hα, hβ, h⟩ := phase ha hb hc hu hv hw
  refine of_axes (inside_symbol ..) (inside_dual ..) (fun _ _ _ _ ↦ symbol_bound hu hv hw hs)
    (fun _ _ _ _ ↦ dual_ev) hA hB ?_ ?_
  · intro n hn
    obtain ⟨z, z', hz, hz', ht⟩ := h₁ n hn
    refine ⟨z * α, z' * α, by simpa [hα] using hz, by simpa [hα] using hz', ?_⟩
    intro X Y hX hY t ht₀ ht₁ he
    rw [symbol_ev, h X Y] at he
    simpa only [Bool.false_eq_true, ↓reduceIte, mul_assoc] using
      ht (α * X) (β * Y) (by simp [hα, hX]) (by simp [hβ, hY]) t ht₀ ht₁ he
  · intro n hn
    obtain ⟨z, z', hz, hz', ht⟩ := h₂ n hn
    refine ⟨z * β, z' * β, by simpa [hβ] using hz, by simpa [hβ] using hz', ?_⟩
    intro X Y hX hY t ht₀ ht₁ he
    rw [symbol_ev, h X Y, add_right_comm (a : ℂ)] at he
    simpa only [↓reduceIte, mul_assoc] using
      ht (β * Y) (α * X) (by simp [hβ, hY]) (by simp [hα, hX]) t ht₀ ht₁ he

/-- The constant after balancing an estimate with spectral constant `K`. -/
def cost (K : ℝ) (d : ℕ) :=
  let C := 17 * (K + 1)
  (2 * C) ^ d * 2 ^ (d + 1) * (C + 1)

theorem cost_pos {K : ℝ} (h : 0 < K) (d : ℕ) : 0 < cost K d := by unfold cost; positivity

theorem stability {K : ℝ} (h : Decay (symbol u v w) (dual u v w) K)
    {f : ℂ → ℂ} {M ε : ℝ} (hf : Summable f) (hm : (∑' z, ‖f z‖) ≤ M)
    (he : ∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) (x : ℂ) :
    ((p ≠ 0 ∨ q ≠ 0) → ‖f x‖ ^ 2 ≤ cost K 1 * M * ε) ∧
    (Function.Injective (address p q) → ‖f x‖ ^ 3 ≤ cost K 2 * M * ε^2) := by
  have hx := (hf.norm.le_tsum x (fun _ _ ↦ norm_nonneg _)).trans hm
  have hε := (norm_nonneg _).trans (he x)
  have hk := h.pos
  have hr : ∀ z, ‖act p q (symbol u v w) f z‖ ≤ ε := by simpa only [symbol_act] using he
  constructor
  · intro hp
    simpa only [pow_one, cost] using balance (d := 1) (by decide) (norm_nonneg _) hx hε
      (by positivity) (h.lines hp hf hm hr x)
  · intro hp
    exact balance (d := 2) (by decide) (norm_nonneg _) hx hε
      (by positivity) (h.independent hp hf hm hr x)

end

end TDCSG.Walls.TriangleFilter
