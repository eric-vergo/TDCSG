/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.AnnulusGramEnergy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The sharp annular Gram bound for two projective branches

Read the two rays over the same square as the columns `f w` and `f (-w)`. The odd
oblique reflection through the first along the second converts a positive uniform
Gram bound into an upper bound for its sum of squared entries.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Physics.AnnulusGram

variable {R m : ℝ} {x y : ℂ × ℂ}

/-- Squared Euclidean length in the two detector coordinates. -/
def mass (x : ℂ × ℂ) : ℝ := ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2

/-- Coordinate of the exterior product. -/
def wedge (x y : ℂ × ℂ) : ℂ := x.1 * y.2 - x.2 * y.1

/-- Gram determinant after individual normalization. -/
def gram (x y : ℂ × ℂ) : ℝ := ‖wedge x y‖ ^ 2 / (mass x * mass y)

/-- Squared normalized Hermitian overlap. -/
def fidelity (x y : ℂ × ℂ) : ℝ :=
  ‖(starRingEnd ℂ) x.1 * y.1 + (starRingEnd ℂ) x.2 * y.2‖ ^ 2 / (mass x * mass y)

private theorem mass_pos (hx : x ≠ 0) : 0 < mass x := by
  by_cases ha : x.1 = 0
  · have hb : x.2 ≠ 0 := fun h ↦ hx (Prod.ext ha h)
    unfold mass
    positivity
  · unfold mass
    positivity

theorem gram_add_fidelity (hx : x ≠ 0) (hy : y ≠ 0) :
    gram x y + fidelity x y = 1 := by
  unfold gram fidelity
  rw [← add_div, div_eq_iff (mul_pos (mass_pos hx) (mass_pos hy)).ne']
  simp only [wedge, mass, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Entries in row-major order of the reflection with eigenvectors `x,y` and eigenvalues
`1,-1` when the columns are independent. -/
def reflection (x y : ℂ × ℂ) (i : Fin 4) : ℂ :=
  ![x.1 * y.2 + x.2 * y.1, -(2 * x.1 * y.1), 2 * x.2 * y.2,
    -(x.1 * y.2 + x.2 * y.1)] i / wedge x y

theorem reflection_swap (x y : ℂ × ℂ) (i : Fin 4) :
    reflection y x i = -reflection x y i := by
  have h : wedge y x = -wedge x y := by unfold wedge; ring
  unfold reflection
  rw [h, div_neg]
  congr 2
  fin_cases i <;> simp <;> ring

theorem reflection_energy (hw : wedge x y ≠ 0) :
    ∑ i, ‖reflection x y i‖ ^ 2 = 4 / gram x y - 2 := by
  have he : ‖x.1 * y.2 + x.2 * y.1‖ ^ 2 + ‖wedge x y‖ ^ 2 =
      2 * (‖x.1‖ ^ 2 * ‖y.2‖ ^ 2 + ‖x.2‖ ^ 2 * ‖y.1‖ ^ 2) := by
    rw [wedge, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    simp only [Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
    ring
  simp only [Fin.sum_univ_succ, reflection, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, norm_div, norm_neg, div_pow,
    norm_mul, Complex.norm_ofNat, gram, div_div_eq_mul_div, mass]
  field_simp
  linear_combination 2 * he

private theorem reflection_bounds (hm : 0 < m) (hx : x ≠ 0) (hy : y ≠ 0)
    (hg : m ≤ gram x y) :
    (∑ i, ‖reflection x y i‖ ^ 2) ∈ Set.Icc 2 (4 / m - 2) := by
  have hp := hm.trans_le hg
  have hw : wedge x y ≠ 0 := by
    intro he
    simp [gram, he] at hp
  have h₁ : gram x y ≤ 1 := by
    have hn : 0 ≤ fidelity x y :=
      div_nonneg (sq_nonneg _) (mul_pos (mass_pos hx) (mass_pos hy)).le
    linarith [gram_add_fidelity hx hy]
  rw [reflection_energy hw]
  constructor
  · linarith [div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 by norm_num) hp h₁]
  · linarith [div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 by norm_num) hm hg]

/-- The optimal guaranteed normalized Gram determinant for a two-coordinate detector. -/
def target (R : ℝ) : ℝ := (2 * R / (R ^ 2 + 1)) ^ 2

private theorem target_eq (hp : 0 < R) :
    target R = 4 / (R ^ 2 + R⁻¹ ^ 2 + 2) := by
  unfold target
  field_simp
  ring

private theorem neg_mem {w : ℂ} (hw : w ∈ region R) : -w ∈ region R := by
  simpa [region] using hw

/-- Any guaranteed determinant is at most the sharp value, even on the open annulus. -/
theorem gram_bound (hR : 1 < R) {f : ℂ → ℂ × ℂ} (hf : DifferentiableOn ℂ f (region R))
    (hg : ∀ w ∈ region R, f w ≠ 0 ∧ m ≤ gram (f w) (f (-w))) : m ≤ target R := by
  by_cases hm : 0 < m
  · have hw : ∀ w ∈ region R, wedge (f w) (f (-w)) ≠ 0 := by
      intro w h hzero
      have := hm.trans_le (hg w h).2
      simp [gram, hzero] at this
    have hn : DifferentiableOn ℂ (fun w ↦ f (-w)) (region R) :=
      hf.comp differentiableOn_id.neg (fun _ ↦ neg_mem)
    let g : Fin 4 → ℂ → ℂ := fun i w ↦ reflection (f w) (f (-w)) i
    have hd : ∀ i, DifferentiableOn ℂ (g i) (region R) := by
      intro i
      unfold g reflection
      apply DifferentiableOn.div _ _ hw
      · have ha := (hf.fst.mul hn.snd).add (hf.snd.mul hn.fst)
        fin_cases i
        · exact ha
        · exact ((hf.fst.const_mul 2).mul hn.fst).neg
        · exact (hf.snd.const_mul 2).mul hn.snd
        · exact ha.neg
      · exact (hf.fst.mul hn.snd).sub (hf.snd.mul hn.fst)
    have ho : ∀ i w, w ∈ region R → g i (-w) = -g i w := by
      intro i w _
      simpa [g] using reflection_swap (f w) (f (-w)) i
    have he := odd_bounds hR hd ho (fun w h ↦
      reflection_bounds hm (hg w h).1 (hg _ (neg_mem h)).1 (hg w h).2)
    rw [target_eq (zero_lt_one.trans hR), le_div_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ hm).mp (by linarith)
  · exact le_trans (not_lt.mp hm) (sq_nonneg _)

/-- Monomial detector attaining the optimal worst case. -/
def model (w : ℂ) : ℂ × ℂ := (1, w)

theorem model_gram (w : ℂ) : gram (model w) (model (-w)) = target ‖w‖ := by
  have he : wedge (model w) (model (-w)) = -(2 * w) := by simp [model, wedge]; ring
  rw [gram, he]
  simp only [norm_neg, norm_mul, Complex.norm_ofNat, mass, model, norm_one, one_pow,
    target, div_pow]
  ring

theorem model_bound (hR : 1 < R) (w : ℂ) (hw : w ∈ region R) :
    model w ≠ 0 ∧ target R ≤ gram (model w) (model (-w)) := by
  have hp := zero_lt_one.trans hR
  have hw' := (inv_pos.mpr hp).trans hw.1
  rw [model_gram, target_eq hp, target_eq hw']
  refine ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h : (1 : ℂ) = 0), ?_⟩
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  refine add_le_add ?_ le_rfl
  rcases le_total 1 ‖w‖ with h | h
  · exact growth_mono h hw.2.le
  · have hi : 1 ≤ ‖w‖⁻¹ := one_le_inv₀ hw' |>.mpr h
    have h' := growth_mono hi ((inv_le_comm₀ hw' hp).mpr hw.1.le)
    rwa [inv_inv, add_comm] at h'

/-- Optimization over holomorphic detectors, with no growth or boundary assumptions. -/
theorem sharp (hR : 1 < R) : IsGreatest
    {m | ∃ f : ℂ → ℂ × ℂ, DifferentiableOn ℂ f (region R) ∧
      ∀ w ∈ region R, f w ≠ 0 ∧ m ≤ gram (f w) (f (-w))} (target R) := by
  refine ⟨⟨model, by unfold model; fun_prop, model_bound hR⟩, ?_⟩
  rintro _ ⟨f, hf, hg⟩
  exact gram_bound hR hf hg

/-- Equivalently, the smallest possible uniform upper bound for the squared overlap. -/
theorem sharp_fidelity (hR : 1 < R) : IsLeast
    {c | ∃ f : ℂ → ℂ × ℂ, DifferentiableOn ℂ f (region R) ∧
      ∀ w ∈ region R, f w ≠ 0 ∧ fidelity (f w) (f (-w)) ≤ c}
    (((R ^ 2 - 1) / (R ^ 2 + 1)) ^ 2) := by
  have ht : target R + ((R ^ 2 - 1) / (R ^ 2 + 1)) ^ 2 = 1 := by
    unfold target
    field_simp
    ring
  constructor
  · obtain ⟨f, hf, hg⟩ := (sharp hR).1
    refine ⟨f, hf, fun w hw ↦ ⟨(hg w hw).1, ?_⟩⟩
    linarith [(hg w hw).2, gram_add_fidelity (hg w hw).1 (hg _ (neg_mem hw)).1]
  · rintro c ⟨f, hf, hg⟩
    have hc : 1 - c ≤ target R := by
      refine gram_bound hR hf fun w hw ↦ ⟨(hg w hw).1, ?_⟩
      linarith [(hg w hw).2, gram_add_fidelity (hg w hw).1 (hg _ (neg_mem hw)).1]
    linarith

end TDCSG.Physics.AnnulusGram
