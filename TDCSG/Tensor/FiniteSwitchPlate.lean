/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.SwitchSynthesis
public import TDCSG.CriticalRadius.Five
import TDCSG.CriticalRadius.FoldedWalk

/-! # A fixed antipodal menu at the first nonzero switch from zero -/

@[expose] public section

open TDCSG.Five TDCSG.CriticalRadius TDCSG.Walls.SwitchTable
open scoped Real goldenRatio ComplexConjugate

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch

local notation "ζ" => zeta

/-- First radius at which a nonzero vertex of either pentagon through zero
can turn about the opposite center. -/
noncomputable def radius : ℝ := √(6 - √5)

/-- Exact integer model with squared radius `7 - 2φ`. -/
def model : Cyc.Model := { Cyc.pentagon with α := 7, β := -2 }

/-- The common seed in cyclotomic coordinates. -/
def zero : Cyc := ⟨0, 0, 0, 0⟩

theorem radius_eq : radius = √(model.α + model.β * φ) := by
  simp [radius, model, Real.goldenRatio]
  congr 1
  ring

theorem subcritical : radius < criticalRadius 5 := by
  rw [criticalRadius_five, radius_eq]
  norm_num [model]
  apply Real.sqrt_lt_sqrt <;>
    nlinarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two, Real.one_lt_goldenRatio]

theorem finite : (orbit 5 5 radius radius 0).Finite := by
  by_contra h
  exact (not_finite_iff_infinite.mpr (infinite_GG_of_infinite_orbit h))
    (finite_GG_of_lt_criticalRadius subcritical)

theorem sound : model.IsSound 5 :=
  ⟨Cyc.pentagon_isSound.embed_rot, Cyc.pentagon_isSound.embed_rotInv⟩

@[simp] theorem embed_zero : zero.embed = 0 := by simp [zero, Cyc.embed]

theorem endpoint {w : List Letter} (h : model.valid w zero zero = true) :
    applyWord 5 radius w 0 = (model.run w zero).embed := by
  have hv := sound.wordValid_of_valid h radius_eq.ge
  rw [embed_zero] at hv
  rw [sound.embed_run, embed_zero]
  simpa using applyWord_segment hv (s := 0) (by simp)

theorem mem_of_valid {w : List Letter} (h : model.valid w zero zero = true) :
    (model.run w zero).embed ∈ orbit 5 5 radius radius 0 := by
  rw [← endpoint h]
  exact applyWord_mem_orbit _ (mem_orbit_self _ _ _ _ _)

theorem neg_mem {r : ℝ} {z : ℂ} (h : z ∈ orbit 5 5 r r 0) : -z ∈ orbit 5 5 r r 0 := by
  simpa only [neg_zero] using FoldedWalk.neg_mem_orbit (by decide) h

/-! ## Exact signs of coordinates and determinants -/

def positive (a b : ℤ) : Bool :=
  nonnegCheck a b && !(a == 0 && b == 0)

theorem positive_sound {a b : ℤ} (h : positive a b = true) :
    0 < (a : ℝ) + b * φ := by
  simp only [positive, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  refine (nonneg_of_nonnegCheck h.1).lt_of_ne fun he ↦ ?_
  obtain ⟨rfl, rfl⟩ := eq_zero_of_add_mul_phi_eq_zero he.symm
  simp at h

/-- Twice the real part is `(2 c₀ - c₁) + (c₁ - c₂ - c₃) φ`. -/
def rightCheck (x : Cyc) : Bool :=
  positive (2 * x.c0 - x.c1) (x.c1 - x.c2 - x.c3)

/-- Sign of the imaginary part after dividing by the positive `Im ζ`. -/
def upperCheck (x : Cyc) : Bool :=
  positive (x.c1 - x.c2 + x.c3) (x.c2 - x.c3)

theorem right_of_check {x : Cyc} (h : rightCheck x = true) : 0 < x.embed.re := by
  have hp := positive_sound h
  push_cast at hp
  simp only [Cyc.embed, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero, re_zeta, re_zeta_sq, re_zeta_pow_three]
  linarith

theorem zeta_im_pos : 0 < (ζ).im := by
  rw [zeta, show 2 * π * Complex.I / 5 = ((2 * π / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem upper_of_check {x : Cyc} (h : upperCheck x = true) : 0 < x.embed.im := by
  have hp := positive_sound h
  push_cast at hp
  have hsq : (ζ ^ 2).im = (φ - 1) * (ζ).im := by rw [sq, Complex.mul_im, re_zeta]; ring
  simp only [Cyc.embed, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, zero_add, ← conj_zeta_sq, Complex.conj_im, hsq]
  linarith only [mul_pos hp zeta_im_pos]

theorem slope_lt {x y : Cyc} (hx : 0 < x.embed.re) (hy : 0 < y.embed.re)
    (h : upperCheck (x.conj.mul y) = true) :
    x.embed.im / x.embed.re < y.embed.im / y.embed.re := by
  have hp := upper_of_check h
  rw [Cyc.embed_mul, Cyc.embed_conj, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hp
  rw [div_lt_div_iff₀ hx hy]
  linarith

/-! ## Ten directions, with the middle eight for four copies -/

/-- Words in execution order. Letters `a` and `b` turn clockwise. -/
def tenWords : Fin 10 → List Letter :=
  ![[.b, .a], [.bInv], [.aInv, .bInv, .bInv], [.bInv, .bInv], [.a, .bInv, .bInv],
    [.aInv, .b, .b], [.b, .b], [.a, .b, .b], [.b], [.bInv, .aInv]]

def tenSites (i : Fin 10) : Cyc := model.run (tenWords i) zero

theorem ten_valid (i : Fin 10) : model.valid (tenWords i) zero zero = true := by
  fin_cases i <;> decide

theorem ten_right (i : Fin 10) : 0 < (tenSites i).embed.re := by
  apply right_of_check
  fin_cases i <;> decide

theorem ten_slopes : StrictMono fun i ↦ (tenSites i).embed.im / (tenSites i).embed.re := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ slope_lt (ten_right _) (ten_right _) ?_
  fin_cases i <;> decide

def slot (i : Fin 8) : Fin 10 := ⟨i.val + 1, by omega⟩

/-- Execution words of the eight representatives. -/
def word (i : Fin 8) : List Letter := tenWords (slot i)

/-- Right-hand sites of the four-copy plate in strictly increasing slope order. -/
noncomputable def p (i : Fin 8) : ℂ := (tenSites (slot i)).embed

theorem replay (i : Fin 8) : (Cyc.pentagon.run (word i) zero).embed = p i := by
  fin_cases i <;> rfl

theorem valid (i : Fin 8) : model.valid (word i) zero zero = true := ten_valid _

theorem right (i : Fin 8) : 0 < (p i).re := ten_right _

theorem slopes : StrictMono fun i ↦ (p i).im / (p i).re :=
  ten_slopes.comp (show StrictMono slot from fun _ _ h ↦ Nat.succ_lt_succ h)

theorem im_sign (i : Fin 8) :
    (i.val < 4 → (p i).im < 0) ∧ (4 ≤ i.val → 0 < (p i).im) := by
  constructor
  · intro hi
    apply neg_pos.mp
    rw [← Complex.conj_im, p, ← Cyc.embed_conj]
    apply upper_of_check
    revert hi; fin_cases i <;> decide
  · intro hi
    apply upper_of_check
    revert hi; fin_cases i <;> decide

/-- One fixed set of sixteen sites. The order of switches and the initial bits
affect only the labels of the sites. -/
theorem four (e : Fin 4 × Bool ≃ Fin (2 * 4)) (v : Word 4) :
    (∀ x, antipodal e v p x ∈ orbit 5 5 radius radius 0) ∧
      StableTable (antipodal e v p) (fun i ↦ walk e v i.val) := by
  refine ⟨fun x ↦ ?_, stable_antipodal (by decide) e v right slopes⟩
  have hm (i) : p i ∈ orbit 5 5 radius radius 0 := mem_of_valid (valid i)
  unfold antipodal
  split
  · exact hm _
  · exact neg_mem (hm _)

end TDCSG.Tensor.CrossingPower.CutSynthesis.FiniteSwitch
