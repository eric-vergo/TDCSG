/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SquareLift

/-!
# Positive spin words on the smooth three-site orbit

A letter is a center, with both orientations positive. Lists are chronological.
The phase at a center is retained even when the entire position action is trivial.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.TriangleMemory

open TDCSG.Smoothing FourierOrbit

abbrev Site := Fin 3
abbrev Word := List Bool
abbrev Config (k : ℕ) := Fin k → Site
abbrev Counts := Site → ℕ

/-- The actual orbit, with the first site at the right center. -/
def point := (triangleAtCenter false).vertex

/-- Both generators have positive orientation. -/
def step := SquareLift.step 2 (1 / endpointLogOdds) 3 true true

/-- Half-angle at the isolated center. -/
def z := (step (point 0, 1) true).2

/-- Common half-angle of the rotating triangle. -/
def u := phase (1 / 3 / 2)

@[simp] theorem norm_z : ‖z‖ = 1 := by simp [z, step, SquareLift.step]

@[simp] theorem norm_u : ‖u‖ = 1 := by simp [u]

theorem z_ne : z ≠ 0 := norm_ne_zero_iff.mp (by simp)

theorem z_pow_injective : Function.Injective (fun n : ℕ ↦ z ^ n) := by
  have h (a b : ℕ) (hab : a < b) (he : z ^ a = z ^ b) : False := by
    apply SquareLift.center_infinite (b - a) (by omega)
    change z ^ (b - a) = 1
    apply mul_left_cancel₀ (pow_ne_zero a z_ne)
    rw [← pow_add, Nat.add_sub_of_le hab.le, mul_one, he]
  intro a b he
  rcases lt_trichotomy a b with ha | ha | ha
  · exact (h a b ha he).elim
  · exact ha
  · exact (h b a ha he.symm).elim

private theorem distance (s : Bool) (i : Site) :
    ‖point i - Chart.center s‖ ^ 2 = if s then (if i = 0 then 0 else 3) else 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  cases s <;> fin_cases i <;>
    norm_num [point, Chart.vertex, Chart.point, triangleAtCenter, Chart.weight, Chart.center,
      Complex.sq_norm, Complex.normSq_apply] <;> ring_nf <;> rw [hs] <;> ring

private theorem left_turn (i : Site) :
    turns 2 (1 / endpointLogOdds) 3 true ‖point i - Chart.center false‖ = 1 / 3 := by
  have hh : 1 / endpointLogOdds ≠ 0 := one_div_ne_zero endpointLogOdds_pos.ne'
  rw [turns, distance, ite_eq_right Bool.false_ne_true, (activation_logistic_eq_one_iff hh).mpr
    (by rw [div_mul_cancel₀ _ endpointLogOdds_pos.ne']; norm_num)]
  norm_num

private theorem right_turn (i : Site) (hi : i ≠ 0) :
    turns 2 (1 / endpointLogOdds) 3 true ‖point i - Chart.center true‖ = 0 := by
  have hh : 1 / endpointLogOdds ≠ 0 := one_div_ne_zero endpointLogOdds_pos.ne'
  rw [turns, distance, ite_eq_left (rfl : true = true), ite_eq_left (rfl : true = true),
    ite_eq_right hi,
    (activation_logistic_eq_zero_iff hh).mpr
    (by rw [div_mul_cancel₀ _ endpointLogOdds_pos.ne']; norm_num)]
  simp

private theorem third : phase (1 / 3) = point 1 := by
  have hp : 2 * Real.pi * (1 / 3) = Real.pi - Real.pi / 3 := by ring
  have hr (t : ℝ) : (phase t).re = Real.cos (2 * Real.pi * t) := by
    simp [phase, Circle.coe_exp, Complex.exp_re]
  have hi (t : ℝ) : (phase t).im = Real.sin (2 * Real.pi * t) := by
    simp [phase, Circle.coe_exp, Complex.exp_im]
  apply Complex.ext <;>
    norm_num [hr, hi, hp,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
      point, Chart.vertex, Chart.point, triangleAtCenter, Chart.weight]
  ring

theorem step_left (i : Site) (v : ℂ) : step (point i, v) false = (point (i + 1), u * v) := by
  simp only [step, SquareLift.step, Bool.false_eq_true, ↓reduceIte, twist, left_turn, third, u]
  congr 1
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> apply Complex.ext <;>
    norm_num [point, Chart.vertex, Chart.point, triangleAtCenter, Chart.weight, Chart.center] <;>
      ring_nf <;> rw [hs] <;> ring

theorem step_right (i : Site) (v : ℂ) :
    step (point i, v) true = (point i, (if i = 0 then z else 1) * v) := by
  by_cases hi : i = 0
  · subst i
    simp [step, SquareLift.step, z, point, SquareLift.triangle_center, Chart.center, twist]
  · simp only [step, SquareLift.step, twist, ↓reduceIte, right_turn i hi]
    simp [hi]

/-- The cyclic position shift of a positive word. -/
def shift : Word → Site
  | [] => 0
  | false :: w => 1 + shift w
  | true :: w => shift w

/-- Single-site coefficient before taking tensor powers. -/
def amp : Word → Site → ℂ
  | [], _ => 1
  | false :: w, i => u * amp w (i + 1)
  | true :: w, i => (if i = 0 then z else 1) * amp w i

theorem physical (w : Word) (i : Site) (v : ℂ) :
    w.foldl step (point i, v) = (point (i + shift w), amp w i * v) := by
  induction w generalizing i v with
  | nil => simp [amp, shift]
  | cons b w ih =>
    cases b <;> simp [step_left, step_right, ih, amp, shift, add_assoc, mul_left_comm, mul_assoc]

@[simp] theorem norm_amp (w : Word) (i : Site) : ‖amp w i‖ = 1 := by
  induction w generalizing i with
  | nil => simp [amp]
  | cons b w ih => cases b <;> simp [amp, ih, apply_ite Norm.norm]

variable {k : ℕ}

/-- Shift every letter, without permuting the slots. -/
def rot (s : Site) (x : Config k) : Config k := fun j ↦ x j + s

@[simp] theorem rot_zero (x : Config k) : rot 0 x = x := by ext; simp [rot]

theorem rot_rot (s t : Site) (x : Config k) : rot s (rot t x) = rot (t + s) x := by
  ext; simp [rot, add_assoc]

/-- Index counts by the shift which brings a letter to the center. -/
def occ (x : Config k) (s : Site) : ℕ := (Finset.univ.filter fun i ↦ -x i = s).card

theorem occ_sum (x : Config k) : ∑ s, occ x s = k := by
  have h := Finset.card_eq_sum_card_fiberwise
    (show Set.MapsTo (fun i ↦ -x i) ↑(Finset.univ : Finset (Fin k))
      ↑(Finset.univ : Finset Site) from fun _ _ ↦ Finset.mem_univ _)
  simpa [occ] using h.symm

theorem occ_rot (s : Site) (x : Config k) : occ (rot s x) = fun t ↦ occ x (s + t) := by
  funext t
  simp only [occ, rot, show ∀ a b c : Site, -(a + b) = c ↔ -a = b + c by decide]

/-- The common word's coefficient on a basis string. -/
def coeff (w : Word) (x : Config k) := ∏ j, amp w (x j)

@[simp] theorem norm_coeff (w : Word) (x : Config k) : ‖coeff w x‖ = 1 := by
  simp [coeff, norm_prod]

@[simp] theorem coeff_nil (x : Config k) : coeff [] x = 1 := by simp [coeff, amp]

theorem coeff_left (w : Word) (x : Config k) :
    coeff (false :: w) x = u ^ k * coeff w (rot 1 x) := by
  simp [coeff, amp, Finset.prod_mul_distrib, rot]

theorem coeff_right (w : Word) (x : Config k) :
    coeff (true :: w) x = z ^ occ x 0 * coeff w x := by
  simp only [coeff, amp, Finset.prod_mul_distrib, ← Finset.prod_filter]
  simp [occ]

theorem coeff_eq (w : Word) {x y : Config k} (h : occ x = occ y) : coeff w x = coeff w y := by
  induction w generalizing x y with
  | nil => simp
  | cons b w ih =>
    cases b
    · rw [coeff_left, coeff_left, ih (y := rot 1 y) (by simp [occ_rot, h])]
    · rw [coeff_right, coeff_right, h, ih h]

end TDCSG.Physics.TriangleMemory
