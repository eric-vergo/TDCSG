/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.RandomTwistWords

/-!
# Discounted first passage for random words

For the first target hit capped by a finite deadline, the discounted terminal
mean minus the starting value equals the discounted occupation of
`d(P-I)F-(1-d)F` before stopping, where `d` is the discount.
For a constant test this becomes the geometric-sum identity. An
asymptotically vanishing error in the resulting normalized relation forces
the mean-one exponential Laplace transform.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TDCSG.Smoothing.RandomTwist

variable {E : Type*} {p d : ℝ} {a b : E → E}

/-- Mean of the terminal test times the discount to the first hit or deadline. -/
noncomputable def discountedMean (p d : ℝ) (a b : E → E) (s : Set E) (F : E → ℝ) :
    ℕ → E → ℝ
  | 0 => F
  | n + 1 => fun x ↦ by
      classical
      exact if x ∈ s then F x else d * average p a b (discountedMean p d a b s F n) x

/-- Mean of the discounted test sum strictly before the first hit or deadline. -/
noncomputable def discountedOccupation (p d : ℝ) (a b : E → E) (s : Set E) (G : E → ℝ) :
    ℕ → E → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun x ↦ by
      classical
      exact if x ∈ s then 0 else G x + d * average p a b
        (discountedOccupation p d a b s G n) x

/-- A discounted stopping identity for a finite word and a retained deadline. -/
theorem discountedMean_sub_eq_occupation (s : Set E) (F : E → ℝ) (n : ℕ) (x : E) :
    discountedMean p d a b s F n x - F x =
      discountedOccupation p d a b s
        (fun y ↦ d * drift p a b F y - (1 - d) * F y) n x := by
  classical
  induction n generalizing x with
  | zero => simp [discountedMean, discountedOccupation]
  | succ n ih =>
    by_cases hx : x ∈ s
    · simp [discountedMean, discountedOccupation, hx]
    · simp only [discountedMean, discountedOccupation, hx, ite_false, average, drift]
      simp only [drift, average] at ih
      linear_combination d * p * ih (a x) + d * (1 - p) * ih (b x)

theorem discountedOccupation_add (s : Set E) (G H : E → ℝ) (n : ℕ) (x : E) :
    discountedOccupation p d a b s (G + H) n x =
      discountedOccupation p d a b s G n x + discountedOccupation p d a b s H n x := by
  classical
  induction n generalizing x with
  | zero => simp [discountedOccupation]
  | succ n ih =>
    by_cases hx : x ∈ s
    · simp [discountedOccupation, hx]
    · simp only [discountedOccupation, hx, ite_false, average, ih, Pi.add_apply]
      ring

theorem discountedOccupation_mul (s : Set E) (G : E → ℝ) (c : ℝ) (n : ℕ) (x : E) :
    discountedOccupation p d a b s (fun y ↦ c * G y) n x =
      c * discountedOccupation p d a b s G n x := by
  classical
  induction n generalizing x with
  | zero => simp [discountedOccupation]
  | succ n ih =>
    by_cases hx : x ∈ s
    · simp [discountedOccupation, hx]
    · simp only [discountedOccupation, hx, ite_false, average, ih]
      ring

/-- The discounted waiting time for the capped first hit, without dividing
by the discount loss. This identity also applies at discount one. -/
theorem one_sub_discountedMean_one (s : Set E) (n : ℕ) (x : E) :
    1 - discountedMean p d a b s (fun _ ↦ 1) n x =
      (1 - d) * discountedOccupation p d a b s (fun _ ↦ 1) n x := by
  have h := discountedMean_sub_eq_occupation (p := p) (d := d) (a := a) (b := b)
    s (fun _ ↦ 1) n x
  simp only [drift, average, mul_one, add_sub_cancel, sub_self, mul_zero, zero_sub] at h
  have hmul := discountedOccupation_mul (p := p) (d := d) (a := a) (b := b)
    s (fun _ ↦ 1) (-(1 - d)) n x
  simp only [mul_one] at hmul
  rw [hmul] at h
  linarith

/-- A normalized discounted relation forces the exponential Laplace transform.
The error can absorb both the terminal test normalization and drift replacement. -/
theorem tendsto_laplace_of_passage_residual {ι : Type*} {l : Filter ι} {s : ℝ}
    {laplace rate : ι → ℝ} (hs : 0 < s) (hrate : Tendsto rate l (𝓝 s))
    (herror : Tendsto (fun i ↦ (rate i + 1) * laplace i - 1) l (𝓝 0)) :
    Tendsto laplace l (𝓝 (1 / (1 + s))) := by
  have hn : Tendsto (fun i ↦ rate i + 1) l (𝓝 (s + 1)) := hrate.add tendsto_const_nhds
  have hpos : 0 < s + 1 := by linarith
  have ht := (herror.add (tendsto_const_nhds (x := (1 : ℝ)))).div hn hpos.ne'
  rw [zero_add, add_comm s] at ht
  refine ht.congr' ?_
  filter_upwards [hn.eventually (lt_mem_nhds hpos)] with i hi
  change 0 < rate i + 1 at hi
  change ((rate i + 1) * laplace i - 1 + 1) / (rate i + 1) = laplace i
  field_simp
  ring

/-- The residual separates the starting value, the error in replacing the
discounted drift by the reciprocal clock, the pre-hit occupation of the
test, and its terminal normalization error. The test is in units of its
expected terminal scale. -/
theorem discountedPassage_residual (s : Set E) (F : E → ℝ) {T : ℝ} (hT : T ≠ 0)
    (n : ℕ) (x : E) :
    (T * (1 - d) + 1) * discountedMean p d a b s (fun _ ↦ 1) n x - 1 =
      T * (1 - d) * (F x +
        discountedOccupation p d a b s (fun y ↦ d * drift p a b F y - T⁻¹) n x -
        (1 - d) * discountedOccupation p d a b s F n x -
        (discountedMean p d a b s F n x - discountedMean p d a b s (fun _ ↦ 1) n x)) := by
  have h := discountedMean_sub_eq_occupation (p := p) (d := d) (a := a) (b := b) s F n x
  have hsplit : (fun y ↦ d * drift p a b F y - (1 - d) * F y) =
      (fun y ↦ d * drift p a b F y - T⁻¹) +
        ((fun _ ↦ T⁻¹ * (1 : ℝ)) + fun y ↦ (-(1 - d)) * F y) := by
    ext y
    simp only [Pi.add_apply]
    ring
  rw [hsplit, discountedOccupation_add, discountedOccupation_add,
    discountedOccupation_mul s (fun _ ↦ 1), discountedOccupation_mul s F] at h
  have hg := one_sub_discountedMean_one (p := p) (d := d) (a := a) (b := b) s n x
  have hi : T * T⁻¹ = 1 := mul_inv_cancel₀ hT
  linear_combination T * (1 - d) * h - hg +
    (1 - d) * discountedOccupation p d a b s (fun _ ↦ 1) n x * hi

/-- Finite capped-word passage limits from the four errors in the discounted identity.
The cutoff may vary with the index. The drift and occupation hypotheses only
test states strictly before the first hit or the deadline. -/
theorem tendsto_discountedMean_one_of_passage {ι : Type*} {l : Filter ι} {s : ℝ}
    {target : ι → Set E} {F : ι → E → ℝ} {T discount : ι → ℝ} {deadline : ι → ℕ}
    (x : E) (hs : 0 < s) (hT : ∀ᶠ i in l, T i ≠ 0)
    (hrate : Tendsto (fun i ↦ T i * (1 - discount i)) l (𝓝 s))
    (hstart : Tendsto (fun i ↦ F i x) l (𝓝 0))
    (hdrift : Tendsto (fun i ↦ discountedOccupation p (discount i) a b (target i)
      (fun y ↦ discount i * drift p a b (F i) y - (T i)⁻¹) (deadline i) x) l (𝓝 0))
    (hoccupation : Tendsto (fun i ↦ (1 - discount i) *
      discountedOccupation p (discount i) a b (target i) (F i) (deadline i) x) l (𝓝 0))
    (hterminal : Tendsto (fun i ↦
      discountedMean p (discount i) a b (target i) (F i) (deadline i) x -
      discountedMean p (discount i) a b (target i) (fun _ ↦ 1) (deadline i) x) l (𝓝 0)) :
    Tendsto (fun i ↦ discountedMean p (discount i) a b (target i) (fun _ ↦ 1)
      (deadline i) x) l (𝓝 (1 / (1 + s))) := by
  apply tendsto_laplace_of_passage_residual hs hrate
  have herr := hrate.mul (((hstart.add hdrift).sub hoccupation).sub hterminal)
  simp only [add_zero, sub_zero, mul_zero] at herr
  refine herr.congr' ?_
  filter_upwards [hT] with i hi
  exact (discountedPassage_residual (target i) (F i) hi (deadline i) x).symm

end TDCSG.Smoothing.RandomTwist
