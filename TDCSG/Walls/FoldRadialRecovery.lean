/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.FoldRadial

/-!
# Coherent recovery on the radial orbit labels

Relabel the surviving pair of the three-register code by the actual orbit of
its radial representative.

Targets:

* `orbitAmplitude_eq`: the bulk amplitude in the addressed chart, indexed by the orbit
  label of the folded coordinate, is the original placed amplitude under reindexing.
* `recover_orbit`: tracing out the address and decoding the coherently retained orbit
  matrix recovers `x b * conj (y c)` for all logical inputs `x`, `y` and symbols `b`, `c`.
* `orbitDensity_diag`: the probability of the label for row `(j,i)` is `‖x j‖² / 5`.
-/

@[expose] public section

open TDCSG.Physics.Code TDCSG.Five.Label
open scoped ComplexConjugate

namespace TDCSG.Five.FoldCode.Radial

noncomputable section

open scoped Classical

/-- Extend the code amplitudes by zero outside the 125 addressed bulk points. -/
def physicalState (x : Symbol → ℂ) : ℂ → ℂ := Function.extend point (state x) 0

theorem physicalState_point (x : Symbol → ℂ) (t : Triple) :
    physicalState x (point t) = state x t :=
  point_injective.extend_apply _ _ _

/-- Use the selected radial representative of each orbit in the addressed chart. -/
def orbitAmplitude (r : ℝ) (x : Symbol → ℂ) (a : Symbol) (o : OrbitLabels r) : ℂ :=
  physicalState x (unfoldChart (addressLabel a) (folded ((orbitEquiv r).symm o)))

theorem orbitAmplitude_eq (r : ℝ) (x : Symbol → ℂ) (a : Symbol) (s : Pair) :
    orbitAmplitude r x a (orbitEquiv r s) = placed .address x a s := by
  rw [orbitAmplitude, Equiv.symm_apply_apply, unfold_folded, physicalState_point]
  rfl

/-- Relabelling the surviving basis preserves the complex overlap. -/
theorem overlap_orbitAmplitude (r : ℝ) (x y : Symbol → ℂ) (a b : Symbol) :
    overlap (orbitAmplitude r x a) (orbitAmplitude r y b) =
      overlap (placed .address x a) (placed .address y b) := by
  unfold overlap
  rw [← (orbitEquiv r).sum_comp (fun o ↦ conj (orbitAmplitude r x a o) * orbitAmplitude r y b o)]
  simp only [orbitAmplitude_eq]

/-- Trace out the address while retaining the matrix on the orbit-label basis. -/
def orbitDensity (r : ℝ) (x y : Symbol → ℂ) : OrbitLabels r → OrbitLabels r → ℂ :=
  Patch.Correctable.erase (orbitAmplitude r x) (orbitAmplitude r y)

theorem orbitDensity_eq (r : ℝ) (x y : Symbol → ℂ) (s t : Pair) :
    orbitDensity r x y (orbitEquiv r s) (orbitEquiv r t) =
      Patch.Correctable.erase (placed .address x) (placed .address y) s t := by
  simp only [orbitDensity, Patch.Correctable.erase, orbitAmplitude_eq]

/-- Pull back the retained matrix along the bijective change of basis labels and decode. -/
def decodeOrbit (r : ℝ) (ρ : OrbitLabels r → OrbitLabels r → ℂ) : Symbol → Symbol → ℂ :=
  (correctable .address).decode 0 (fun s t ↦ ρ (orbitEquiv r s) (orbitEquiv r t))

/-- Known address erasure preserves every logical matrix element under coherent decoding. -/
theorem recover_orbit (r : ℝ) (x y : Symbol → ℂ) (b c : Symbol) :
    decodeOrbit r (orbitDensity r x y) b c = x b * conj (y c) := by
  simp only [decodeOrbit, orbitDensity_eq]
  exact recover .address x y b c

private theorem placed_address_eq_zero (x : Symbol → ℂ) {a j i : Symbol} (ha : a ≠ i) :
    placed .address x a ((patch .address).kept (j, i)) = 0 := by
  apply state_off_rows
  rintro ⟨p, hp⟩
  change row p = (a, (patch .address).kept (j, i)) at hp
  have h := congrArg (fun t : Triple ↦ t.2) hp
  obtain rfl := (kept_bijective .address).1 h
  exact ha ((congrArg Prod.fst hp).symm)

/-- A classical measurement of the orbit label gives a logical population divided by five. -/
theorem orbitDensity_diag (r : ℝ) (x : Symbol → ℂ) (j i : Symbol) :
    let o := orbitEquiv r ((patch .address).kept (j, i))
    (orbitDensity r x x o o).re = ‖x j‖ ^ 2 / 5 := by
  dsimp only
  rw [orbitDensity_eq, Patch.Correctable.erase, Finset.sum_eq_single i]
  · have h : placed .address x i ((patch .address).kept (j, i)) = x j / Real.sqrt 5 :=
      state_row x j i
    rw [h, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, norm_div,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by norm_num)]
  · intro a _ ha
    rw [placed_address_eq_zero x ha, zero_mul]
  · simp

end

end TDCSG.Five.FoldCode.Radial

end
