/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.StableStrideRank

/-!
# Classification of the competing complex extensions

The only freedom is to discard additional character lines. A line must
survive a product exactly when it survives each factor.
-/

@[expose] public section

noncomputable section

open Module

namespace TDCSG.Continuation.StableStride

variable {R : Type*} [CommRing R] [Finite R] {B : R →* End ℂ (Space R)}

/-- An admissible prescription of which lines to keep. -/
structure Selection (R : Type*) [CommRing R] [Finite R] where
  /-- The retained lines at each stride. -/
  keeps : MulChar R ℂ → R → Prop
  /-- No unit loses a line. -/
  unit : ∀ χ (u : Rˣ), keeps χ ↑u
  /-- Each product retains the intersection. -/
  mul : ∀ χ n m, keeps χ (n * m) ↔ keeps χ n ∧ keeps χ m
  /-- Restriction to the stable image must determine the phase. -/
  survives : ∀ χ n, keeps χ n → Survives χ n

/-- Extract a prescription from any extension. -/
def Extends.selection (h : Extends B) : Selection R where
  keeps χ n := h.eigen χ n ≠ 0
  unit χ u := by rw [h.eigen_unit]; simpa using (χ.toUnitHom u).ne_zero
  mul χ n m := by rw [map_mul, mul_ne_zero_iff]
  survives := h.survives

namespace Selection

variable (s : Selection R)

open scoped Classical in
/-- The only possible coefficient for a given prescription. -/
def value (χ : MulChar R ℂ) (n : R) := if s.keeps χ n then coefficient χ n else 0

theorem value_unit (χ : MulChar R ℂ) (u : Rˣ) : s.value χ ↑u = χ ↑u := by
  rw [value, ite_eq_left (s.unit χ u), coefficient_unit]

theorem value_mul (χ : MulChar R ℂ) (n m : R) :
    s.value χ (n * m) = s.value χ n * s.value χ m := by
  by_cases h : s.keeps χ n <;> by_cases k : s.keeps χ m <;>
    simp [value, s.mul, h, k, coefficient_mul]

theorem value_ne_zero (χ : MulChar R ℂ) (n : R) : s.value χ n ≠ 0 ↔ s.keeps χ n := by
  by_cases h : s.keeps χ n
  · have hu : χ ↑(lift n) ≠ 0 := by simpa using (χ.toUnitHom (lift n)).ne_zero
    simp [value, h, coefficient, s.survives _ _ h, hu]
  simp [value, h]

/-- Synthesize an operator from the prescribed diagonal entries. -/
def operator (n : R) : End ℂ (Space R) :=
  (Basis.mk (wave_independent R) (span_wave R).ge).constr ℂ (fun χ ↦ s.value χ n • wave χ)

theorem operator_wave (χ : MulChar R ℂ) (n : R) :
    s.operator n (wave χ) = s.value χ n • wave χ := by
  let b := Basis.mk (wave_independent R) (span_wave R).ge
  exact (congrArg (s.operator n) (Basis.mk_apply _ _ χ).symm).trans
    (b.constr_basis ℂ (fun ψ ↦ s.value ψ n • wave ψ) χ)

/-- Realization of every prescription. -/
def representation : R →* End ℂ (Space R) where
  toFun := s.operator
  map_one' := by
    apply LinearMap.ext_on_range (span_wave R)
    intro χ
    rw [operator_wave, ← Units.val_one (α := R), value_unit, Units.val_one, map_one, one_smul]
    rfl
  map_mul' n m := by
    apply LinearMap.ext_on_range (span_wave R)
    intro χ
    rw [operator_wave, mul_apply_eq_comp, operator_wave, map_smul, operator_wave, smul_smul,
      value_mul, mul_comm (s.value χ m)]

theorem extends_units : Extends s.representation := by
  intro u
  apply LinearMap.ext_on_range (span_wave R)
  intro χ
  change s.operator ↑u (wave χ) = _
  rw [operator_wave, value_unit, translate_wave]

/-- Every prescription determines exactly one extension, even when it
discards the constant line. -/
theorem unique :
    ∃! B : R →* End ℂ (Space R), Extends B ∧
      ∀ χ n, B n (wave χ) 1 ≠ 0 ↔ s.keeps χ n := by
  refine ⟨s.representation, ⟨s.extends_units, ?_⟩, ?_⟩
  · intro χ n
    change s.operator n (wave χ) 1 ≠ 0 ↔ _
    rw [operator_wave, Pi.smul_apply]
    simpa [wave] using s.value_ne_zero χ n
  rintro B ⟨h, he⟩
  apply MonoidHom.ext
  intro n
  apply LinearMap.ext_on_range (span_wave R)
  intro χ
  change B n (wave χ) = s.operator n (wave χ)
  rw [operator_wave, h.diagonal]
  by_cases hk : s.keeps χ n
  · have hv : h.eigen χ n = coefficient χ n := h.eigen_eq χ n ((he χ n).mpr hk)
    rw [value, ite_eq_left hk, ← hv]
    rfl
  have hz := not_ne_iff.mp (mt (he χ n).mp hk)
  rw [value, ite_eq_right hk, hz]

end Selection

end TDCSG.Continuation.StableStride
