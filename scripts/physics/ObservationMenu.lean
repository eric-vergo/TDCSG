/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Public controls for finite occupation measurements -/

set_option autoImplicit false

noncomputable section

open Set InnerProductSpace
open TDCSG.Five TDCSG.Five.Label TDCSG.CriticalRadius TDCSG.Walls.OrbitRow
open TDCSG.Physics.DiffuseWindow TDCSG.Physics.ObservationMenu
open scoped InnerProductSpace ComplexOrder

namespace TDCSG.Physics.ObservationMenuChecks

abbrev Q := K Bool

def e (b : Bool) : Q := EuclideanSpace.basisFun Bool ℂ b

/-- A fair choice of a computational or phase basis, with one unused outcome. -/
def test : Fin 5 → Q →L[ℂ] Q :=
  ![(1 / 2 : ℂ) • rankOne ℂ (e false) (e false),
    (1 / 2 : ℂ) • rankOne ℂ (e true) (e true),
    (1 / 4 : ℂ) • rankOne ℂ (e false + Complex.I • e true) (e false + Complex.I • e true),
    (1 / 4 : ℂ) • rankOne ℂ (e false - Complex.I • e true) (e false - Complex.I • e true), 0]

theorem test_isPOVM : IsPOVM test := by
  constructor
  · have h₂ : (0 : ℂ) ≤ 1 / 2 := by simp
    have h₄ : (0 : ℂ) ≤ 1 / 4 := by simp
    intro a
    fin_cases a
    · exact (isPositive_rankOne_self _).smul_of_nonneg h₂
    · exact (isPositive_rankOne_self _).smul_of_nonneg h₂
    · exact (isPositive_rankOne_self _).smul_of_nonneg h₄
    · exact (isPositive_rankOne_self _).smul_of_nonneg h₄
    · exact ContinuousLinearMap.isPositive_zero
  · refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun b ↦ ?_
    cases b <;> simp [test, Fin.sum_univ_five, PiLp.inner_apply, e,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, RCLike.inner_apply] <;> ring_nf
    simp [Complex.I_sq]
    ring

theorem nonprojective : test 0 * test 0 ≠ test 0 := by
  intro h
  have he := congrArg (fun T : Q →L[ℂ] Q ↦ T (e false) false) h
  norm_num [mul_apply_eq_comp, test, PiLp.inner_apply, Fintype.sum_bool, e,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, RCLike.inner_apply] at he

theorem phase : ⟪e false, test 2 (e true)⟫_ℂ = -Complex.I / 4 := by
  simp [test, PiLp.inner_apply, e, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, RCLike.inner_apply]
  ring

theorem noncommuting : test 0 * test 2 ≠ test 2 * test 0 := by
  intro h
  have he := congrArg (fun T : Q →L[ℂ] Q ↦ T (e true) false) h
  simp [mul_apply_eq_comp, test, PiLp.inner_apply, e,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, RCLike.inner_apply] at he

/-- The same qubit encoding works even when a new erasure is specified. -/
theorem private_qubit :
    ∃ r : Fin 5 × Bool → ℝ, ∃ C : Code r, ∃ U : Q →ₗᵢ[ℂ] K (Fin 5 × Bool),
      Private r (C.encoder.comp U) ∧ ∀ E : Set ℂ, ¬ RelativelyDense E →
        Measures r E (C.encoder.comp U) test := by
  obtain ⟨r, hr, h⟩ := exists_radii (Fin 5 × Bool)
  obtain ⟨C⟩ := exists_code r hr h
  exact ⟨r, C, realize C test_isPOVM⟩

/-- With any erased closed ball the surviving readout attains the imaginary
off-diagonal entry, the whole effect family and the unused outcome. -/
theorem private_phase (H : ℝ) :
    ∃ r : Fin 5 × Bool → ℝ, ∃ V : Q →ₗᵢ[ℂ] Space (Fin 5 × Bool), Private r V ∧
      ∃ n : ℕ, ∃ z : Fin n → Label, (∀ j, weight (z j) = 0 ∧ H < ‖internal (z j)‖) ∧
        ∃ d : (Fin n → Bool) → Fin 5,
          (∀ a v w, response r z (d ⁻¹' {a}) (V v) (V w) = ⟪v, test a w⟫_ℂ) ∧
          response r z (d ⁻¹' {2}) (V (e false)) (V (e true)) = -Complex.I / 4 ∧
          ∀ v w, response r z (d ⁻¹' {4}) (V v) (V w) = 0 := by
  obtain ⟨r, C, U, hp, h⟩ := private_qubit
  obtain ⟨n, z, hz, d, hd⟩ := h _
    (not_relativelyDense_of_bounded (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := H)))
  refine ⟨r, C.encoder.comp U, hp, n, z, fun j ↦ ⟨(hz j).1, by simpa using (hz j).2⟩,
    d, hd, (hd _ _ _).trans phase, fun v w ↦ ?_⟩
  rw [hd, show test 4 = 0 by rfl]
  simp

/-- A finite flag for the two-radius code needs no sector data. -/
theorem finite_flag {r : Bool → ℝ} (C : Code r) (H : ℝ) :
    ∃ n : ℕ, ∃ z : Fin n → Label, (∀ j, weight (z j) = 0 ∧ H < ‖internal (z j)‖) ∧
      ∃ d : (Fin n → Bool) → Bool, ∀ v w : Q,
        response r z (d ⁻¹' {true}) (C.encoder v) (C.encoder w) = ⟪v true, w true⟫_ℂ := by
  obtain ⟨n, z, hz, d, _, hd⟩ := outside_ball (κ := Bool) C H
  refine ⟨n, z, hz, d, fun v w ↦ ?_⟩
  simpa using hd LinearIsometry.id {true} v w

theorem single_site_fails {r : Bool → ℝ} (C : Code r) (z : ℂ) :
    ¬ ∀ v w : Q, ⟪C.encoder v, site r z (C.encoder w)⟫_ℂ = ⟪v true, w true⟫_ℂ := by
  intro h
  have h₀ := h (e false) (e false)
  have h₁ := h (e true) (e true)
  simp [C.compress, e, EuclideanSpace.basisFun_apply] at h₀ h₁
  simp [h₀] at h₁

/-- Erasing the full left half-plane still allows one menu for every qubit
measurement with five outcomes, varying the input isometry. -/
theorem uniform_half_plane :
    ∃ r : Fin 5 × Bool → ℝ, ∃ C : Code r,
      ∃ n : ℕ, ∃ z : Fin n → Label, (∀ j, weight (z j) = 0 ∧ 0 < (internal (z j)).re) ∧
      ∃ d : (Fin n → Bool) → Fin 5, ∀ M : Fin 5 → Q →L[ℂ] Q, IsPOVM M →
        ∃ V : Q →ₗᵢ[ℂ] Space (Fin 5 × Bool), Private r V ∧
          (∃ U : Q →ₗᵢ[ℂ] K (Fin 5 × Bool), V = C.encoder.comp U) ∧
          ∀ a v w, response r z (d ⁻¹' {a}) (V v) (V w) = ⟪v, M a w⟫_ℂ := by
  have hE : ¬ RelativelyDense {z | z.re ≤ 0} := by
    rintro ⟨B, _, h⟩
    obtain ⟨z, hz, hd⟩ := h ((B + 1 : ℝ) : ℂ)
    have hle := (Complex.re_le_norm _).trans hd
    rw [Complex.sub_re, Complex.ofReal_re] at hle
    exact (show z.re ≤ 0 from hz).not_gt (by linarith)
  obtain ⟨r, hr, h⟩ := exists_radii (Fin 5 × Bool)
  obtain ⟨C, hm⟩ := universal r hr h
  obtain ⟨n, z, hz, d, hd⟩ := hm _ hE
  exact ⟨r, C, n, z, fun j ↦ ⟨(hz j).1, lt_of_not_ge (hz j).2⟩, d, fun M hM ↦
    ⟨C.encoder.comp hM.isometry, (hd M hM).1, ⟨_, rfl⟩, (hd M hM).2⟩⟩

/-- A deterministic grouping, including any choice of marginal, preserves
the encoder and is itself a normalized measurement. -/
theorem grouped {r : Fin 5 × Bool → ℝ} {V : Q →ₗᵢ[ℂ] Space (Fin 5 × Bool)} {E : Set ℂ}
    (h : Measures r E V test) (g : Fin 5 → Bool) :
    let M := fun b ↦ ∑ a, if g a = b then test a else 0
    Measures r E V M ∧ IsPOVM M :=
  ⟨h.postprocess g, (h.postprocess g).isPOVM⟩

#print axioms test_isPOVM
#print axioms nonprojective
#print axioms phase
#print axioms noncommuting
#print axioms private_qubit
#print axioms private_phase
#print axioms finite_flag
#print axioms single_site_fails
#print axioms uniform_half_plane
#print axioms grouped

end TDCSG.Physics.ObservationMenuChecks
