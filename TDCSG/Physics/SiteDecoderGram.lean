/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # A single isometry for an entire family of prescribed branch outputs -/

@[expose] public noncomputable section

open scoped InnerProductSpace lp

namespace TDCSG.Physics.SiteDecoder

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- Preserve the orthogonal residual in a separate failure summand. -/
private def withResidual (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (U : M →ₗᵢ[ℂ] L) : H →ₗᵢ[ℂ] WithLp 2 (H × L) where
  toFun y := WithLp.toLp 2 (↑(Mᗮ.orthogonalProjectionOnto y), U (M.orthogonalProjectionOnto y))
  map_add' x y := by simp only [map_add]; rfl
  map_smul' a y := by simp only [map_smul]; rfl
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      Submodule.norm_sq_eq_add_norm_sq_projection y M]
    simp [add_comm]

private theorem withResidual_apply (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (U : M →ₗᵢ[ℂ] L) (y : M) :
    withResidual M U y = WithLp.toLp 2 (0, U y) := by
  simp [withResidual]

variable [CompleteSpace H] [CompleteSpace L]

/-- Equal Gram kernels alone suffice, even when some vectors vanish or the
algebraic span is not closed. The first output summand is zero on this span. -/
theorem gram_iff_isometry {α : Type*} (f : α → H) (g : α → L) :
    (∀ i j, ⟪f i, f j⟫_ℂ = ⟪g i, g j⟫_ℂ) ↔
      ∃ D : H →ₗᵢ[ℂ] WithLp 2 (H × L), ∀ i, D (f i) = WithLp.toLp 2 (0, g i) := by
  constructor
  · intro h
    let F := Finsupp.linearCombination ℂ f
    let G := Finsupp.linearCombination ℂ g
    let M := (LinearMap.range F).topologicalClosure
    let e := F.codRestrict M (fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
    have hd : DenseRange e := by
      exact ((denseRange_inclusion_iff (subset_closure (s := Set.range F))).2 le_rfl).comp
        Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
    have hn (a : α →₀ ℂ) : ‖G a‖ = ‖e a‖ := by
      change ‖G a‖ = ‖F a‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
        norm_sq_eq_re_inner (𝕜 := ℂ)]
      simp only [F, G, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, h]
    let U := G.extendOfIsometry hd hn
    refine ⟨withResidual M U, fun i ↦ ?_⟩
    have he (a : α →₀ ℂ) : withResidual M U (F a) = WithLp.toLp 2 (0, G a) := by
      change withResidual M U (e a) = _
      rw [withResidual_apply, LinearMap.extendOfIsometry_eq]
    simpa [F, G] using he (Finsupp.single i 1)
  · rintro ⟨D, hD⟩ i j
    rw [← D.inner_map_map]
    simp [hD]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A successful binary output retains the lost bit as a syndrome. -/
def slot (b : Bool) (x : K) : WithLp 2 (K × K) :=
  WithLp.toLp 2 (if b then (0, x) else (x, 0))

/-- One decoder acting on the receiver alone, with a separate failure summand.
Its prescribed action includes both branches, even when a weight vanishes. -/
def Corrects (V : Bool → K →L[ℂ] H) (p : Bool → ℝ) : Prop :=
  ∃ D : H →ₗᵢ[ℂ] WithLp 2 (H × WithLp 2 (K × K)), ∀ b x,
    D (V b x) = WithLp.toLp 2 (0, slot b (Real.sqrt (p b) • x))

private theorem inner_scaled (x y : K) {q : ℝ} (hq : 0 ≤ q) :
    ⟪Real.sqrt q • x, Real.sqrt q • y⟫_ℂ = q * ⟪x, y⟫_ℂ := by
  rw [← Complex.coe_smul, ← Complex.coe_smul (Real.sqrt q) y, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hq]

variable [CompleteSpace K]

/-- The binary Gram criterion does not need normalization. -/
theorem corrects_iff (V : Bool → K →L[ℂ] H) (p : Bool → ℝ) (hp : ∀ b, 0 ≤ p b) :
    Corrects V p ↔ ∀ b c x y,
      ⟪V b x, V c y⟫_ℂ = if b = c then p b * ⟪x, y⟫_ℂ else 0 := by
  have h := gram_iff_isometry (fun a : Bool × K ↦ V a.1 a.2)
    (fun a ↦ slot a.1 (Real.sqrt (p a.1) • a.2))
  have hs (b c : Bool) (x y : K) :
      ⟪slot b (Real.sqrt (p b) • x), slot c (Real.sqrt (p c) • y)⟫_ℂ =
        if b = c then p b * ⟪x, y⟫_ℂ else 0 := by
    cases b <;> cases c <;> simp [slot, inner_scaled _ _ (hp _)]
  simp only [Prod.forall, hs] at h
  exact h.symm.trans ⟨fun e b c x y ↦ e b x c y, fun e b x c y ↦ e b c x y⟩

variable {ι : Type*} [DecidableEq ι]

/-- A discrete syndrome register, including the countably infinite case. -/
def CorrectsFamily (V : ι → K →L[ℂ] H) (p : ι → ℝ) : Prop :=
  ∃ D : H →ₗᵢ[ℂ] WithLp 2 (H × ℓ²(ι, K)), ∀ b x,
    D (V b x) = WithLp.toLp 2 (0, lp.single 2 b (Real.sqrt (p b) • x))

/-- Orthogonal branches admit a common decoder exactly at scalar weights. -/
theorem correctsFamily_iff (V : ι → K →L[ℂ] H) (p : ι → ℝ) (hp : ∀ b, 0 ≤ p b) :
    CorrectsFamily V p ↔ ∀ b c x y,
      ⟪V b x, V c y⟫_ℂ = if b = c then p b * ⟪x, y⟫_ℂ else 0 := by
  have h := gram_iff_isometry (fun a : ι × K ↦ V a.1 a.2)
    (fun a ↦ (lp.single 2 a.1 (Real.sqrt (p a.1) • a.2) : ℓ²(ι, K)))
  have hs (b c : ι) (x y : K) :
      ⟪lp.single 2 b (Real.sqrt (p b) • x), (lp.single 2 c (Real.sqrt (p c) • y) :
        ℓ²(ι, K))⟫_ℂ = if b = c then p b * ⟪x, y⟫_ℂ else 0 := by
    rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
    by_cases hbc : b = c
    · subst c
      simp [inner_scaled _ _ (hp b)]
    · simp [hbc]
  simp only [Prod.forall, hs] at h
  exact h.symm.trans ⟨fun e b c x y ↦ e b x c y, fun e b x c y ↦ e b c x y⟩

end TDCSG.Physics.SiteDecoder
