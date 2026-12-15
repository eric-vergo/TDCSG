/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.DiffuseWindow
public import TDCSG.Physics.SiteDecoderBit

/-! # Separate recovery and joint leakage in the diffuse window model -/

@[expose] public noncomputable section

open scoped InnerProductSpace lp
open TDCSG.Physics.DiffuseWindow

namespace TDCSG.Physics.SiteDecoder

variable {ι : Type} [Fintype ι] {r : ι → ℝ}

/-- Each physical site separately has a decoder on the full receiver space. -/
theorem corrects_site (C : Code r) (z : ℂ) :
    Corrects (bit C.encoder (site r z)) (law (C.profile z)) :=
  (corrects_bit_iff C.encoder (site_selfAdjoint r z) (site_idem r z)
    (C.profile_mem z)).mpr (C.compress z)

/-- Orthogonal projection onto the sector with radius `r i`. -/
def sector (i : ι) : Space ι →L[ℂ] Space ι :=
  (ContinuousLinearMap.adjoint (PiLp.proj 2 _ i)).comp (PiLp.proj 2 _ i)

theorem inner_sector (i : ι) (x y : Space ι) :
    ⟪x, sector i y⟫_ℂ = ⟪x i, y i⟫_ℂ := by
  simp only [sector, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    PiLp.proj_apply]

theorem sector_apply [DecidableEq ι] (i : ι) (x : Space ι) :
    sector i x = PiLp.single 2 i (x i) := by
  apply ext_inner_left ℂ
  intro y
  rw [inner_sector, PiLp.inner_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [PiLp.single_eq_same]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne _ hj, inner_zero_right]

theorem sector_selfAdjoint (i : ι) : IsSelfAdjoint (sector i) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪sector i x, y⟫_ℂ = ⟪x, sector i y⟫_ℂ
  rw [inner_sector, ← inner_conj_symm, inner_sector, inner_conj_symm]

theorem sector_idem (i : ι) : sector i * sector i = sector i := by
  classical
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp [mul_apply_eq_comp, sector_apply]

theorem sector_inner (i : ι) (x y : Space ι) :
    ⟪sector i x, sector i y⟫_ℂ = ⟪x i, y i⟫_ℂ := by
  rw [projection_inner (sector_selfAdjoint i) (sector_idem i), inner_sector]

theorem sector_site (r : ι → ℝ) (i : ι) (z : ℂ) :
    sector i * site r z = site r z * sector i := by
  classical
  refine ContinuousLinearMap.ext fun x ↦ PiLp.ext fun j ↦ ?_
  simp only [mul_apply_eq_comp, sector_apply]
  change _ = cut (r j) z ((PiLp.single 2 i (x i) : Space ι) j)
  by_cases h : j = i
  · subst j
    rw [PiLp.single_eq_same, PiLp.single_eq_same]
    rfl
  rw [PiLp.single_eq_of_ne _ h, PiLp.single_eq_of_ne _ h]
  exact congrArg (fun y : Space ι ↦ y j) (map_zero (site r z)).symm

theorem corrects_radius [DecidableEq ι] (C : Code r) :
    CorrectsFamily (fun i ↦ (sector i).comp C.encoder.toContinuousLinearMap) C.prior := by
  refine (correctsFamily_iff _ _ (fun i ↦ (C.positive i).le)).mpr fun i j x y ↦ ?_
  change ⟪sector i (C.encoder x), sector j (C.encoder y)⟫_ℂ = _
  by_cases h : i = j
  · subst j
    rw [sector_inner, C.sector_compress, ite_eq_left rfl]
  rw [inner_sector, sector_apply, PiLp.single_eq_of_ne _ (Ne.symm h), inner_zero_left,
    ite_eq_right h]

/-- Both the sector and the site outcome are copied, with the receiver
still occupying the same physical space. -/
def joint (C : Code r) (z : ℂ) (a : ι × Bool) : EuclideanSpace ℂ ι →L[ℂ] Space ι :=
  (sector a.1).comp (bit C.encoder (site r z) a.2)

theorem joint_channel (C : Code r) (z : ℂ) : Channel (joint C z) := by
  intro x y
  apply (hasSum_fintype _).summable.hasSum_iff.mpr
  rw [tsum_fintype, Fintype.sum_prod_type_right]
  have h := bit_channel C.encoder (site_selfAdjoint r z) (site_idem r z) x y
  simp only [joint, ContinuousLinearMap.comp_apply, sector_inner]
  simpa only [tsum_fintype, PiLp.inner_apply] using h.tsum_eq

/-- The binary event that a given sector is present and the site is occupied. -/
theorem and_selfAdjoint (r : ι → ℝ) (i : ι) (z : ℂ) :
    IsSelfAdjoint (sector i * site r z) := by
  rw [IsSelfAdjoint, star_mul, (site_selfAdjoint r z).star_eq,
    (sector_selfAdjoint i).star_eq, sector_site]

theorem and_idem (r : ι → ℝ) (i : ι) (z : ℂ) :
    sector i * site r z * (sector i * site r z) = sector i * site r z := by
  rw [← mul_assoc, mul_assoc (sector i) _ (sector i), ← sector_site,
    ← mul_assoc, sector_idem, mul_assoc, site_idem]

variable {s t : ℝ} {C : Code (pair s t)} {u : ℂ}

theorem not_scalar_joint (h : Swapped C u) (i : Bool) :
    ¬ ∃ q : ℂ, ∀ x y, ⟪C.encoder x, (sector i * site (pair s t) 0) (C.encoder y)⟫_ℂ =
      q * ⟪x, y⟫_ℂ := by
  rintro ⟨q, hq⟩
  have he (k : Bool) : (if k = i then (C.profile 0 : ℂ) else 0) = q := by
    have hk := hq (EuclideanSpace.basisFun Bool ℂ k) (EuclideanSpace.basisFun Bool ℂ k)
    rw [C.encoder_basis] at hk
    simpa [mul_apply_eq_comp, inner_sector, h.joint_entry] using hk
  have hz : (C.profile 0 : ℂ) = 0 := by simpa using (he i).trans (he (!i)).symm
  exact h.profile_zero_mem.1.ne' (Complex.ofReal_eq_zero.mp hz)

variable {L η : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- A single binary conjunction already precludes perfect recovery. -/
theorem not_restores_and (h : Swapped C u) (i : Bool)
    (D : Space Bool →ₗᵢ[ℂ] WithLp 2 (L × ℓ²(η, EuclideanSpace ℂ Bool))) :
    ¬ Restores (bit C.encoder (sector i * site (pair s t) 0)) D :=
  fun hd ↦ not_scalar_joint h i (hd.bit_scalar (and_selfAdjoint _ _ _) (and_idem _ _ _))

/-- Copying both outcomes also precludes recovery with any syndrome. -/
theorem not_restores_joint (h : Swapped C u)
    (D : Space Bool →ₗᵢ[ℂ] WithLp 2 (L × ℓ²(η, EuclideanSpace ℂ Bool))) :
    ¬ Restores (joint C 0) D := by
  intro hd
  obtain ⟨q, hq⟩ := hd.scalar (true, true) (true, true)
  apply not_scalar_joint h true
  refine ⟨q, fun x y ↦ ?_⟩
  rw [← projection_inner (and_selfAdjoint _ _ _) (and_idem _ _ _)]
  exact hq x y

end TDCSG.Physics.SiteDecoder
