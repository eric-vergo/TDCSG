/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Public tests of coherent recovery from site leakage -/

set_option autoImplicit false

open Set MeasureTheory TDCSG.Five TDCSG.Walls.OrbitRow TDCSG.Physics.DiffuseWindow
open scoped InnerProductSpace lp

namespace TDCSG.Physics.SiteDecoder.Controls

local notation "Q" => EuclideanSpace ℂ Bool
local notation "R" => criticalRadius 5

/-- A deterministic result in either branch is harmless. -/
theorem endpoints (V : Q →ₗᵢ[ℂ] Q) :
    Corrects (bit V 0) (law 0) ∧ Corrects (bit V 1) (law 1) := by
  constructor
  · exact (corrects_bit_iff V (by simp) (by simp) (by simp)).mpr (by simp)
  · exact (corrects_bit_iff V (by simp) (by simp) (by simp)).mpr (by simp)

/-- There can be infinitely many nonzero probabilities. -/
theorem geometric :
    ∃ V : ℕ → Q →L[ℂ] ℓ²(ℕ, Q), Channel V ∧
      CorrectsFamily V (fun n ↦ (1 / 2) ^ (n + 1)) := by
  let p (n : ℕ) := (1 / 2 : ℝ) ^ (n + 1)
  have hp (n : ℕ) : 0 ≤ p n := by unfold p; positivity
  have hs : HasSum p 1 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert h.mul_right (1 / 2) using 1
    · funext n
      simp only [p, pow_succ]
    · norm_num
  let V (n : ℕ) := (Real.sqrt (p n) : ℂ) • lp.singleContinuousLinearMap ℂ (fun _ ↦ Q) 2 n
  have hd : CorrectsFamily V p := by
    refine (correctsFamily_iff V p hp).mpr fun i j x y ↦ ?_
    simp only [V, smul_apply, lp.singleContinuousLinearMap_apply,
      inner_smul_left, inner_smul_right, lp.inner_single_left, lp.single_apply, Pi.single_apply]
    by_cases he : i = j
    · subst j
      rw [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
      simp
    · simp [he]
  exact ⟨V, hd.channel hp hs, hd⟩

/-- Fair branch probabilities for every input do not control coherences
between the identity and the bit flip. -/
theorem flip :
    ∃ V : Bool → Q →L[ℂ] Q, Channel V ∧
      (∀ b x y, ⟪V b x, V b y⟫_ℂ = 1 / 2 * ⟪x, y⟫_ℂ) ∧
      ∀ {L η : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
        (D : Q →ₗᵢ[ℂ] WithLp 2 (L × ℓ²(η, Q))), ¬ Restores V D := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap false true)
  let W (b : Bool) := if b then U else LinearIsometryEquiv.refl ℂ Q
  let V (b : Bool) := (Real.sqrt (1 / 2) : ℂ) • (W b).toLinearIsometry.toContinuousLinearMap
  have he (b c : Bool) (x y : Q) :
      ⟪V b x, V c y⟫_ℂ = 1 / 2 * ⟪W b x, W c y⟫_ℂ := by
    simp only [V, smul_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num :
        (0 : ℝ) ≤ 1 / 2)]
    simp
  have hg (b : Bool) (x y : Q) : ⟪V b x, V b y⟫_ℂ = 1 / 2 * ⟪x, y⟫_ℂ := by
    rw [he, (W b).inner_map_map]
  refine ⟨V, ?_, hg, fun D hd ↦ ?_⟩
  · intro x y
    apply (hasSum_fintype _).summable.hasSum_iff.mpr
    rw [tsum_fintype, Fintype.sum_bool, hg, hg]
    ring
  · obtain ⟨q, hq⟩ := hd.scalar false true
    have h := hq (EuclideanSpace.single false 1) (EuclideanSpace.single true 1)
    rw [he] at h
    norm_num [W, U, EuclideanSpace.piLpCongrLeft_single,
      EuclideanSpace.inner_single_left] at h

/-- One decoder simultaneously restores every outer product, including
off-diagonal entries of the input and arbitrary reference blocks. -/
theorem coherent {ι : Type} [Fintype ι] {r : ι → ℝ} (C : Code r) (z : ℂ) :
    let V := bit C.encoder (site r z)
    ∃ D : Space ι →ₗᵢ[ℂ] WithLp 2 (Space ι × ℓ²(Bool, EuclideanSpace ℂ ι)),
      Restores V D ∧ ∀ x y u v, HasSum
        (fun b ↦ ∑' j, ⟪u, (D (V b x)).snd j⟫_ℂ * ⟪(D (V b y)).snd j, v⟫_ℂ)
        (⟪u, x⟫_ℂ * ⟪y, v⟫_ℂ) := by
  obtain ⟨D, hd⟩ := ((corrects_site C z).family (law_nonneg (C.profile_mem z))).restores
  exact ⟨D, hd, hd.matrix (bit_channel _ (site_selfAdjoint r z) (site_idem r z))⟩

/-- Any positive finite dimension with distinct supercritical radii. -/
theorem finite {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) (hr : ∀ i, R < r i)
    (hi : Function.Injective r) :
    ∃ C : Code r, (∀ z, Corrects (bit C.encoder (site r z)) (law (C.profile z))) ∧
      Channel (fun i ↦ (sector i).comp C.encoder.toContinuousLinearMap) ∧
      CorrectsFamily (fun i ↦ (sector i).comp C.encoder.toContinuousLinearMap) C.prior := by
  obtain ⟨C, _⟩ := exists_continuous hn r hr hi
  have hs : HasSum C.prior 1 := C.normalized ▸ hasSum_fintype C.prior
  exact ⟨C, corrects_site C, (corrects_radius C).channel (fun i ↦ (C.positive i).le) hs,
    corrects_radius C⟩

/-- Revealing both outcomes obstructs arbitrary syndrome recovery, as does
revealing just the conjunction at either radius. -/
theorem separate :
    ∃ C : Code (pair (R + 1) (R + 2)), 0 < C.profile 0 ∧
      Corrects (bit C.encoder (site (pair (R + 1) (R + 2)) 0)) (law (C.profile 0)) ∧
      CorrectsFamily (fun i ↦ (sector i).comp C.encoder.toContinuousLinearMap) C.prior ∧
      Channel (joint C 0) ∧ (¬ ∃ p, CorrectsFamily (joint C 0) p) ∧
      ∀ i : Bool, ¬ ∃ q ∈ Icc (0 : ℝ) 1,
        Corrects (bit C.encoder (sector i * site (pair (R + 1) (R + 2)) 0)) (law q) := by
  obtain ⟨t, C, _, h⟩ := exists_swapped (r := R + 1) (s := R + 2)
    (by linarith) (by linarith) (by linarith)
  refine ⟨C, h.profile_zero_mem.1, corrects_site C 0, corrects_radius C, joint_channel C 0, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨D, hd⟩ := hp.restores
    exact not_restores_joint h D hd
  · rintro i ⟨q, hq, hdec⟩
    obtain ⟨D, hd⟩ := (hdec.family (law_nonneg hq)).restores
    exact not_restores_and h i D hd

/-- Duplicate physical patterns can hide information in an extra row label. -/
theorem repeated (P : Set ℂ) (z : ℂ) :
    ∃ q ∈ Icc (0 : ℝ) 1, Corrects
      (bit (lpPiLpₗᵢ (fun _ : Bool ↦ ℂ) ℂ).symm.toLinearIsometry
        (occupation (fun _ ↦ P) z)) (law q) := by
  let V := (lpPiLpₗᵢ (p := 2) (fun _ : Bool ↦ ℂ) ℂ).symm.toLinearIsometry
  let S := fun _ : Bool ↦ P
  by_cases hz : z ∈ P
  · have he : occupation S z = 1 := by
      refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun i ↦ ?_)
      simp [occupation_apply, S, hz]
    refine ⟨1, by simp, ?_⟩
    change Corrects (bit V (occupation S z)) _
    rw [he]
    exact (corrects_bit_iff V (by simp) (by simp) (by simp)).mpr (by simp)
  · have he : occupation S z = 0 := by
      refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun i ↦ ?_)
      simp [occupation_apply, S, hz]
    refine ⟨0, by simp, ?_⟩
    change Corrects (bit V (occupation S z)) _
    rw [he]
    exact (corrects_bit_iff V (by simp) (by simp) (by simp)).mpr (by simp)

/-- Every aligned offset, including those on the boundary of the window,
can be recovered measurably from the coordinates outside any bounded crop. -/
theorem read_crop {E : Set ℂ} (hE : Bornology.IsBounded E) :
    ∃ read : (Label → ℝ) → ℝ × ℂ, Measurable read ∧
      ∀ r, R < r → ∀ x, read (observed E (r, x)) = (r, x) :=
  exists_read (not_relativelyDense_of_bounded hE)

/-- The physical site multiplier itself is a measurable function of the
surviving aligned row. The observer may reconstruct a bit inside the crop. -/
theorem read_site {E : Set ℂ} (hE : Bornology.IsBounded E) (z : ℂ) :
    ∃ m : (Label → ℝ) → ℝ, Measurable m ∧
      ∀ {ι : Type} [Fintype ι] {r : ι → ℝ} (_C : Code r) (i : ι) (f : Space ι),
      ∀ᵐ x ∂volume, site r z f i x = m (observed E (r i, x)) * f i x := by
  obtain ⟨read, hm, hr⟩ := read_crop hE
  let A := {p : ℝ × ℂ | CriticalRadius.seedThreshold 5 (z - p.2) ≤ p.1}
  have hA : MeasurableSet A :=
    (isClosed_le (Walls.StarModel.continuous_threshold.comp (continuous_const.sub continuous_snd))
      continuous_fst).measurableSet
  refine ⟨A.indicator (fun _ ↦ 1) ∘ read, (measurable_const.indicator hA).comp hm, ?_⟩
  intro ι _ r C i f
  filter_upwards [site_ae r z f i] with x hx
  rw [hx, Function.comp_apply, hr _ (C.above i)]
  by_cases h : CriticalRadius.seedThreshold 5 (z - x) ≤ r i <;>
    simp [A, value, window, Walls.OrbitMeter.closedSublevel, h]

/-- An actual continuum of distinct rows with a counting Hilbert space.
All coefficients of the qubit can be arbitrary square-summable amplitudes. -/
theorem continuum {r : ℝ} (hr : R < r) :
    ∃ (hs : Charts (row r)) (hi : Function.Injective (row r)),
      Nonempty (Q →ₗᵢ[ℂ] ℓ²(ℂ, ℂ)) ∧ ∀ V : Q →ₗᵢ[ℂ] ℓ²(ℂ, ℂ), ∃ z : ℂ,
      Channel (erase hs hi V z) ∧
      ¬ ∃ p, CorrectsFamily (erase hs hi V z) p := by
  have hs : Charts (row r) := by
    intro x
    obtain ⟨a, _, ht, he⟩ := exists_sample hr x
    exact ⟨r, 2 * Label.proj a - x, 0, Label.internal a, hr, ht.le, he⟩
  have hi : Function.Injective (row r) := fun _ _ h ↦ (eq_of_row_eq hr hr h).2
  refine ⟨hs, hi, ?_, fun V ↦ ?_⟩
  · classical
    let F : Q →ₗ[ℂ] ℓ²(ℂ, ℂ) :=
      { toFun x := lp.single 2 0 (x false) + lp.single 2 1 (x true)
        map_add' := by intros; simp [add_add_add_comm]
        map_smul' := by
          intros
          simp only [PiLp.smul_apply, RingHom.id_apply, smul_add, lp.single_smul] }
    refine ⟨F.isometryOfInner fun x y ↦ ?_⟩
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
      lp.inner_single_left, lp.single_apply, Pi.single_apply, PiLp.inner_apply, Fintype.sum_bool]
    simp [add_comm]
  · obtain ⟨z, hz⟩ := exists_bad_erasure hs hi V
    refine ⟨z, erase_channel hs hi V z, ?_⟩
    rintro ⟨p, hp⟩
    obtain ⟨D, hd⟩ := hp.restores
    exact hz D hd

#print axioms endpoints
#print axioms geometric
#print axioms flip
#print axioms coherent
#print axioms finite
#print axioms separate
#print axioms repeated
#print axioms read_crop
#print axioms read_site
#print axioms continuum
#print axioms gram_iff_isometry
#print axioms corrects_iff
#print axioms correctsFamily_iff
#print axioms channel_iff_isometry
#print axioms Restores.syndrome
#print axioms Restores.scalar
#print axioms Restores.branch_matrix
#print axioms Restores.matrix
#print axioms CorrectsFamily.restores
#print axioms CorrectsFamily.channel
#print axioms Corrects.family
#print axioms law_nonneg
#print axioms projection_inner
#print axioms bit_gram
#print axioms bit_channel
#print axioms Restores.bit_scalar
#print axioms corrects_bit_iff
#print axioms corrects_site
#print axioms inner_sector
#print axioms sector_apply
#print axioms sector_selfAdjoint
#print axioms sector_idem
#print axioms sector_inner
#print axioms sector_site
#print axioms corrects_radius
#print axioms joint_channel
#print axioms and_selfAdjoint
#print axioms and_idem
#print axioms not_scalar_joint
#print axioms not_restores_and
#print axioms not_restores_joint
#print axioms occupation_apply
#print axioms occupation_idem
#print axioms occupation_selfAdjoint
#print axioms inner_occupation
#print axioms no_pair
#print axioms exists_not_scalar
#print axioms exists_bad_site
#print axioms Charts.survivor_injective
#print axioms survivors_apply
#print axioms erase_apply
#print axioms erase_channel
#print axioms exists_bad_erasure
#print axioms observed_iff
#print axioms exists_read

end TDCSG.Physics.SiteDecoder.Controls
