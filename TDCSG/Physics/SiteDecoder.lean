/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.SiteDecoderDiffuse
public import TDCSG.Walls.MaskSpectrum
public import TDCSG.Walls.OrbitRow
public import TDCSG.Walls.ErasureDecoder
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Recovery of a leaked occupation bit

The diffuse isometries in `corrects_site` work with area measure. With counting
measure on distinct translated fivefold patterns, `exists_bad_site` instead
produces a physical site where no isometry restores arbitrary qubit inputs.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace lp
open Set TDCSG.CriticalRadius TDCSG.Walls TDCSG.Walls.StarModel

namespace TDCSG.Physics.SiteDecoder

variable {ι : Type*} {S : ι → Set ℂ}

/-- A family of translated internal samples. Radii, seeds, charts and
translation vectors may all depend on the row. -/
def Charts (S : ι → Set ℂ) : Prop :=
  ∀ i, ∃ (s : ℝ) (x : ℂ) (j : Fin 5) (u : ℂ), criticalRadius 5 < s ∧
    seedThreshold 5 x ≤ s ∧ S i = (fun z ↦ z + u) '' sample x j s

def occupationLinear (S : ι → Set ℂ) (z : ℂ) : ℓ²(ι, ℂ) →ₗ[ℂ] ℓ²(ι, ℂ) where
  toFun f := ⟨fun i ↦ (S i).indicator (fun _ ↦ f i) z,
    f.property.mono' fun i ↦ norm_indicator_le_norm_self _ _⟩
  map_add' f g := lp.ext (funext fun i ↦ by
    change (S i).indicator (fun _ ↦ f i + g i) z =
      (S i).indicator (fun _ ↦ f i) z + (S i).indicator (fun _ ↦ g i) z
    by_cases h : z ∈ S i <;> simp [h])
  map_smul' a f := lp.ext (funext fun i ↦ by
    change (S i).indicator (fun _ ↦ a • f i) z = a • (S i).indicator (fun _ ↦ f i) z
    by_cases h : z ∈ S i <;> simp [h])

/-- Multiplication by the occupation indicator on the counting space of patterns. -/
def occupation (S : ι → Set ℂ) (z : ℂ) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  (occupationLinear S z).mkContinuous 1 fun f ↦ by
    rw [one_mul]
    exact lp.norm_mono (by simp) fun i ↦
      norm_indicator_le_norm_self (s := S i) (fun _ ↦ f i) z

theorem occupation_apply (S : ι → Set ℂ) (z : ℂ) (f : ℓ²(ι, ℂ)) (i : ι) :
    occupation S z f i = (S i).indicator (fun _ ↦ f i) z := rfl

theorem occupation_idem (S : ι → Set ℂ) (z : ℂ) :
    occupation S z * occupation S z = occupation S z := by
  refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun i ↦ ?_)
  by_cases h : z ∈ S i <;> simp [mul_apply_eq_comp, occupation_apply, h]

theorem occupation_selfAdjoint (S : ι → Set ℂ) (z : ℂ) :
    IsSelfAdjoint (occupation S z) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪occupation S z f, g⟫_ℂ = ⟪f, occupation S z g⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  by_cases h : z ∈ S i <;> simp [occupation_apply, h]

theorem inner_occupation (S : ι → Set ℂ) (z : ℂ) (f g : ℓ²(ι, ℂ)) :
    ⟪f, occupation S z g⟫_ℂ = ∑' i, (S i).indicator (fun _ ↦ ⟪f i, g i⟫_ℂ) z := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  by_cases h : z ∈ S i <;> simp [occupation_apply, h]

/-- Vanishing coherences and equal populations at every site force both
columns to vanish. Summability comes from the two `ℓ²` norms. -/
theorem no_pair (hs : Charts S) (hi : Function.Injective S) (f g : ℓ²(ι, ℂ))
    (hfg : ∀ z, ⟪f, occupation S z g⟫_ℂ = 0)
    (he : ∀ z, ⟪f, occupation S z f⟫_ℂ = ⟪g, occupation S z g⟫_ℂ) :
    f = 0 ∧ g = 0 := by
  have h := MaskSpectrum.eq_zero_of_chart hi hs (lp.summable_inner (𝕜 := ℂ) f g)
    fun z ↦ (inner_occupation S z f g).symm.trans (hfg z)
  have hh : ∀ i, ⟪f i, f i⟫_ℂ - ⟪g i, g i⟫_ℂ = 0 := by
    refine MaskSpectrum.eq_zero_of_chart hi hs
      ((lp.summable_inner (𝕜 := ℂ) f f).sub (lp.summable_inner (𝕜 := ℂ) g g)) ?_
    intro z
    have ht (w : ℓ²(ι, ℂ)) := lp.hasSum_inner (𝕜 := ℂ) w (occupation S z w)
    refine Eq.trans ?_ (((ht f).sub (ht g)).tsum_eq.trans (sub_eq_zero.mpr (he z)))
    refine tsum_congr fun i ↦ ?_
    by_cases hz : z ∈ S i <;> simp [occupation_apply, hz]
  have hz (i : ι) : f i = 0 ∧ g i = 0 := by
    have h₁ : g i = 0 ∨ f i = 0 := by simpa [RCLike.inner_apply] using h i
    have h₂ := sub_eq_zero.mp (hh i)
    rcases h₁ with hg | hf
    · exact ⟨by simpa [hg] using h₂, hg⟩
    · exact ⟨hf, by simpa [hf] using h₂.symm⟩
  exact ⟨lp.ext (funext fun i ↦ (hz i).1), lp.ext (funext fun i ↦ (hz i).2)⟩

/-- For every encoded orthonormal pair there is a site where scalar
compression fails. -/
theorem exists_not_scalar (hs : Charts S) (hi : Function.Injective S)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →ₗᵢ[ℂ] ℓ²(ι, ℂ)) {e : Bool → K} (he : Orthonormal ℂ e) :
    ∃ z, ¬ ∃ q : ℂ, ∀ x y, ⟪V x, occupation S z (V y)⟫_ℂ = q * ⟪x, y⟫_ℂ := by
  by_contra! hv
  choose q hq using hv
  have hz (z : ℂ) : ⟪V (e false), occupation S z (V (e true))⟫_ℂ = 0 := by
    simp [hq, orthonormal_iff_ite.mp he]
  have hh (z : ℂ) : ⟪V (e false), occupation S z (V (e false))⟫_ℂ =
      ⟪V (e true), occupation S z (V (e true))⟫_ℂ := by
    simp only [hq, orthonormal_iff_ite.mp he, ↓reduceIte]
  have h := (no_pair hs hi _ _ hz hh).1
  exact he.ne_zero false (V.injective (h.trans (map_zero V).symm))

/-- No qubit on distinct translated patterns can recover every individual
site, even with a separate isometry for each site and unrestricted syndrome. -/
theorem exists_bad_site (hs : Charts S) (hi : Function.Injective S)
    (V : EuclideanSpace ℂ Bool →ₗᵢ[ℂ] ℓ²(ι, ℂ)) :
    ∃ z, ∀ {L η : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
        (D : ℓ²(ι, ℂ) →ₗᵢ[ℂ] WithLp 2 (L × ℓ²(η, EuclideanSpace ℂ Bool))),
      ¬ Restores (bit V (occupation S z)) D := by
  obtain ⟨z, hz⟩ := exists_not_scalar hs hi V (EuclideanSpace.basisFun Bool ℂ).orthonormal
  exact ⟨z, fun _ h ↦ hz (h.bit_scalar (occupation_selfAdjoint S z) (occupation_idem S z))⟩

section Survivors

open TDCSG.Walls.OrbitRow TDCSG.InfiniteErasure.Decoder TDCSG.Five TDCSG.Five.Label

variable {E : Set ℂ}

/-- Distinct translated patterns remain distinct on the surviving sites. -/
theorem Charts.survivor_injective (hs : Charts S) (hi : Function.Injective S)
    (hE : ¬ RelativelyDense E) : Function.Injective (fun i ↦ S i \ E) := by
  intro i j hij
  obtain ⟨r, x, a, u, hr, hx, he⟩ := hs i
  obtain ⟨s, y, b, v, ht, hy, hf⟩ := hs j
  apply hi
  rw [he, hf]
  exact (recover hr ht hx hy hE (by simpa only [he, hf] using hij)).1

/-- The receiver basis now consists of the actual surviving patterns. -/
def survivors (hs : Charts S) (hi : Function.Injective S) (hE : ¬ RelativelyDense E) :
    ℓ²(ι, ℂ) ≃ₗᵢ[ℂ] ℓ²(↥(range (fun i ↦ S i \ E)), ℂ) :=
  let e := Equiv.ofInjective _ (hs.survivor_injective hi hE)
  { toFun f := ⟨f ∘ e.symm, mem_two (e.symm.hasSum_iff.mpr (hasSum_sq f)).summable⟩
    invFun g := ⟨g ∘ e, mem_two (e.hasSum_iff.mpr (hasSum_sq g)).summable⟩
    left_inv f := lp.ext (by funext i; simp)
    right_inv g := lp.ext (by funext i; simp)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((hasSum_sq _).unique (e.symm.hasSum_iff.mpr (hasSum_sq f))) }

theorem survivors_apply (hs : Charts S) (hi : Function.Injective S)
    (hE : ¬ RelativelyDense E) (f : ℓ²(ι, ℂ)) (i : ι) :
    survivors hs hi hE f ⟨S i \ E, i, rfl⟩ = f i := by
  let e := Equiv.ofInjective _ (hs.survivor_injective hi hE)
  change f (e.symm (e i)) = f i
  rw [e.symm_apply_apply]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Delete site `z` from the receiver row, and send its bit to the environment. -/
def erase (hs : Charts S) (hi : Function.Injective S) (V : K →ₗᵢ[ℂ] ℓ²(ι, ℂ))
    (z : ℂ) (b : Bool) : K →L[ℂ] ℓ²(↥(range (fun i ↦ S i \ {z})), ℂ) :=
  let R := survivors hs hi (not_relativelyDense_of_bounded (Bornology.isBounded_singleton (x := z)))
  R.toLinearIsometry.toContinuousLinearMap.comp (bit V (occupation S z) b)

theorem erase_apply (hs : Charts S) (hi : Function.Injective S) (V : K →ₗᵢ[ℂ] ℓ²(ι, ℂ))
    (z : ℂ) (b : Bool) (x : K) (i : ι) :
    erase hs hi V z b x ⟨S i \ {z}, i, rfl⟩ =
      if b then (S i).indicator (fun _ ↦ V x i) z else (S i)ᶜ.indicator (fun _ ↦ V x i) z := by
  simp only [erase, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, survivors_apply]
  cases b <;> by_cases hz : z ∈ S i <;> simp [bit, occupation_apply, hz]

theorem erase_channel (hs : Charts S) (hi : Function.Injective S) (V : K →ₗᵢ[ℂ] ℓ²(ι, ℂ))
    (z : ℂ) : Channel (erase hs hi V z) := by
  intro x y
  simpa [erase] using bit_channel V (occupation_selfAdjoint S z) (occupation_idem S z) x y

theorem exists_bad_erasure (hs : Charts S) (hi : Function.Injective S)
    (V : EuclideanSpace ℂ Bool →ₗᵢ[ℂ] ℓ²(ι, ℂ)) :
    ∃ z, ∀ {L η : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
        (D : ℓ²(↥(range (fun i ↦ S i \ {z})), ℂ) →ₗᵢ[ℂ]
          WithLp 2 (L × ℓ²(η, EuclideanSpace ℂ Bool))),
      ¬ Restores (erase hs hi V z) D := by
  obtain ⟨z, hz⟩ := exists_bad_site hs hi V
  refine ⟨z, fun D h ↦ ?_⟩
  let R := survivors hs hi (not_relativelyDense_of_bounded (Bornology.isBounded_singleton (x := z)))
  exact hz (D.comp R.toLinearIsometry) h

/-- Occupation coordinates of a surviving aligned row. These use only the
countable internal module, and erased coordinates are fixed to zero. -/
def observed (E : Set ℂ) (p : ℝ × ℂ) (a : Label) : ℝ :=
  {q : ℝ × ℂ | internal a ∈ row q.1 q.2 \ E}.indicator (fun _ ↦ 1) p

theorem observed_iff (E : Set ℂ) (p : ℝ × ℂ) (a : Label) :
    observed E p a = 1 ↔ internal a ∈ row p.1 p.2 \ E :=
  indicator_eq_one_iff_mem ℝ

/-- A measurable classical inverse for the radius and physical offset. -/
theorem exists_read (hE : ¬ RelativelyDense E) :
    ∃ read : (Label → ℝ) → ℝ × ℂ, Measurable read ∧
      ∀ r, criticalRadius 5 < r → ∀ x, read (observed E (r, x)) = (r, x) := by
  let A := {p : ℝ × ℂ | criticalRadius 5 < p.1}
  have hA : MeasurableSet A := (isOpen_lt continuous_const continuous_fst).measurableSet
  have : StandardBorelSpace A := hA.standardBorel
  have hm : Measurable (observed E) := by
    refine Measurable.of_eval fun a ↦ measurable_const.indicator ?_
    exact (isClosed_mem_row (internal a)).measurableSet.inter
      (MeasurableSet.const (internal a ∉ E))
  have hi : Function.Injective (fun p : A ↦ observed E p) := by
    intro p q hpq
    change observed E p = observed E q at hpq
    apply Subtype.ext
    have he : row p.val.1 p.val.2 \ E = row q.val.1 q.val.2 \ E := by
      ext z
      by_cases hz : z ∈ range internal
      · obtain ⟨a, rfl⟩ := hz
        rw [← observed_iff, ← observed_iff, hpq]
      · have hn (r : ℝ) (x : ℂ) : z ∉ row r x := by
          rintro ⟨a, _, rfl, _⟩
          exact hz (mem_range_self _)
        simp [hn]
    obtain ⟨h₁, h₂⟩ := eq_of_row_sdiff_eq p.property q.property hE he
    exact Prod.ext h₁ h₂
  have hemb := (hm.comp measurable_subtype_coe).measurableEmbedding hi
  obtain ⟨read, hr, he⟩ := hemb.exists_measurable_extend measurable_subtype_coe
    (fun _ ↦ inferInstance)
  exact ⟨read, hr, fun r h x ↦ congrFun he ⟨(r, x), h⟩⟩

end Survivors

end TDCSG.Physics.SiteDecoder
