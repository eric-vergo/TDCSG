/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SectorBoundSupport
public import TDCSG.Physics.DiffuseWindow
public import TDCSG.Walls.ArcTomography

/-! # Sector capacity of separated area codes -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Pointwise Topology

namespace TDCSG.Physics.SectorBound

open DiffuseWindow (Code Space conv site value window)
open TDCSG.Five TDCSG.Five.Label TDCSG.Walls.OrbitMeter

variable {I J : Type} [Fintype I] [Fintype J]

/-- At a norm maximum of the common support, a fixed sector determines a unique
offset across all logical letters that can realize the maximum in that sector. -/
theorem offset_eq_of_isMaxOn {T W A B : Set ℂ} {z w x v y : ℂ}
    (hmax : IsMaxOn (fun t : ℂ ↦ ‖t‖) T z) (hA : W + A ⊆ T) (hB : W + B ⊆ T)
    (hw : w ∈ W) (hx : x ∈ A) (hv : v ∈ W) (hy : y ∈ B)
    (h₁ : w + x = z) (h₂ : v + y = z) : x = y := by
  let d := y - x
  have hplus : z + d = w + y := by dsimp [d]; rw [← h₁]; abel
  have hminus : z - d = v + x := by dsimp [d]; rw [← h₂]; abel
  have ha : ‖z + d‖ ≤ ‖z‖ := hmax (hplus ▸ hB (mem_add.mpr ⟨w, hw, y, hy, rfl⟩))
  have hb : ‖z - d‖ ≤ ‖z‖ := hmax (hminus ▸ hA (mem_add.mpr ⟨v, hv, x, hx, rfl⟩))
  have hpa := parallelogram_law_with_norm (𝕜 := ℂ) z d
  have hd : ‖d‖ ^ 2 = 0 := by
    nlinarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ha,
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb, sq_nonneg ‖d‖]
  have hd₀ : ‖d‖ = 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hd₀)).symm

/-- Separation is needed only at offsets that can contribute to a chosen
norm maximum of the common support. -/
theorem card_le_at_extreme {W : I → Set ℂ} {A : J → I → Set ℂ} {T : Set ℂ} {z : ℂ}
    (hz : z ∈ T) (hmax : IsMaxOn (fun t : ℂ ↦ ‖t‖) T z)
    (heq : ∀ k, ⋃ i, W i + A k i = T)
    (hsep : ∀ k l, k ≠ l → ∀ i w x, w ∈ W i → x ∈ A k i → w + x = z → x ∉ A l i) :
    Fintype.card J ≤ Fintype.card I := by
  classical
  have hex (k : J) : ∃ i w x, w ∈ W i ∧ x ∈ A k i ∧ w + x = z := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (heq k ▸ hz : z ∈ ⋃ i, W i + A k i)
    obtain ⟨w, hw, x, hx, he⟩ := mem_add.mp hi
    exact ⟨i, w, x, hw, hx, he⟩
  choose i w x hw hx he using hex
  refine Fintype.card_le_of_injective i fun k l hkl ↦ ?_
  by_contra hne
  have hsub (k : J) (i : I) : W i + A k i ⊆ T :=
    heq k ▸ subset_iUnion (fun i ↦ W i + A k i) i
  have hxy : x k = x l :=
    offset_eq_of_isMaxOn hmax (hsub k (i k)) (hsub l (i k)) (hw k) (hx k)
      (hkl ▸ hw l) (hkl ▸ hx l) (he k) (he l)
  exact hsep k l hne (i k) (w k) (x k) (hw k) (hx k) (he k) (hxy ▸ (hkl ▸ hx l))

/-- The injections at the boundary count different logical letters against sectors. -/
theorem card_le_of_supports {W : I → Set ℂ} {A : J → I → Set ℂ} {T : Set ℂ}
    (hT : IsCompact T) (hT₀ : T.Nonempty) (heq : ∀ k, ⋃ i, W i + A k i = T)
    (hsep : ∀ k l, k ≠ l → ∀ i, Disjoint (A k i) (A l i)) :
    Fintype.card J ≤ Fintype.card I := by
  obtain ⟨z, hz, hmax⟩ := hT.exists_isMaxOn hT₀ continuous_norm.continuousOn
  exact card_le_at_extreme hz hmax heq fun k l h i _ _ _ hx _ ↦
    Set.disjoint_left.mp (hsep k l h i) hx

/-- The occupation profile of one logical letter against a family of windows. -/
def profile (w : I → ℂ → ℝ) (f : I → ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑ i, conv (f i) (w i) z

/-- Positivity makes the support of a profile the union of the sector supports. -/
theorem tsupport_profile (w f : I → ℂ → ℝ)
    (hw : ∀ i, Integrable (w i) volume) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1)
    (hkw : ∀ i, IsCompact (essentialSupport (w i)))
    (hf : ∀ i, Integrable (f i) volume) (hf₀ : ∀ i, 0 ≤ f i)
    (hkf : ∀ i, IsCompact (essentialSupport (f i))) :
    tsupport (profile w f) = ⋃ i, essentialSupport (w i) + essentialSupport (f i) := by
  classical
  have hnonneg (i : I) (z : ℂ) : 0 ≤ conv (f i) (w i) z := conv_nonneg (hf₀ i) (hw₀ i) z
  have hsupport : support (profile w f) = ⋃ i, support (conv (f i) (w i)) := by
    ext z
    simp only [mem_support, mem_iUnion, profile]
    rw [← (Finset.sum_nonneg fun i _ ↦ hnonneg i z).lt_iff_ne',
      Finset.sum_pos_iff_of_nonneg (fun i _ ↦ hnonneg i z)]
    simp only [Finset.mem_univ, true_and]
    exact exists_congr fun i ↦ (hnonneg i z).lt_iff_ne'
  unfold tsupport
  rw [hsupport, closure_iUnion_of_finite]
  have h (i : I) : closure (support (conv (f i) (w i))) =
      essentialSupport (w i) + essentialSupport (f i) :=
    (tsupport_conv (hf i) (hw i) (hf₀ i) (hw₀ i) (hw₁ i) (hkf i) (hkw i)).trans (add_comm _ _)
  simp_rw [h]

/-- Equal single-site profiles with disjoint compact essential supports in
each sector have at most one logical letter per sector. -/
theorem card_le_of_profiles {w : I → ℂ → ℝ} {f : J → I → ℂ → ℝ} {p : ℂ → ℝ}
    (hw : ∀ i, Integrable (w i) volume) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1)
    (hkw : ∀ i, IsCompact (essentialSupport (w i)))
    (hf : ∀ k i, Integrable (f k i) volume) (hf₀ : ∀ k i, 0 ≤ f k i)
    (hkf : ∀ k i, IsCompact (essentialSupport (f k i)))
    (heq : ∀ k, profile w (f k) = p) (hp : p ≠ 0)
    (hsep : ∀ k l, k ≠ l → ∀ i, Disjoint (essentialSupport (f k i)) (essentialSupport (f l i))) :
    Fintype.card J ≤ Fintype.card I := by
  have hsup (k : J) : (⋃ i, essentialSupport (w i) + essentialSupport (f k i)) = tsupport p :=
    (tsupport_profile w (f k) hw hw₀ hw₁ hkw (hf k) (hf₀ k) (hkf k)).symm.trans
      (congrArg tsupport (heq k))
  rcases isEmpty_or_nonempty J with h | ⟨⟨k⟩⟩
  · simp
  refine card_le_of_supports ?_ ?_ hsup hsep
  · rw [← hsup k]
    exact isCompact_iUnion fun i ↦ (hkw i).add (hkf k i)
  · exact (support_nonempty_iff.mpr hp).mono subset_closure

/-- It suffices to compare occupation on a dense set of physical probes. -/
theorem profile_eq_of_dense {w f g : I → ℂ → ℝ} {D : Set ℂ} (hD : Dense D)
    (hw : ∀ i, Integrable (w i) volume) (hwB : ∀ i x, ‖w i x‖ ≤ 1)
    (hf : ∀ i, Integrable (f i) volume) (hg : ∀ i, Integrable (g i) volume)
    (h : ∀ z ∈ D, profile w f z = profile w g z) : profile w f = profile w g := by
  have hc (a : I → ℂ → ℝ) (ha : ∀ i, Integrable (a i) volume) :
      Continuous (profile w a) :=
    continuous_finsetSum _ fun i _ ↦ continuous_conv (ha i) (hw i) (hwB i)
  have hsub : D ⊆ {z | profile w f z = profile w g z} := h
  have huniv := closure_minimal hsub (isClosed_eq (hc f hf) (hc g hg))
  rw [hD.closure_eq] at huniv
  exact funext fun z ↦ huniv (mem_univ z)

/-- Sector densities in the diffuse Hilbert model, defined from any complex state. -/
def density (ψ : Space I) (i : I) (x : ℂ) : ℝ := ‖ψ i x‖ ^ 2

omit [Fintype I] in
theorem integrable_density (ψ : Space I) (i : I) : Integrable (density ψ i) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (ψ i))).mp (Lp.memLp (ψ i))

omit [Fintype I] in
theorem density_nonneg (ψ : Space I) (i : I) : 0 ≤ density ψ i := fun _ ↦ sq_nonneg _

/-- The norm of a diffuse state is the total area mass of its sectors. -/
theorem sum_integral_density (ψ : Space I) : (∑ i, ∫ x, density ψ i x) = ‖ψ‖ ^ 2 := by
  have hm : ((∑ i, ∫ x, density ψ i x : ℝ) : ℂ) = ⟪ψ, ψ⟫_ℂ := by
    rw [Complex.ofReal_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [L2.inner_def, ← integral_complex_ofReal]
    congr 1
    ext x
    rw [RCLike.inner_apply, Complex.mul_conj, density, Complex.sq_norm]
  have hre := congrArg Complex.re hm
  exact hre.trans (inner_self_eq_norm_sq (𝕜 := ℂ) ψ)

/-- Multiplication by the site projection measures the sum of window
convolutions of the squared complex amplitudes. -/
theorem site_density (r : I → ℝ) (ψ : Space I) (z : ℂ) :
    ⟪ψ, site r z ψ⟫_ℂ = (profile (fun i ↦ window (r i)) (density ψ) z : ℂ) := by
  rw [PiLp.inner_apply, profile, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_def, conv, convolution_mul, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [DiffuseWindow.site_ae r z ψ i] with x hx
  rw [RCLike.inner_apply, hx, mul_assoc, Complex.mul_conj, density, Complex.sq_norm,
    Complex.ofReal_mul, mul_comm]
  rfl

/-- Nonzero states have a nonzero occupation profile when all fivefold
sector radii are above critical. Sector masses may depend on the state. -/
theorem profile_ne_zero {r : I → ℝ} (hr : ∀ i, criticalRadius 5 < r i)
    {ψ : Space I} (hψ : ψ ≠ 0) : profile (fun i ↦ window (r i)) (density ψ) ≠ 0 := by
  have hw (i : I) := DiffuseWindow.density_window (hr i)
  have hmass (i : I) : 0 ≤ ∫ x, density ψ i x := integral_nonneg (density_nonneg ψ i)
  have htotal : 0 < ∑ i, ∫ x, density ψ i x := by
    rw [sum_integral_density]
    exact pow_pos (norm_pos_iff.mpr hψ) _
  obtain ⟨i, hi, hpos⟩ := (Finset.sum_pos_iff_of_nonneg fun i _ ↦ hmass i).mp htotal
  have hp : 0 < ∫ z, profile (fun i ↦ window (r i)) (density ψ) z := by
    unfold profile
    have hint (i : I) : Integrable (conv (density ψ i) (window (r i))) volume :=
      (integrable_density ψ i).integrable_convolution
        (ContinuousLinearMap.mul ℝ ℝ) (hw i).integrable
    rw [integral_finsetSum _ (fun i _ ↦ hint i)]
    simp_rw [fun j ↦ integral_conv (integrable_density ψ j) (hw j).integrable]
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hmass j) (hw j).positive.le)
      ⟨i, hi, mul_pos hpos (hw i).positive⟩
  intro h
  simp [h] at hp

/-- An isometric area code with separated compact essential supports has
at most as many logical letters as sectors. Only the diagonal readings are
needed, and they may be given on any dense set of physical probes. -/
theorem card_le_of_isometry_dense {r : I → ℝ} (hr : ∀ i, criticalRadius 5 < r i)
    (V : EuclideanSpace ℂ J →ₗᵢ[ℂ] Space I) {D : Set ℂ} (hD : Dense D)
    (hcompact : ∀ k i, IsCompact (essentialSupport (density (V (EuclideanSpace.basisFun J ℂ k)) i)))
    (hsep : ∀ k l, k ≠ l → ∀ i,
      Disjoint (essentialSupport (density (V (EuclideanSpace.basisFun J ℂ k)) i))
        (essentialSupport (density (V (EuclideanSpace.basisFun J ℂ l)) i)))
    (hread : ∀ k l z, z ∈ D →
      ⟪V (EuclideanSpace.basisFun J ℂ k), site r z (V (EuclideanSpace.basisFun J ℂ k))⟫_ℂ =
      ⟪V (EuclideanSpace.basisFun J ℂ l), site r z (V (EuclideanSpace.basisFun J ℂ l))⟫_ℂ) :
    Fintype.card J ≤ Fintype.card I := by
  rcases isEmpty_or_nonempty J with h | ⟨⟨k₀⟩⟩
  · simp
  classical
  let ψ := fun k ↦ V (EuclideanSpace.basisFun J ℂ k)
  have hψ : ψ k₀ ≠ 0 := by
    exact fun h ↦ (EuclideanSpace.basisFun J ℂ).orthonormal.ne_zero k₀
      (V.injective (h.trans V.map_zero.symm))
  have hw (i : I) := DiffuseWindow.density_window (hr i)
  have hwB (i : I) (x : ℂ) : ‖window (r i) x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (DiffuseWindow.window_nonneg _ _)]
    exact DiffuseWindow.window_le_one _ _
  refine card_le_of_profiles (fun i ↦ (hw i).integrable) (fun i ↦ (hw i).nonneg)
    (fun i ↦ DiffuseWindow.window_le_one (r i))
    (fun i ↦ (hw i).compact.isCompact.of_isClosed_subset (isClosed_essentialSupport _)
      (essentialSupport_subset_tsupport _))
    (fun k ↦ integrable_density (ψ k)) (fun k ↦ density_nonneg (ψ k)) hcompact
    (fun k ↦ profile_eq_of_dense hD (fun i ↦ (hw i).integrable) hwB
      (integrable_density (ψ k)) (integrable_density (ψ k₀)) ?_)
    (profile_ne_zero hr hψ) hsep
  intro z hz
  apply Complex.ofReal_injective
  rw [← site_density r (ψ k), ← site_density r (ψ k₀)]
  exact hread k k₀ z hz

/-- For actual weight-zero lattice sites, diagonal privacy already gives the
capacity bound. The logical index type and sector index type are independent. -/
theorem card_le_of_lattice {r : I → ℝ} (hr : ∀ i, criticalRadius 5 < r i)
    (V : EuclideanSpace ℂ J →ₗᵢ[ℂ] Space I)
    (hcompact : ∀ k i, IsCompact (essentialSupport (density (V (EuclideanSpace.basisFun J ℂ k)) i)))
    (hsep : ∀ k l, k ≠ l → ∀ i,
      Disjoint (essentialSupport (density (V (EuclideanSpace.basisFun J ℂ k)) i))
        (essentialSupport (density (V (EuclideanSpace.basisFun J ℂ l)) i)))
    (hread : ∀ k l (a : Label), weight a = 0 →
      ⟪V (EuclideanSpace.basisFun J ℂ k),
        site r (2 * proj a) (V (EuclideanSpace.basisFun J ℂ k))⟫_ℂ =
      ⟪V (EuclideanSpace.basisFun J ℂ l),
        site r (2 * proj a) (V (EuclideanSpace.basisFun J ℂ l))⟫_ℂ) :
    Fintype.card J ≤ Fintype.card I := by
  apply card_le_of_isometry_dense hr V TDCSG.Walls.ArcTomography.dense_labels hcompact hsep
  rintro k l z ⟨a, ha, rfl⟩
  exact hread k l a ha

/-- The constructed area codes have separated compact essential supports in
the actual Hilbert space. Their representatives can be changed on null sets. -/
theorem code_supports {r : I → ℝ} (C : Code r) :
    (∀ k i, IsCompact (essentialSupport (density (C.state k) i))) ∧
    (∀ k l, k ≠ l → ∀ i,
      Disjoint (essentialSupport (density (C.state k) i))
        (essentialSupport (density (C.state l) i))) := by
  have hsub (k i : I) : essentialSupport (density (C.state k) i) ⊆ tsupport (C.amp k i) := by
    have h : density (C.state k) i =ᵐ[volume] fun x ↦ (C.amp k i x) ^ 2 :=
      (C.state_ae k i).mono fun x hx ↦ by simp [density, hx]
    rw [essentialSupport_congr h]
    refine (essentialSupport_subset_tsupport _).trans ?_
    apply closure_mono
    simp
  exact ⟨fun k i ↦
      (C.compact k i).isCompact.of_isClosed_subset (isClosed_essentialSupport _) (hsub k i),
    fun k l h i ↦ (C.separated k l h i).mono (hsub k i) (hsub l i)⟩

/-- Every positive finite count is attained for any distinct above-critical
radius list, with scalar compression on all logical superpositions. -/
theorem exists_sharp {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ)
    (hr : ∀ i, criticalRadius 5 < r i) (hd : Injective r) :
    ∃ (C : Code r),
      (∀ k i, IsCompact (essentialSupport (density (C.state k) i))) ∧
      (∀ k l, k ≠ l → ∀ i, Disjoint (essentialSupport (density (C.state k) i))
        (essentialSupport (density (C.state l) i))) ∧
      ∀ z,
        (ContinuousLinearMap.adjoint C.encoder.toContinuousLinearMap).comp
          ((site r z).comp C.encoder.toContinuousLinearMap) =
          (C.profile z : ℂ) • (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
  obtain ⟨C, -, -⟩ := DiffuseWindow.exists_continuous hn r hr hd
  exact ⟨C, (code_supports C).1, (code_supports C).2, C.adjoint_compress⟩

end TDCSG.Physics.SectorBound
