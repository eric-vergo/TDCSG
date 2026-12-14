/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PhaseCodeChannel
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Optimal decoding after arithmetic control erasure

The input is an orthonormal family of logical columns and the reference
is maximally entangled with the logical system. The decoder sees the full
residue register. Its optimal fidelity is a sum of squared trace norms
of the sector blocks divided by the square of the logical dimension.
The upper bound and attainment for positive logical dimension also hold
as algebraic identities and inequalities for arbitrary columns.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace TDCSG.Physics.QubitRecovery

open PhaseCode

variable {q K : ℕ} [NeZero q] {B : Type} [Fintype B]

/-- Squared overlap with the normalized maximally entangled logical state. -/
def fidelity (J : Fin K → Register q) (D : Decoder q K B) : ℝ :=
  (∑ i, ∑ j, entry J D i j i j).re / (K : ℝ) ^ 2

/-- The encoding restricted to one arithmetic character sector. -/
def block (J : Fin K → Register q) (ψ : Label q) :
    EuclideanSpace ℂ (Fin K) →ₗ[ℂ] Register q :=
  (EuclideanSpace.basisFun (Fin K) ℂ).toBasis.constr ℂ fun i ↦ part ψ (J i)

/-- The eigenvalues of the positive Gram operator of an encoding block. -/
def sectorEigenvalue (J : Fin K → Register q) (ψ : Label q) : Fin K → ℝ :=
  (block J ψ).isSymmetric_adjoint_comp_self.eigenvalues (by simp)

/-- The squared trace norm of each block contributes with weight `1/K²`. -/
def polarFidelity (J : Fin K → Register q) : ℝ :=
  (∑ ψ : Label q, (∑ i, Real.sqrt (sectorEigenvalue J ψ i)) ^ 2) / (K : ℝ) ^ 2

open scoped Classical in
private theorem sum_conj_character (ψ φ : Label q) :
    ∑ u : (ZMod q)ˣ, conj (ψ u) * φ u = if ψ = φ then (q.totient : ℂ) else 0 := by
  classical
  split_ifs with h
  · subst φ
    have he (u : (ZMod q)ˣ) : conj (ψ u) * ψ u = 1 := by
      rw [← Complex.inv_eq_conj (DirichletCharacter.unit_norm_eq_one ψ u)]
      exact inv_mul_cancel₀ (ψ.toUnitHom u).ne_zero
    simp [he, ZMod.card_units_eq_totient]
  · obtain ⟨v, hv⟩ : ∃ v : (ZMod q)ˣ, ψ v ≠ φ v := by
      by_contra! he
      exact h (MulChar.ext he)
    apply eq_zero_of_mul_eq_self_left (show conj (ψ v) * φ v ≠ 1 from ?_)
    · simp only [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u ↦ ?_
      change _ = conj (ψ ↑(v * u)) * φ ↑(v * u)
      simp only [Units.val_mul, map_mul]
      ring
    · rw [← Complex.inv_eq_conj (DirichletCharacter.unit_norm_eq_one ψ v)]
      have hn : ψ v ≠ 0 := (ψ.toUnitHom v).ne_zero
      rwa [ne_eq, ← div_eq_inv_mul, div_eq_iff hn, one_mul, eq_comm]

/-- Fourier averaging removes cross terms between character sectors from every matrix unit. -/
theorem entry_eq_sum (J : Fin K → Register q) (D : Decoder q K B) (i j k l : Fin K) :
    entry J D i j k l =
      ∑ ψ : Label q, ∑ e, conj (⟪D.row e l, part ψ (J j)⟫_ℂ) *
        ⟪D.row e k, part ψ (J i)⟫_ℂ := by
  classical
  have hq : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [entry, div_eq_iff hq, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Label q))) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro e _
  simp only [RCLike.inner_apply, amp, WithLp.ofLp_toLp, rotate_eq_sum, inner_sum, inner_smul_right,
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro φ _
  rw [Finset.sum_comm]
  simp_rw [show ∀ u ψ, (ψ u * ⟪D.row e k, part ψ (J i)⟫_ℂ) *
      (conj (φ u) * conj (⟪D.row e l, part φ (J j)⟫_ℂ)) =
      (conj (φ u) * ψ u) * (⟪D.row e k, part ψ (J i)⟫_ℂ *
        conj (⟪D.row e l, part φ (J j)⟫_ℂ)) from fun _ _ ↦ by ring,
    ← Finset.sum_mul, sum_conj_character]
  simp [ite_mul, mul_comm]

private def traceAmp (J : Fin K → Register q) (D : Decoder q K B) (ψ : Label q) :
    EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun e ↦ ∑ i, ⟪D.row e i, part ψ (J i)⟫_ℂ

private theorem fidelity_eq_sum (J : Fin K → Register q) (D : Decoder q K B) :
    fidelity J D = (∑ ψ : Label q, ‖traceAmp J D ψ‖ ^ 2) / (K : ℝ) ^ 2 := by
  unfold fidelity
  congr 1
  have hn (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  simp only [entry_eq_sum, Complex.re_sum, EuclideanSpace.norm_sq_eq, traceAmp, hn,
    map_sum, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin K)))
    (t := (Finset.univ : Finset (Label q))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin K))) (t := (Finset.univ : Finset B)),
    mul_comm (conj _)]
  exact Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm

private def spectralBasis (J : Fin K → Register q) (ψ : Label q) :
    OrthonormalBasis (Fin K) ℂ (EuclideanSpace ℂ (Fin K)) :=
  (block J ψ).isSymmetric_adjoint_comp_self.eigenvectorBasis (by simp)

private theorem spectral_inner (J : Fin K → Register q) (ψ : Label q) (i j : Fin K) :
    ⟪block J ψ (spectralBasis J ψ i), block J ψ (spectralBasis J ψ j)⟫_ℂ =
      if i = j then (sectorEigenvalue J ψ j : ℂ) else 0 := by
  rw [← LinearMap.adjoint_inner_right]
  change ⟪spectralBasis J ψ i, ((block J ψ).adjoint ∘ₗ block J ψ) (spectralBasis J ψ j)⟫_ℂ = _
  rw [show ((block J ψ).adjoint ∘ₗ block J ψ) (spectralBasis J ψ j) =
      (sectorEigenvalue J ψ j : ℂ) • spectralBasis J ψ j from
    (block J ψ).isSymmetric_adjoint_comp_self.apply_eigenvectorBasis (by simp) j,
    inner_smul_right, orthonormal_iff_ite.mp (spectralBasis J ψ).orthonormal]
  split <;> simp

private theorem sector_norm (J : Fin K → Register q) (ψ : Label q) (i : Fin K) :
    ‖block J ψ (spectralBasis J ψ i)‖ = Real.sqrt (sectorEigenvalue J ψ i) := by
  rw [@norm_eq_sqrt_re_inner ℂ, spectral_inner]
  simp

private theorem block_basisFun (J : Fin K → Register q) (ψ : Label q) (i : Fin K) :
    block J ψ (EuclideanSpace.basisFun (Fin K) ℂ i) = part ψ (J i) :=
  (EuclideanSpace.basisFun (Fin K) ℂ).toBasis.constr_basis ℂ _ _

private def rowLinear (D : Decoder q K B) (e : B) :
    EuclideanSpace ℂ (Fin K) →ₗ[ℂ] Register q :=
  (EuclideanSpace.basisFun (Fin K) ℂ).toBasis.constr ℂ (D.row e)

private theorem rowLinear_basisFun (D : Decoder q K B) (e : B) (i : Fin K) :
    rowLinear D e (EuclideanSpace.basisFun (Fin K) ℂ i) = D.row e i :=
  (EuclideanSpace.basisFun (Fin K) ℂ).toBasis.constr_basis ℂ _ _

private theorem trace_change (A R : EuclideanSpace ℂ (Fin K) →ₗ[ℂ] Register q)
    (b c : OrthonormalBasis (Fin K) ℂ (EuclideanSpace ℂ (Fin K))) :
    ∑ i, ⟪R (b i), A (b i)⟫_ℂ = ∑ j, ⟪R (c j), A (c j)⟫_ℂ := by
  simp_rw [← LinearMap.adjoint_inner_right]
  let T := R.adjoint ∘ₗ A
  change ∑ i, ⟪b i, T (b i)⟫_ℂ = ∑ j, ⟪c j, T (c j)⟫_ℂ
  conv_lhs => arg 2; ext i; rw [← c.sum_repr' (T (b i)), inner_sum]
  simp only [inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← LinearMap.adjoint_inner_left]
  simpa only [mul_comm] using b.sum_inner_mul_inner (T.adjoint (c j)) (c j)

private theorem sectorEigenvalue_eq_norm_sq (J : Fin K → Register q) (ψ : Label q) (i : Fin K) :
    sectorEigenvalue J ψ i = ‖block J ψ (spectralBasis J ψ i)‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), spectral_inner, ite_eq_left rfl]
  rfl

/-- The sum of the Gram eigenvalues is the total encoded column mass in that sector.
Dividing by the logical dimension gives its mass on the maximally mixed input. -/
theorem sum_sectorEigenvalue (J : Fin K → Register q) (ψ : Label q) :
    ∑ i, sectorEigenvalue J ψ i = ∑ i, ‖part ψ (J i)‖ ^ 2 := by
  have h := congrArg Complex.re (trace_change (block J ψ) (block J ψ) (spectralBasis J ψ)
    (EuclideanSpace.basisFun (Fin K) ℂ))
  simp only [Complex.re_sum, block_basisFun] at h
  simp_rw [sectorEigenvalue_eq_norm_sq, norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact h

private def basisAmp (J : Fin K → Register q) (D : Decoder q K B) (ψ : Label q)
    (i : Fin K) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 fun e ↦
    ⟪rowLinear D e (spectralBasis J ψ i), block J ψ (spectralBasis J ψ i)⟫_ℂ

private theorem traceAmp_eq_sum (J : Fin K → Register q) (D : Decoder q K B) (ψ : Label q) :
    traceAmp J D ψ = ∑ i, basisAmp J D ψ i := by
  ext e
  simp only [traceAmp, basisAmp, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply]
  simpa only [rowLinear_basisFun, block_basisFun] using
    trace_change (block J ψ) (rowLinear D e) (EuclideanSpace.basisFun (Fin K) ℂ)
      (spectralBasis J ψ)

private theorem norm_basisAmp_le (J : Fin K → Register q) (D : Decoder q K B) (ψ : Label q)
    (i : Fin K) : ‖basisAmp J D ψ i‖ ≤ Real.sqrt (sectorEigenvalue J ψ i) := by
  rw [← sector_norm]
  let x := block J ψ (spectralBasis J ψ i)
  let v := spectralBasis J ψ i
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  rw [← sq, ← sq]
  change ‖basisAmp J D ψ i‖ ^ 2 ≤ ‖x‖ ^ 2
  rw [EuclideanSpace.norm_sq_eq]
  have hc : ∑ e, ∑ k, ‖⟪D.row e k, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := congrArg Complex.re (D.complete x x)
    have hnorm : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [hnorm] at h
    simpa only [← inner_conj_symm x (D.row _ _), mul_comm (conj _), Complex.mul_conj,
      Complex.re_sum, Complex.ofReal_re, ← Complex.sq_norm] using h
  rw [← hc]
  apply Finset.sum_le_sum
  intro e _
  let a : EuclideanSpace ℂ (Fin K) := WithLp.toLp 2 fun k ↦ ⟪D.row e k, x⟫_ℂ
  have ha : ⟪rowLinear D e v, x⟫_ℂ = ⟪v, a⟫_ℂ := by
    nth_rw 1 [← (EuclideanSpace.basisFun (Fin K) ℂ).sum_repr v]
    simp only [map_sum, map_smul, sum_inner, inner_smul_left, rowLinear_basisFun,
      EuclideanSpace.basisFun_repr]
    simp only [PiLp.inner_apply, RCLike.inner_apply, a, mul_comm]
  change ‖⟪rowLinear D e v, x⟫_ℂ‖ ^ 2 ≤ _
  rw [ha, ← EuclideanSpace.norm_sq_eq a]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa [v, (spectralBasis J ψ).orthonormal.norm_eq_one i] using norm_inner_le_norm v a

/-- Every finite decoder is bounded by the polar block optimum. -/
theorem fidelity_le_polar (J : Fin K → Register q) (D : Decoder q K B) :
    fidelity J D ≤ polarFidelity J := by
  rw [fidelity_eq_sum]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro ψ _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [traceAmp_eq_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_basisAmp_le J D ψ i)

private theorem block_mem (J : Fin K → Register q) (ψ : Label q) (v : EuclideanSpace ℂ (Fin K)) :
    block J ψ v ∈ sector ψ := by
  rw [block, Module.Basis.constr_apply_fintype]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (part_mem ψ (J i))

open scoped Classical in
private def tag {S : Type} (e : S) (v : EuclideanSpace ℂ (Fin K)) :
    EuclideanSpace ℂ (S × Fin K) :=
  WithLp.toLp 2 fun t ↦ if t.1 = e then v t.2 else 0

open scoped Classical in
private theorem tag_inner {S : Type} [Fintype S] (e f : S)
    (v w : EuclideanSpace ℂ (Fin K)) :
    ⟪tag e v, tag f w⟫_ℂ = if e = f then ⟪v, w⟫_ℂ else 0 := by
  classical
  rw [PiLp.inner_apply, Fintype.sum_prod_type, PiLp.inner_apply]
  by_cases h : e = f
  · subst f
    simp [tag, apply_ite, Finset.sum_ite_irrel]
  · simp [tag, apply_ite, h, Ne.symm h]

private def decoderOfIsometry (L : Register q →ₗᵢ[ℂ] EuclideanSpace ℂ (B × Fin K)) :
    Decoder q K B where
  row e k := L.toLinearMap.adjoint (EuclideanSpace.basisFun (B × Fin K) ℂ (e, k))
  complete x y := by
    simp_rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
    have h := (EuclideanSpace.basisFun (B × Fin K) ℂ).sum_inner_mul_inner (L x) (L y)
    rw [Fintype.sum_prod_type] at h
    exact h.trans (L.inner_map_map x y)

private theorem rowLinear_decoderOfIsometry
    (L : Register q →ₗᵢ[ℂ] EuclideanSpace ℂ (B × Fin K)) (e : B)
    (v : EuclideanSpace ℂ (Fin K)) :
    rowLinear (decoderOfIsometry L) e v = L.toLinearMap.adjoint (tag e v) := by
  classical
  let T : EuclideanSpace ℂ (Fin K) →ₗ[ℂ] EuclideanSpace ℂ (B × Fin K) :=
    { toFun := tag e
      map_add' := by intro x y; ext t; by_cases h : t.1 = e <;> simp [tag, h]
      map_smul' := by intro z x; ext t; by_cases h : t.1 = e <;> simp [tag, h] }
  have h : rowLinear (decoderOfIsometry L) e = L.toLinearMap.adjoint ∘ₗ T := by
    apply (EuclideanSpace.basisFun (Fin K) ℂ).toBasis.ext
    intro k
    rw [OrthonormalBasis.coe_toBasis, rowLinear_basisFun]
    change L.toLinearMap.adjoint (EuclideanSpace.basisFun (B × Fin K) ℂ (e, k)) =
      L.toLinearMap.adjoint (tag e (EuclideanSpace.basisFun (Fin K) ℂ k))
    congr 1
    ext t
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, tag, Prod.ext_iff, eq_comm,
      ite_and]
  exact congrArg (fun (M : _ →ₗ[ℂ] _) ↦ M v) h

private theorem exists_polar_isometry [NeZero K] (J : Fin K → Register q) :
    ∃ (T : Type) (_ : Fintype T)
      (L : Register q →ₗᵢ[ℂ] EuclideanSpace ℂ ((Label q ⊕ T) × Fin K)),
      ∀ (ψ : Label q) (i : Fin K), L (block J ψ (spectralBasis J ψ i)) =
        (Real.sqrt (sectorEigenvalue J ψ i) : ℂ) • tag (.inl ψ) (spectralBasis J ψ i) := by
  classical
  let I := {t : Label q × Fin K // 0 < sectorEigenvalue J t.1 t.2}
  let r (ψ : Label q) (i : Fin K) := Real.sqrt (sectorEigenvalue J ψ i)
  let x (ψ : Label q) (i : Fin K) := block J ψ (spectralBasis J ψ i)
  let f (t : I) : Register q := ((r t.1.1 t.1.2 : ℂ)⁻¹) • x t.1.1 t.1.2
  have hr (t : I) : (r t.1.1 t.1.2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos t.2).ne'
  have hf : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro t u
    by_cases he : t = u
    · subst u
      rw [ite_eq_left rfl]
      have hn : ‖x t.1.1 t.1.2‖ ≠ 0 := by
        rw [sector_norm]
        exact (Real.sqrt_pos_of_pos t.2).ne'
      rw [inner_self_eq_norm_sq_to_K]
      have hfn : ‖f t‖ = 1 := by
        change ‖((r t.1.1 t.1.2 : ℂ)⁻¹) • x t.1.1 t.1.2‖ = 1
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [← sector_norm J t.1.1 t.1.2]
        exact inv_mul_cancel₀ hn
      simp [hfn]
    · rw [ite_eq_right he]
      have hz : ⟪x t.1.1 t.1.2, x u.1.1 u.1.2⟫_ℂ = 0 := by
        by_cases hh : t.1.1 = u.1.1
        · have hi : t.1.2 ≠ u.1.2 := fun h ↦ he (Subtype.ext (Prod.ext hh h))
          dsimp [x]
          rw [hh, spectral_inner, ite_eq_right hi]
        · exact sector_orthogonal (block_mem _ _ _) (block_mem _ _ _) hh
      simp [f, inner_smul_left, inner_smul_right, hz]
  let T := Fin (Module.finrank ℂ (Register q) - Fintype.card I)
  let v : I ⊕ T → Register q := Sum.elim f fun _ ↦ 0
  have hc : Module.finrank ℂ (Register q) = Fintype.card (I ⊕ T) := by
    rw [Fintype.card_sum, Fintype.card_fin,
      Nat.add_sub_of_le hf.linearIndependent.fintype_card_le_finrank]
  have hv : Orthonormal ℂ ((Set.range Sum.inl).domRestrict v) := by
    let g : Set.range (Sum.inl : I → I ⊕ T) → I := fun t ↦ t.property.choose
    have hg (t : Set.range (Sum.inl : I → I ⊕ T)) : Sum.inl (g t) = t.val :=
      t.property.choose_spec
    have hi : Function.Injective g := fun t u h ↦
      Subtype.ext ((hg t).symm.trans ((congrArg Sum.inl h).trans (hg u)))
    convert hf.comp g hi using 1
    funext t
    change v t.val = f (g t)
    rw [← hg t]
    rfl
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hc hv
  have hb' (t : I) : b (.inl t) = f t := hb _ (Set.mem_range_self t)
  let S := Label q ⊕ T
  let g : I ⊕ T → EuclideanSpace ℂ (S × Fin K) :=
    Sum.elim (fun t ↦ tag (.inl t.1.1) (spectralBasis J t.1.1 t.1.2))
      (fun t ↦ tag (.inr t) (EuclideanSpace.basisFun (Fin K) ℂ 0))
  have hg : Orthonormal ℂ g := by
    rw [orthonormal_iff_ite]
    intro t u
    cases t with
    | inl t =>
      cases u with
      | inl u =>
        change ⟪tag (.inl t.1.1 : S) (spectralBasis J t.1.1 t.1.2),
          tag (.inl u.1.1) (spectralBasis J u.1.1 u.1.2)⟫_ℂ = _
        rw [tag_inner]
        by_cases h : t.1.1 = u.1.1
        · simp only [Sum.inl.injEq, h, ↓reduceIte,
            orthonormal_iff_ite.mp (spectralBasis J _).orthonormal]
          congr 1
          exact propext ⟨fun h' ↦ Subtype.ext (Prod.ext h h'), fun h' ↦ congrArg (·.1.2) h'⟩
        · simp [h, show t ≠ u from fun e ↦ h (congrArg (·.1.1) e)]
      | inr u => simp [g, tag_inner]
    | inr t =>
      cases u with
      | inl u => simp [g, tag_inner]
      | inr u =>
        by_cases h : t = u
        · subst u
          change ⟪tag (Sum.inr t : S) (EuclideanSpace.basisFun (Fin K) ℂ 0),
            tag (Sum.inr t : S) (EuclideanSpace.basisFun (Fin K) ℂ 0)⟫_ℂ = _
          rw [tag_inner, ite_eq_left rfl, ite_eq_left rfl]
          exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin K) ℂ).orthonormal 0 0).trans
            (ite_eq_left rfl)
        · have h' : (Sum.inr t : S) ≠ Sum.inr u := fun e ↦ h (Sum.inr.inj e)
          simp [g, tag_inner, h, h']
  let M := b.toBasis.constr ℂ g
  have hM (t : I ⊕ T) : M (b t) = g t := b.toBasis.constr_basis ℂ _ _
  have hMc : Orthonormal ℂ (M ∘ ⇑b.toBasis) := by
    simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis, hM] using hg
  let L : Register q →ₗᵢ[ℂ] EuclideanSpace ℂ (S × Fin K) :=
    M.isometryOfOrthonormal (v := b.toBasis) b.orthonormal hMc
  refine ⟨T, inferInstance, L, ?_⟩
  intro ψ i
  change L (x ψ i) = (r ψ i : ℂ) • tag (.inl ψ) (spectralBasis J ψ i)
  by_cases h : 0 < sectorEigenvalue J ψ i
  · let t : I := ⟨(ψ, i), h⟩
    have he : x ψ i = (r ψ i : ℂ) • b (.inl t) := by
      rw [hb']
      change x ψ i = (r ψ i : ℂ) • ((r ψ i : ℂ)⁻¹ • x ψ i)
      rw [smul_smul, mul_inv_cancel₀ (hr t), one_smul]
    have hLt : L (b (.inl t)) = g (.inl t) := hM _
    rw [he, map_smul, hLt]
    rfl
  · have he : r ψ i = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)
    have hx : x ψ i = 0 := norm_eq_zero.mp ((sector_norm J ψ i).trans he)
    rw [hx, he, map_zero, Complex.ofReal_zero, zero_smul]

/-- One finite decoder attains the polar block optimum on the full residue register. -/
theorem exists_fidelity_eq_polar [NeZero K] (J : Fin K → Register q) :
    ∃ (B : Type) (_ : Fintype B) (D : Decoder q K B), fidelity J D = polarFidelity J := by
  classical
  obtain ⟨T, _, L, hL⟩ := exists_polar_isometry J
  let S := Label q ⊕ T
  let r (ψ : Label q) (i : Fin K) := Real.sqrt (sectorEigenvalue J ψ i)
  let D := decoderOfIsometry L
  have ha (ψ : Label q) (i : Fin K) :
      basisAmp J D ψ i = EuclideanSpace.single (.inl ψ) (r ψ i : ℂ) := by
    ext e
    change ⟪rowLinear D e (spectralBasis J ψ i), block J ψ (spectralBasis J ψ i)⟫_ℂ = _
    rw [rowLinear_decoderOfIsometry, LinearMap.adjoint_inner_left]
    change ⟪tag e (spectralBasis J ψ i), L (block J ψ (spectralBasis J ψ i))⟫_ℂ = _
    rw [hL, inner_smul_right, tag_inner]
    by_cases h : e = Sum.inl ψ <;> simp [h, r]
  refine ⟨S, inferInstance, D, ?_⟩
  rw [fidelity_eq_sum, polarFidelity]
  congr 1
  apply Finset.sum_congr rfl
  intro ψ _
  rw [traceAmp_eq_sum]
  simp_rw [ha]
  have hs : (∑ i, EuclideanSpace.single (.inl ψ : S) (r ψ i : ℂ)) =
      EuclideanSpace.single (.inl ψ : S) (∑ i, (r ψ i : ℂ)) := by
    ext e
    by_cases h : e = Sum.inl ψ <;> simp [WithLp.ofLp_sum, h]
  rw [hs, EuclideanSpace.norm_sq_eq]
  simp [PiLp.single_apply, apply_ite, ← Complex.ofReal_sum, r]

/-- In dimension two the two squared singular values multiply to the sector Gram determinant. -/
theorem det_block_gram (J : Fin 2 → Register q) (ψ : Label q) :
    ((block J ψ).adjoint ∘ₗ block J ψ).det.re =
      sectorEigenvalue J ψ 0 * sectorEigenvalue J ψ 1 := by
  rw [(block J ψ).isSymmetric_adjoint_comp_self.det_eq_prod_eigenvalues (n := 2) (by simp),
    Fin.prod_univ_two]
  change ((sectorEigenvalue J ψ 0 : ℂ) * (sectorEigenvalue J ψ 1 : ℂ)).re = _
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- For a qubit the optimum exceeds one half by half the sum of the square roots
of the sector Gram determinants. -/
theorem polarFidelity_qubit (J : Fin 2 → Register q) (hJ : Orthonormal ℂ J) :
    polarFidelity J =
      1 / 2 + (∑ ψ : Label q, Real.sqrt ((block J ψ).adjoint ∘ₗ block J ψ).det.re) / 2 := by
  have hm : ∑ ψ : Label q, ∑ i, sectorEigenvalue J ψ i = 2 := by
    simp_rw [sum_sectorEigenvalue]
    rw [Finset.sum_comm]
    have h (i : Fin 2) : ∑ ψ : Label q, ‖part ψ (J i)‖ ^ 2 = 1 := by
      have he := congrArg Complex.re (inner_eq_sum (J i) (J i))
      rw [orthonormal_iff_ite.mp hJ i i, ite_eq_left rfl, Complex.one_re, Complex.re_sum] at he
      simp_rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact he.symm
    simp [h]
  have hψ (ψ : Label q) : (∑ i, Real.sqrt (sectorEigenvalue J ψ i)) ^ 2 =
      (∑ i, sectorEigenvalue J ψ i) +
        2 * Real.sqrt ((block J ψ).adjoint ∘ₗ block J ψ).det.re := by
    have h (i : Fin 2) : 0 ≤ sectorEigenvalue J ψ i := by
      rw [sectorEigenvalue_eq_norm_sq]
      exact sq_nonneg _
    rw [det_block_gram, Fin.sum_univ_two, Fin.sum_univ_two, Real.sqrt_mul (h 0)]
    nlinarith only [Real.sq_sqrt (h 0), Real.sq_sqrt (h 1)]
  simp_rw [polarFidelity, hψ, Finset.sum_add_distrib, hm, ← Finset.mul_sum]
  norm_num
  ring

/-- Entrywise perfect recovery has unit maximally entangled fidelity. -/
theorem fidelity_eq_one_of_recovers [NeZero K] {J : Fin K → Register q} {D : Decoder q K B}
    (h : Recovers J D) : fidelity J D = 1 := by
  have h' (i j : Fin K) : entry J D i j i j = 1 := (h i j i j).trans (ite_eq_left ⟨rfl, rfl⟩)
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simp [fidelity, h', pow_two, hK]

end TDCSG.Physics.QubitRecovery
