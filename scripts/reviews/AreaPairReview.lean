/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Independent controls for one-site capacity and two-site confidence -/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Metric Set
open TDCSG.Five TDCSG.Five.Label TDCSG.Walls.OrbitMeter
open TDCSG.Physics.DiffuseWindow (Code Space site)
open TDCSG.Physics.LensProjector
open TDCSG.Physics.SectorBound (density essentialSupport)
open TDCSG.Physics.SiteDecoder
open scoped InnerProductSpace lp

namespace TDCSG.Physics.AreaPairReview

local notation "Q" => EuclideanSpace ℂ (Fin 2)
local notation "R" => criticalRadius 5

/-- Arbitrarily large internal holes leave a physically dense set of single probes. -/
theorem dense_survivors {E : Set ℂ} (hE : ¬ RelativelyDense E) :
    Dense {z : ℂ | ∃ a : Label, sampleOutside E a ∧ 2 * proj a = z} := by
  refine dense_iff_inter_open.mpr fun U ho hn ↦ ?_
  obtain ⟨b, hb, -, hu⟩ := surviving_pair hE (a := 0) (by simp) ho hn
  exact ⟨2 * proj b, hu, b, hb, rfl⟩

/-- The sector capacity bound still holds when diagonal privacy is tested only
at surviving probes. The radii can repeat. -/
theorem capacity_after_erasure {I J : Type} [Fintype I] [Fintype J] {r : I → ℝ}
    (hr : ∀ i, R < r i) (V : EuclideanSpace ℂ J →ₗᵢ[ℂ] Space I)
    {E : Set ℂ} (hE : ¬ RelativelyDense E)
    (hcompact : ∀ k i, IsCompact (essentialSupport (density (V (EuclideanSpace.basisFun J ℂ k)) i)))
    (hsep : ∀ k l, k ≠ l → ∀ i,
      Disjoint (essentialSupport (density (V (EuclideanSpace.basisFun J ℂ k)) i))
        (essentialSupport (density (V (EuclideanSpace.basisFun J ℂ l)) i)))
    (hread : ∀ k l a, sampleOutside E a →
      ⟪V (EuclideanSpace.basisFun J ℂ k),
        site r (2 * proj a) (V (EuclideanSpace.basisFun J ℂ k))⟫_ℂ =
      ⟪V (EuclideanSpace.basisFun J ℂ l),
        site r (2 * proj a) (V (EuclideanSpace.basisFun J ℂ l))⟫_ℂ) :
    Fintype.card J ≤ Fintype.card I := by
  apply SectorBound.card_le_of_isometry_dense hr V (dense_survivors hE) hcompact hsep
  rintro k l _ ⟨a, ha, rfl⟩
  exact hread k l a ha

/-- Positive hits require a chord within some sector diameter in the physical plane,
even when the internal separation is arbitrarily large. -/
theorem hit_physical_bound {I : Type} [Fintype I] {r : I → ℝ} (hr : ∀ i, R < r i)
    {a b : Label} {ψ : Space I} (h : 0 < yes r a b ψ) :
    ∃ i, dist (2 * proj a) (2 * proj b) ≤ diam (strictSublevelClosure (r i)) := by
  let y := proj a + proj b
  let p := proj b - proj a
  have h₁ : y - p = 2 * proj a := by dsimp [y, p]; ring
  have h₂ : y + p = 2 * proj b := by dsimp [y, p]; ring
  rw [yes_eq_read, ← h₁, ← h₂, read_lens hr] at h
  obtain ⟨i, x, hx⟩ : ∃ i, (lens (r i) p).Nonempty := by
    by_contra hn
    have he (i : I) : lens (r i) p = ∅ := Set.not_nonempty_iff_eq_empty.mp (not_exists.mp hn i)
    simp [he] at h
  have hd := dist_le_diam_of_mem (isBounded_strictSublevelClosure (r i)) hx.1 hx.2
  refine ⟨i, ?_⟩
  rw [dist_eq_norm] at hd ⊢
  rwa [show 2 * proj a - 2 * proj b = x - p - (x + p) by dsimp [p]; ring]

variable {r : Fin 2 → ℝ}

private theorem density_state (C : Code r) (k i : Fin 2) :
    density (C.state k) i =ᵐ[volume] fun x ↦ C.amp k i x ^ 2 :=
  (C.state_ae k i).mono fun x hx ↦ by simp [density, hx]

/-- Either original logical letter of a separated two-sector code can be
favored, with the displacement chosen independently of the erasure. -/
theorem original_basis_likelihood (C : Code r) (k l : Fin 2) (hkl : k ≠ l)
    {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    ∃ a : Label, weight a = 0 ∧ L < ‖internal a‖ ∧
      ∀ E : Set ℂ, ¬ RelativelyDense E → ∃ b : Label,
        sampleOutside E b ∧ sampleOutside E (b + a) ∧
        yes r b (b + a) (C.state l) < ε * yes r b (b + a) (C.state k) := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image r
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)
  let f := fun j x ↦ ε * density (C.state k) j x - density (C.state l) j x
  have hf (j : Fin 2) : Integrable (f j) volume :=
    ((SectorBound.integrable_density _ j).const_mul ε).sub (SectorBound.integrable_density _ j)
  have hp : ¬ f i ≤ᵐ[volume] 0 := by
    intro hn
    have hz : (fun x ↦ C.amp k i x ^ 2) =ᵐ[volume] 0 := by
      filter_upwards [hn, density_state C k i, density_state C l i] with x hx hk hl
      rcases mul_eq_zero.mp (C.disjoint k l hkl i x) with h | h
      · simp [h]
      · change ε * density (C.state k) i x - density (C.state l) i x ≤ 0 at hx
        rw [hk, hl, h, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hx
        exact le_antisymm (nonpos_of_mul_nonpos_right hx hε) (sq_nonneg _)
    exact (C.positive i).ne' ((C.mass k i).symm.trans ((integral_congr_ae hz).trans (by simp)))
  obtain ⟨a, ha, hL, h⟩ := exists_positive_read C.distinct C.above (hf i) hp
    (fun j hj ↦ (hj.not_ge (hi j (Finset.mem_univ _))).elim) L
  refine ⟨a, ha, hL, fun E hE ↦ ?_⟩
  obtain ⟨b, hb, hba, hpos⟩ := h E hE
  refine ⟨b, hb, hba, ?_⟩
  let y := proj b + proj (b + a)
  let p := proj (b + a) - proj b
  have h₁ : y - p = 2 * proj b := by dsimp [y, p]; ring
  have h₂ : y + p = 2 * proj (b + a) := by dsimp [y, p]; ring
  rw [yes_eq_read, yes_eq_read, ← h₁, ← h₂, read_lens C.above, read_lens C.above]
  rw [← h₁, ← h₂, read_lens C.above] at hpos
  apply sub_pos.mp
  refine lt_of_lt_of_eq hpos ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [f]
  rw [integral_sub (((SectorBound.integrable_density _ j).comp_sub_left y).const_mul ε).integrableOn
    ((SectorBound.integrable_density _ j).comp_sub_left y).integrableOn, integral_const_mul]

private theorem encoded_ae (C : Code r) (v : Q) (i : Fin 2) :
    ∀ᵐ x ∂volume, C.encoder v i x = v 0 * C.amp 0 i x + v 1 * C.amp 1 i x := by
  rw [C.encoder_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  filter_upwards [Lp.coeFn_add (v 0 • C.state 0 i) (v 1 • C.state 1 i),
    Lp.coeFn_smul (v 0) (C.state 0 i), Lp.coeFn_smul (v 1) (C.state 1 i),
    C.state_ae 0 i, C.state_ae 1 i] with x hx h₀ h₁ ha hb
  simp only [hx, Pi.add_apply, h₀, h₁, Pi.smul_apply, smul_eq_mul, ha, hb]

/-- The balanced logical basis has posterior one half at every positive hit,
even on the separated code with the original-basis likelihood property. -/
theorem balanced_basis_half (C : Code r) :
    ∃ v w : Q, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫_ℂ = 0 ∧
      ∀ E L, confidenceSet r (C.encoder v) (C.encoder w) E L ⊆ {1 / 2} := by
  let u : Q := !₂[1, 1]
  let t : Q := !₂[1, -1]
  have hu : u ≠ 0 := by
    intro h
    simpa [u] using congrArg (fun v : Q ↦ v 0) h
  have ht : t ≠ 0 := by
    intro h
    simpa [t] using congrArg (fun v : Q ↦ v 0) h
  have hn : ‖u‖ = ‖t‖ := by simp [u, t, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  let v := (‖u‖ : ℂ)⁻¹ • u
  let w := (‖t‖ : ℂ)⁻¹ • t
  have ho : ⟪u, t⟫_ℂ = 0 := by
    simp [u, t, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  have hd (i : Fin 2) : density (C.encoder v) i =ᵐ[volume] density (C.encoder w) i := by
    filter_upwards [encoded_ae C v i, encoded_ae C w i] with x hv hw
    simp only [density, hv, hw]
    rcases mul_eq_zero.mp (C.disjoint 0 1 (by decide) i x) with h | h <;>
      simp [h, v, w, hn, u, t]
  refine ⟨v, w, norm_smul_inv_norm hu, norm_smul_inv_norm ht, ?_, ?_⟩
  · rw [show v = _ from rfl, show w = _ from rfl, inner_smul_left, inner_smul_right, ho,
      mul_zero, mul_zero]
  · rintro E L _ ⟨a, b, _, _, _, _, hpos, rfl⟩
    have he : yes r a b (C.encoder v) = yes r a b (C.encoder w) := by
      rw [yes_eq_read, yes_eq_read]
      exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae
        ((hd i).mono fun x hx ↦ by simp only [hx])
    rw [← he] at hpos ⊢
    change _ = (1 / 2 : ℝ)
    apply (div_eq_iff hpos.ne').2
    ring

/-- At the same sharp two-sector code, each single copied bit has a corrector
and a surviving joint bit defeats every isometric syndrome decoder. -/
theorem sharp_single_and_joint (C : Code r) {E : Set ℂ} (hE : ¬ RelativelyDense E) (L : ℝ) :
    (∀ z, Corrects (bit C.encoder (site r z)) (law (C.profile z))) ∧
    ∃ a b, sampleOutside E a ∧ sampleOutside E b ∧ a ≠ b ∧
      L < dist (internal a) (internal b) ∧ Channel (bit C.encoder (event r a b)) ∧
      ∀ {F η : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
        (D : Space (Fin 2) →ₗᵢ[ℂ] WithLp 2 (F × ℓ²(η, Q))),
        ¬ Restores (bit C.encoder (event r a b)) D :=
  ⟨corrects_site C, exists_not_restores C.distinct C.above C.encoder hE L⟩

#print axioms SectorBound.tsupport_conv
#print axioms SectorBound.card_le_at_extreme
#print axioms SectorBound.exists_sharp
#print axioms exists_lens
#print axioms eq_zero_of_read_zero
#print axioms exists_likelihood
#print axioms confidence_lub
#print axioms exists_not_restores
#print axioms dense_survivors
#print axioms capacity_after_erasure
#print axioms hit_physical_bound
#print axioms original_basis_likelihood
#print axioms balanced_basis_half
#print axioms sharp_single_and_joint

end TDCSG.Physics.AreaPairReview
