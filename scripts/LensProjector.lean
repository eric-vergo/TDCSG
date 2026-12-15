/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! # Controls for confidence, prior basis choice and hit probabilities -/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Metric Set
open TDCSG.Five TDCSG.Five.Label TDCSG.Walls.OrbitMeter
open TDCSG.Physics.DiffuseWindow TDCSG.Physics.SiteDecoder
open TDCSG.Physics.SectorBound (density)
open scoped InnerProductSpace lp

namespace TDCSG.Physics.LensProjector.Controls

local notation "Q" => EuclideanSpace ℂ (Fin 2)
local notation "R" => criticalRadius 5

/-- Two sectors at the same radius cancel exactly in every two-site reading. -/
theorem repeated_radius (r : ℝ) {g : ℂ → ℂ} (hg : Integrable g volume)
    (hn : ¬ g =ᵐ[volume] 0) :
    ∃ f : Bool → ℂ → ℂ, (∀ i, Integrable (f i) volume) ∧ (¬ f true =ᵐ[volume] 0) ∧
      ∀ z w, read (fun _ ↦ r) f z w = 0 := by
  refine ⟨fun i ↦ if i then g else -g, ?_, hn, fun z w ↦ ?_⟩
  · rintro (_ | _)
    · exact hg.neg
    · exact hg
  · simp [read, integral_neg]

/-- The uniqueness test still works if a whole half-plane is erased, even when
reading only pairs separated by more than a prescribed distance. -/
theorem half_plane {ι : Type} [Fintype ι] {r : ι → ℝ} (hd : Function.Injective r)
    (hr : ∀ i, R < r i) {f : ι → ℂ → ℂ} (hf : ∀ i, Integrable (f i) volume) (L : ℝ)
    (hz : ∀ a b, weight a = 0 → weight b = 0 → 0 < (internal a).re → 0 < (internal b).re →
      L < dist (internal a) (internal b) → read r f (2 * proj a) (2 * proj b) = 0) :
    ∀ i, f i =ᵐ[volume] 0 := by
  have hE : ¬ RelativelyDense {z : ℂ | z.re ≤ 0} := by
    rintro ⟨B, _, h⟩
    obtain ⟨w, hw, hd⟩ := h ((B + 1 : ℝ) : ℂ)
    have he := (Complex.re_le_norm _).trans hd
    rw [Complex.sub_re, Complex.ofReal_re] at he
    exact (show w.re ≤ 0 from hw).not_gt (by linarith)
  exact eq_zero_of_read_zero hd hr hE (L := L) hf fun a b ha hb ↦
    hz a b ha.1 hb.1 (lt_of_not_ge ha.2) (lt_of_not_ge hb.2)

variable {r : Fin 2 → ℝ}

private theorem encoded_ae (C : Code r) (v : Q) (i : Fin 2) :
    ∀ᵐ x ∂volume, C.encoder v i x =
      v 0 * C.amp 0 i x + v 1 * C.amp 1 i x := by
  rw [C.encoder_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  filter_upwards [Lp.coeFn_add (v 0 • C.state 0 i) (v 1 • C.state 1 i),
    Lp.coeFn_smul (v 0) (C.state 0 i), Lp.coeFn_smul (v 1) (C.state 1 i),
    C.state_ae 0 i, C.state_ae 1 i] with x hx h₀ h₁ h₂ h₃
  simp only [hx, Pi.add_apply, h₀, h₁, Pi.smul_apply, smul_eq_mul, h₂, h₃]

/-- The balanced sum and difference of separated codewords have exactly the
same two-site probabilities. The basis in the confidence theorem matters. -/
theorem blind_basis (C : Code r) : ∃ v w, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫_ℂ = 0 ∧
    ∀ a b, yes r a b (C.encoder v) = yes r a b (C.encoder w) := by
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
  refine ⟨v, w, norm_smul_inv_norm hu, norm_smul_inv_norm ht, ?_, fun a b ↦ ?_⟩
  · have ho : ⟪u, t⟫_ℂ = 0 := by
      simp [u, t, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
    rw [show v = _ from rfl, show w = _ from rfl, inner_smul_left, inner_smul_right, ho,
      mul_zero, mul_zero]
  · rw [yes_eq_read, yes_eq_read]
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
    filter_upwards [encoded_ae C v i, encoded_ae C w i] with x hv hw
    simp only [density, hv, hw]
    rcases mul_eq_zero.mp (C.disjoint 0 1 (by decide) i x) with h | h <;>
      simp [h, v, w, hn, u, t]

private theorem large_kernel (M : ℝ) (hM : 0 < M) :
    ∃ u : ℂ → ℝ, Density u ∧ (∀ x, u x ≤ 1) ∧ M < ∫ x, u x := by
  let A := ball (0 : ℂ) (M + 1)
  let u := A.indicator (fun _ ↦ (1 : ℝ))
  have h : M < ∫ x, u x := by
    have hi : (∫ x, u x) = volume.real A := integral_indicator_one measurableSet_ball
    rw [hi, measureReal_def, show A = ball (0 : ℂ) (M + 1) from rfl, Complex.volume_ball,
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal]
    change M < (M + 1) ^ 2 * Real.pi
    nlinarith [mul_pos (show 0 < (M + 1) ^ 2 by positivity)
      (sub_pos.mpr Real.pi_gt_three)]
  have hc : HasCompactSupport u :=
    HasCompactSupport.intro (isCompact_closedBall 0 (M + 1)) fun _ hx ↦
      indicator_of_notMem (mt (@ball_subset_closedBall ℂ _ 0 (M + 1) _) hx) _
  refine ⟨u, ⟨measurable_const.indicator measurableSet_ball, hc,
    fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x, ?_, hM.trans h⟩,
    fun x ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) x, h⟩
  exact (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)

private theorem small_profile (hd : Function.Injective r) (hr : ∀ i, R < r i)
    {δ : ℝ} (hδ : 0 < δ) : ∃ C : Code r, ∀ z, C.profile z < δ := by
  obtain ⟨F, hF, _, h⟩ := common_density r hr Finset.univ
  choose g hg hc he using fun i ↦ h i (Finset.mem_univ _)
  let m := ∑ i, ∫ x, g i x
  have hm : 0 < m := Finset.sum_pos (fun i _ ↦ (hg i).positive) Finset.univ_nonempty
  obtain ⟨u, hu, hu₁, hmass⟩ := large_kernel (2 * (∫ x, F x) / (δ * m))
    (div_pos (mul_pos two_pos hF.positive) (mul_pos hδ hm))
  let k := fun i ↦ conv u (g i)
  have hk (i : Fin 2) : Density (k i) := (density_conv hu (hg i) (hc i)).1
  have heq (i : Fin 2) : conv (window (r i)) (k i) = conv u F := by
    have hi := density_window (hr i)
    rw [show k i = _ from rfl, ← conv_assoc hi hu (hg i) (hc i),
      conv_comm (window (r i)) u, conv_assoc hu hi (hg i) (hc i), he]
  obtain ⟨d, _, hsep⟩ := separate k hk
  let shift := fun i : Fin 2 ↦ (↑(i.val * d : ℝ) : ℂ)
  obtain ⟨C, hC⟩ := assemble hr hd k hk _ heq shift (· + ·)
    (fun i ↦ (Equiv.addLeft i).bijective)
    (fun i j hij l x ↦ hsep _ _ (fun e ↦ hij (add_right_cancel (Fin.val_injective e))) l x)
  have htotal : (∑ i, ∫ x, k i x) = (∫ x, u x) * m := by
    simp_rw [k, fun i ↦ integral_conv hu (hg i), ← Finset.mul_sum]
    rfl
  have hb (z : ℂ) : conv u F z ≤ ∫ x, F x := by
    rw [conv_comm, conv, convolution_mul]
    exact integral_mono_of_nonneg (.of_forall fun x ↦ mul_nonneg (hF.nonneg x) (hu.nonneg _))
      hF.integrable (.of_forall fun x ↦ mul_le_of_le_one_right (hF.nonneg _) (hu₁ _))
  refine ⟨C, fun z ↦ ?_⟩
  rw [← C.reading z 0]
  simp_rw [hC, htotal, div_mul_eq_mul_div, integral_div, integral_slide, heq]
  rw [← Finset.sum_div, div_lt_iff₀ (mul_pos hu.positive hm), Fin.sum_univ_two]
  have hlt := (div_lt_iff₀ (mul_pos hδ hm)).mp hmass
  linarith [hb (z - shift (0 + 0)), hb (z - shift (0 + 1))]

private theorem yes_le_profile (C : Code r) (a b : Label) {v : Q} (hv : ‖v‖ = 1) :
    yes r a b (C.encoder v) ≤ C.profile (2 * proj b) := by
  let ψ := site r (2 * proj b) (C.encoder v)
  have h : ‖ψ‖ ^ 2 = C.profile (2 * proj b) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), show ψ = _ from rfl,
      projection_inner (site_selfAdjoint _ _) (site_idem _ _), C.compress,
      inner_self_eq_norm_sq_to_K, hv]
    simp
  have he := sq_nonneg ‖ψ - site r (2 * proj a) ψ‖
  rw [norm_sub_sq (𝕜 := ℂ), ← projection_inner (site_selfAdjoint _ _) (site_idem _ _),
    inner_self_eq_norm_sq, h] at he
  change ‖site r (2 * proj a) ψ‖ ^ 2 ≤ _
  linarith

/-- Even for a fixed pair of distinct radii, every two-site probability on
every unit input can be arbitrarily small on the same code that has sharp
confidence one and exactly corrects every individual site bit. -/
theorem no_uniform_floor (hd : Function.Injective r) (hr : ∀ i, R < r i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Code r, (∀ z, Corrects (bit C.encoder (site r z)) (law (C.profile z))) ∧
      (∀ a b v, ‖v‖ = 1 → yes r a b (C.encoder v) < δ) ∧
      ∃ v w, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫_ℂ = 0 ∧
        ∀ E : Set ℂ, ¬ RelativelyDense E → ∀ L : ℝ,
          IsLUB (confidenceSet r (C.encoder v) (C.encoder w) E L) 1 := by
  obtain ⟨C, hC⟩ := small_profile hd hr hδ
  exact ⟨C, corrects_site C, fun a b _ hv ↦ (yes_le_profile C a b hv).trans_lt (hC _),
    confidence_lub hd hr C.encoder⟩

/-- Every qubit on radii four and five admits a copied occupation bit
outside an arbitrary crop defeating every isometric syndrome decoder. -/
theorem four_five (V : Q →ₗᵢ[ℂ] Space Bool) (B : ℝ) :
    ∃ a b, sampleOutside (closedBall 0 B) a ∧ sampleOutside (closedBall 0 B) b ∧ a ≠ b ∧
      B < dist (internal a) (internal b) ∧ Channel (bit V (event (pair 4 5) a b)) ∧
      ∀ {F η : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
        (D : Space Bool →ₗᵢ[ℂ] WithLp 2 (F × ℓ²(η, Q))),
        ¬ Restores (bit V (event (pair 4 5) a b)) D := by
  have hd : Function.Injective (pair 4 5) := by
    intro i j
    cases i <;> cases j <;> norm_num [pair]
  have hr : ∀ i, R < pair 4 5 i := by
    have h := TDCSG.Walls.StarModel.critical_lt_four
    rintro (_ | _)
    · exact h
    · exact h.trans (by norm_num [pair])
  exact exists_not_restores hd hr V
    (TDCSG.Walls.OrbitRow.not_relativelyDense_of_bounded isBounded_closedBall) B

#print axioms average_lower
#print axioms average_error
#print axioms positive_average
#print axioms surviving_pair
#print axioms closed_ae_strict
#print axioms compact_lens
#print axioms exists_lens
#print axioms read_lens
#print axioms read_single
#print axioms exists_positive_read
#print axioms eq_zero_of_read_zero
#print axioms exists_direction
#print axioms yes_nonneg
#print axioms yes_eq_read
#print axioms exists_likelihood
#print axioms exists_confidence
#print axioms confidence_lub
#print axioms event_selfAdjoint
#print axioms event_idem
#print axioms exists_non_scalar
#print axioms exists_not_restores
#print axioms repeated_radius
#print axioms half_plane
#print axioms blind_basis
#print axioms no_uniform_floor
#print axioms four_five

end TDCSG.Physics.LensProjector.Controls
