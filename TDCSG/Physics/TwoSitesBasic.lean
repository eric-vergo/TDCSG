/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.SiteDecoderDiffuse

/-! # Two occupation projections on the diffuse window code -/

@[expose] public noncomputable section

open MeasureTheory Set
open TDCSG.Walls.OrbitMeter TDCSG.Physics.DiffuseWindow TDCSG.Physics.SiteDecoder
open scoped InnerProductSpace lp

namespace TDCSG.Physics.TwoSites

variable {ι : Type} [Fintype ι]

theorem site_commute (r : ι → ℝ) (z w : ℂ) :
    Commute (site r z) (site r w) := by
  refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun i ↦ Lp.ext ?_
  simp only [mul_apply_eq_comp]
  filter_upwards [site_ae r z (site r w f) i, site_ae r w f i,
    site_ae r w (site r z f) i, site_ae r z f i] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, mul_left_comm]

/-- The event that both physical sites, at zero and at `z`, are occupied. -/
def event (r : ι → ℝ) (z : ℂ) : Space ι →L[ℂ] Space ι :=
  site r z * site r 0

theorem event_selfAdjoint (r : ι → ℝ) (z : ℂ) : IsSelfAdjoint (event r z) := by
  rw [event, IsSelfAdjoint, star_mul, (site_selfAdjoint _ _).star_eq,
    (site_selfAdjoint _ _).star_eq, (site_commute r 0 z).eq]

theorem event_idem (r : ι → ℝ) (z : ℂ) : event r z * event r z = event r z := by
  rw [event, ← mul_assoc, mul_assoc (site r z) _ (site r z), (site_commute r 0 z).eq,
    ← mul_assoc, site_idem, mul_assoc, site_idem]

theorem event_ae (r : ι → ℝ) (z : ℂ) (f : Space ι) (i : ι) :
    ∀ᵐ x ∂volume, event r z f i x = ↑(value (r i) x 0 * value (r i) x z) * f i x := by
  filter_upwards [site_ae r z (site r 0 f) i, site_ae r 0 f i] with x h₁ h₂
  simp only [event, mul_apply_eq_comp, h₁, h₂, Complex.ofReal_mul, mul_left_comm,
    mul_assoc]

variable {r s : ℝ} {C : Code (pair r s)} {t z : ℂ}

/-- The joint occupation probability on a logical basis state. -/
def joint (C : Code (pair r s)) (z : ℂ) (k : Bool) : ℝ :=
  (⟪C.state k, event (pair r s) z (C.state k)⟫_ℂ).re

/-- Offsets accepted by both windows for physical separation `z`. -/
def overlap (r s : ℝ) (z : ℂ) : Set ℂ :=
  closedSublevel r ∩ (fun x ↦ z - x) ⁻¹' closedSublevel s

theorem isCompact_overlap (r s : ℝ) (z : ℂ) : IsCompact (overlap r s z) :=
  (isCompact_closedSublevel r).inter_right
    ((isClosed_closedSublevel s).preimage (continuous_const.sub continuous_id))

private theorem integral_windows (r s : ℝ) (z : ℂ) :
    ∫ x, window r x * window s (z - x) = volume.real (overlap r s z) := by
  have he (x : ℂ) :
      window r x * window s (z - x) = (overlap r s z).indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hr : x ∈ closedSublevel r <;> by_cases hs : z - x ∈ closedSublevel s <;>
      simp [overlap, window, indicator, hr, hs]
  simp_rw [he]
  exact integral_indicator_one (isCompact_overlap r s z).measurableSet

private theorem mask_origin (h : Swapped C t) (hrs : r ≤ s) (k i : Bool) (x : ℂ) :
    C.amp k i x ^ 2 * value (pair r s i) x 0 =
      if k = i then window r x /
        (volume.real (closedSublevel r) + volume.real (closedSublevel s)) else 0 := by
  rw [h k i, value, zero_sub, window_neg, div_mul_eq_mul_div]
  by_cases hki : k = i
  · have he : min (pair r s (!i)) (pair r s i) = r := by
      cases i <;> simp [pair, min_eq_left hrs, min_eq_right hrs]
    simp only [hki, ↓reduceIte, sub_zero, window_mul, he]
  · rw [ite_eq_right hki, ite_eq_right hki]
    by_cases hx : x ∈ closedSublevel (pair r s i)
    · simp [window, h.no_overlap i (!i) x hx]
    · simp [window, hx]

/-- The origin selects the smaller window. The second window is indexed by the basis state. -/
theorem joint_eq (h : Swapped C t) (hrs : r ≤ s) (z : ℂ) (k : Bool) :
    joint C z k = volume.real (overlap r (pair r s k) z) /
      (volume.real (closedSublevel r) + volume.real (closedSublevel s)) := by
  rw [joint, C.inner_multiply k k _ (fun i x ↦ value (pair r s i) x 0 * value (pair r s i) x z)
    (event_ae _ _ _), Complex.ofReal_re]
  simp_rw [← pow_two, ← mul_assoc, mask_origin h hrs k, Fintype.sum_bool]
  cases k <;> simp [div_mul_eq_mul_div, integral_div, integral_windows, value]

theorem joint_zero (C : Code (pair r s)) (k : Bool) : joint C 0 k = C.profile 0 := by
  simp [joint, event, site_idem, C.site_entry]

theorem event_channel (C : Code (pair r s)) (z : ℂ) :
    Channel (bit C.encoder (event (pair r s) z)) :=
  bit_channel C.encoder (event_selfAdjoint _ _) (event_idem _ _)

/-- A difference in the two probabilities rules out exact recovery when a
single binary register copies simultaneous occupation. -/
theorem not_restores {L η : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (h : joint C z false ≠ joint C z true)
    (D : Space Bool →ₗᵢ[ℂ] WithLp 2 (L × ℓ²(η, EuclideanSpace ℂ Bool))) :
    ¬ Restores (bit C.encoder (event (pair r s) z)) D := by
  intro hd
  obtain ⟨q, hq⟩ := hd.bit_scalar (event_selfAdjoint _ _) (event_idem _ _)
  have hk (k : Bool) : joint C z k = q.re := by
    have hb := hq (EuclideanSpace.basisFun Bool ℂ k) (EuclideanSpace.basisFun Bool ℂ k)
    rw [C.encoder_basis] at hb
    simpa [joint] using congrArg Complex.re hb
  exact h ((hk false).trans (hk true).symm)

end TDCSG.Physics.TwoSites
