/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.LensProjectorDirection
public import TDCSG.Physics.LensProjectorRead
public import TDCSG.Physics.TwoSitesBasic

/-! # Two-site confidence for an arbitrary area qubit -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open TDCSG.Five TDCSG.Five.Label
open TDCSG.Physics.DiffuseWindow (Space site site_ae site_idem site_selfAdjoint value window)
open TDCSG.Physics.SectorBound (density integrable_density sum_integral_density)
open TDCSG.Physics.SiteDecoder
open scoped InnerProductSpace lp

namespace TDCSG.Physics.LensProjector

local notation "Q" => EuclideanSpace ℂ (Fin 2)

variable {ι : Type} [Fintype ι] {r : ι → ℝ}

/-- Probability of joint occupation for a unit input in the physical register. -/
def yes (r : ι → ℝ) (a b : Label) (ψ : Space ι) : ℝ :=
  ‖site r (2 * proj a) (site r (2 * proj b) ψ)‖ ^ 2

theorem yes_nonneg (r : ι → ℝ) (a b : Label) (ψ : Space ι) : 0 ≤ yes r a b ψ :=
  sq_nonneg _

/-- The joint hit probability reads the sector densities through two masks. -/
theorem yes_eq_read (r : ι → ℝ) (a b : Label) (ψ : Space ι) :
    yes r a b ψ = read r (density ψ) (2 * proj a) (2 * proj b) := by
  rw [yes, ← sum_integral_density]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [site_ae r (2 * proj a) (site r (2 * proj b) ψ) i,
    site_ae r (2 * proj b) ψ i] with x hx hy
  simp only [density, hx, hy, value, window, indicator, smul_eq_mul]
  split_ifs <;> simp

private theorem read_diff (hr : ∀ i, criticalRadius 5 < r i) (a b : Label)
    (ψ φ : Space ι) (ε : ℝ) :
    read r (fun i x ↦ ε * density ψ i x - density φ i x) (2 * proj a) (2 * proj b) =
      ε * yes r a b ψ - yes r a b φ := by
  let y := proj a + proj b
  let p := proj b - proj a
  rw [yes_eq_read, yes_eq_read, show 2 * proj a = y - p by dsimp [y, p]; ring,
    show 2 * proj b = y + p by dsimp [y, p]; ring, read_lens hr, read_lens hr,
    read_lens hr, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sub (((integrable_density ψ i).comp_sub_left y).const_mul ε).integrableOn
    ((integrable_density φ i).comp_sub_left y).integrableOn, integral_const_mul]

/-- A fixed logical pair has arbitrarily large likelihood ratios. The probe
displacement can be fixed before the erasure. Only its base point must adapt. -/
theorem exists_likelihood (hd : Function.Injective r) (hr : ∀ i, criticalRadius 5 < r i)
    (V : Q →ₗᵢ[ℂ] Space ι) :
    ∃ v w, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫_ℂ = 0 ∧
      ∀ ε > (0 : ℝ), ∀ L : ℝ, ∃ a : Label, weight a = 0 ∧ L < ‖internal a‖ ∧
        ∀ E : Set ℂ, ¬ RelativelyDense E → ∃ b : Label,
          sampleOutside E b ∧ sampleOutside E (b + a) ∧
          yes r b (b + a) (V w) < ε * yes r b (b + a) (V v) := by
  obtain ⟨i, v, w, hv, hw, ho, ht, hp⟩ := exists_direction V r
  refine ⟨v, w, hv, hw, ho, fun ε hε L ↦ ?_⟩
  let f := fun j x ↦ ε * density (V v) j x - density (V w) j x
  have hi : Integrable (f i) volume :=
    ((integrable_density _ i).const_mul ε).sub (integrable_density _ i)
  have hz (j : ι) (hj : r i < r j) : f j =ᵐ[volume] 0 := by
    filter_upwards [ht j hj v, ht j hj w] with x hx hy
    simp [f, hx, hy]
  obtain ⟨a, ha, hL, he⟩ := exists_positive_read hd hr hi (hp ε hε) hz L
  refine ⟨a, ha, hL, fun E hE ↦ ?_⟩
  obtain ⟨b, hb, hba, hu⟩ := he E hE
  rw [show f = _ from rfl, read_diff hr, sub_pos] at hu
  exact ⟨b, hb, hba, hu⟩

/-- The two sites are distinct and survive the erasure, with separation
above the requested lower bound. The final ratio is the equal-prior
posterior probability of the first input conditional on the hit. -/
theorem exists_confidence (hd : Function.Injective r) (hr : ∀ i, criticalRadius 5 < r i)
    (V : Q →ₗᵢ[ℂ] Space ι) :
    ∃ v w, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫_ℂ = 0 ∧
      ∀ ε > (0 : ℝ), ∀ L : ℝ, ∀ E : Set ℂ, ¬ RelativelyDense E → ∃ a b,
        sampleOutside E a ∧ sampleOutside E b ∧ a ≠ b ∧ L < dist (internal a) (internal b) ∧
        0 < yes r a b (V v) ∧ yes r a b (V w) < ε * yes r a b (V v) ∧
        1 / (1 + ε) < yes r a b (V v) / (yes r a b (V v) + yes r a b (V w)) := by
  obtain ⟨v, w, hv, hw, ho, h⟩ := exists_likelihood hd hr V
  refine ⟨v, w, hv, hw, ho, fun ε hε L E hE ↦ ?_⟩
  obtain ⟨a, _, hL, ha⟩ := h ε hε (max L 0)
  obtain ⟨b, hb, hba, hu⟩ := ha E hE
  have hd' : max L 0 < dist (internal b) (internal (b + a)) := by
    rw [internal_add, dist_self_add_right]
    exact hL
  have hn : b ≠ b + a := fun he ↦ (lt_of_le_of_lt (le_max_right L 0) hd').ne
    (dist_eq_zero.mpr (congrArg internal he)).symm
  have hw' := yes_nonneg r b (b + a) (V w)
  have hv' : 0 < yes r b (b + a) (V v) :=
    pos_of_mul_pos_right (hw'.trans_lt hu) hε.le
  refine ⟨b, b + a, hb, hba, hn, (le_max_left L _).trans_lt hd', hv', hu, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (add_pos_of_pos_of_nonneg hv' hw')]
  linarith

/-- Equal-prior posterior probabilities from positive-probability hits. -/
def confidenceSet (r : ι → ℝ) (ψ φ : Space ι) (E : Set ℂ) (L : ℝ) : Set ℝ :=
  {p | ∃ a b, sampleOutside E a ∧ sampleOutside E b ∧ a ≠ b ∧
    L < dist (internal a) (internal b) ∧ 0 < yes r a b ψ + yes r a b φ ∧
    p = yes r a b ψ / (yes r a b ψ + yes r a b φ)}

/-- The sharp confidence bound is one. Attainment is not required. -/
theorem confidence_lub (hd : Function.Injective r) (hr : ∀ i, criticalRadius 5 < r i)
    (V : Q →ₗᵢ[ℂ] Space ι) :
    ∃ v w, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫_ℂ = 0 ∧
      ∀ E : Set ℂ, ¬ RelativelyDense E → ∀ L : ℝ,
        IsLUB (confidenceSet r (V v) (V w) E L) 1 := by
  obtain ⟨v, w, hv, hw, ho, h⟩ := exists_confidence hd hr V
  refine ⟨v, w, hv, hw, ho, fun E hE L ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨a, b, _, _, _, _, hu, rfl⟩
    exact (div_le_one hu).mpr (le_add_of_nonneg_right (yes_nonneg _ _ _ _))
  · intro p hp
    by_contra! hlt
    have hε := sub_pos.mpr hlt
    obtain ⟨a, b, ha, hb, hn, hl, hu, _, hq⟩ := h _ hε L E hE
    have hp' := hp (show _ ∈ confidenceSet r (V v) (V w) E L from
      ⟨a, b, ha, hb, hn, hl, add_pos_of_pos_of_nonneg hu (yes_nonneg _ _ _ _), rfl⟩)
    have he : 1 / (1 + (1 - p)) < p := hq.trans_le hp'
    rw [div_lt_iff₀ (by positivity)] at he
    nlinarith [sq_nonneg (1 - p)]

/-- Projector for simultaneous occupation of two labelled sites. -/
def event (r : ι → ℝ) (a b : Label) : Space ι →L[ℂ] Space ι :=
  site r (2 * proj a) * site r (2 * proj b)

theorem event_selfAdjoint (r : ι → ℝ) (a b : Label) : IsSelfAdjoint (event r a b) := by
  rw [event, IsSelfAdjoint, star_mul, (site_selfAdjoint _ _).star_eq,
    (site_selfAdjoint _ _).star_eq, (TwoSites.site_commute _ _ _).eq]

theorem event_idem (r : ι → ℝ) (a b : Label) : event r a b * event r a b = event r a b := by
  rw [event, ← mul_assoc, mul_assoc (site r _) _ (site r _),
    (TwoSites.site_commute r (2 * proj b) (2 * proj a)).eq,
    ← mul_assoc, site_idem, mul_assoc, site_idem]

/-- Copying just the joint occupation bit fails the scalar compression test. -/
theorem exists_non_scalar (hd : Function.Injective r) (hr : ∀ i, criticalRadius 5 < r i)
    (V : Q →ₗᵢ[ℂ] Space ι) {E : Set ℂ} (hE : ¬ RelativelyDense E) (L : ℝ) :
    ∃ a b, sampleOutside E a ∧ sampleOutside E b ∧ a ≠ b ∧
      L < dist (internal a) (internal b) ∧
      ¬ ∃ c : ℂ, ∀ v w, ⟪V v, event r a b (V w)⟫_ℂ = c * ⟪v, w⟫_ℂ := by
  obtain ⟨v, w, hv, hw, _, h⟩ := exists_confidence hd hr V
  obtain ⟨a, b, ha, hb, hn, hl, _, hu, _⟩ := h 1 one_pos L E hE
  refine ⟨a, b, ha, hb, hn, hl, ?_⟩
  rintro ⟨c, hc⟩
  have he (u : Q) (hn : ‖u‖ = 1) : yes r a b (V u) = c.re := by
    change ‖event r a b (V u)‖ ^ 2 = _
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), projection_inner (event_selfAdjoint _ _ _)
      (event_idem _ _ _), hc, inner_self_eq_norm_sq_to_K, hn]
    simp
  exact hu.ne (by rw [he v hv, he w hw, one_mul])

/-- For the same surviving probes, no isometric decoder with an arbitrary
syndrome space restores every logical state after the bit is copied out. -/
theorem exists_not_restores (hd : Function.Injective r) (hr : ∀ i, criticalRadius 5 < r i)
    (V : Q →ₗᵢ[ℂ] Space ι) {E : Set ℂ} (hE : ¬ RelativelyDense E) (L : ℝ) :
    ∃ a b, sampleOutside E a ∧ sampleOutside E b ∧ a ≠ b ∧
      L < dist (internal a) (internal b) ∧ Channel (bit V (event r a b)) ∧
      ∀ {F η : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
        (D : Space ι →ₗᵢ[ℂ] WithLp 2 (F × ℓ²(η, Q))), ¬ Restores (bit V (event r a b)) D := by
  obtain ⟨a, b, ha, hb, hn, hl, h⟩ := exists_non_scalar hd hr V hE L
  have hs := event_selfAdjoint r a b
  have hi := event_idem r a b
  exact ⟨a, b, ha, hb, hn, hl, bit_channel V hs hi, fun _ hd' ↦ h (hd'.bit_scalar hs hi)⟩

end TDCSG.Physics.LensProjector
