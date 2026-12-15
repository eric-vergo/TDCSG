/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.DiffuseWindow
public import TDCSG.Walls.OrbitRowMenu
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Finite occupation measurements on diffuse area states

An event is a subset of a finite Boolean cube. The corresponding operator
on the full area space multiplies by the indicator of its inverse image.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open TDCSG.Five TDCSG.Five.Label TDCSG.CriticalRadius TDCSG.Walls.OrbitRow
open TDCSG.Walls.OrbitMeter TDCSG.Physics.DiffuseWindow
open scoped InnerProductSpace

namespace TDCSG.Physics.ObservationMenu

variable {n : ℕ} {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ]

/-- A complex input register. -/
abbrev K (κ : Type) := EuclideanSpace ℂ κ

open scoped Classical in
/-- The occupation tests in the aligned chart. -/
def bits (z : Fin n → Label) (r : ℝ) (x : ℂ) (j : Fin n) : Bool :=
  decide (2 * proj (z j) - x ∈ closedSublevel r)

/-- Allowed menus avoid the erased internal coordinates. -/
def Outside (z : Fin n → Label) (E : Set ℂ) : Prop :=
  ∀ j, weight (z j) = 0 ∧ internal (z j) ∉ E

/-- The matrix element of a finite occupation event. -/
def response (r : ι → ℝ) (z : Fin n → Label) (B : Set (Fin n → Bool)) (v w : Space ι) : ℂ :=
  ∑ i, ∫ x, (bits z (r i) ⁻¹' B).indicator (fun u ↦ ⟪v i u, w i u⟫_ℂ) x

/-- A finite family of positive effects adding to the identity. -/
def IsPOVM (M : α → K κ →L[ℂ] K κ) : Prop := (∀ a, (M a).IsPositive) ∧ ∑ a, M a = 1

/-- Each single occupation and each single radius sector is scalar on the input. -/
def Private (r : ι → ℝ) (V : K κ →ₗᵢ[ℂ] Space ι) : Prop :=
  (∀ z, ∃ p ∈ Icc (0 : ℝ) 1, ∀ v w, ⟪V v, site r z (V w)⟫_ℂ = (p : ℂ) * ⟪v, w⟫_ℂ) ∧
    ∀ i, ∃ p ∈ Ioc (0 : ℝ) 1, ∀ v w, ⟪V v i, V w i⟫_ℂ = (p : ℂ) * ⟪v, w⟫_ℂ

/-- Finite occupation readout, followed by a deterministic outcome map. -/
def Measures (r : ι → ℝ) (E : Set ℂ) (V : K κ →ₗᵢ[ℂ] Space ι)
    (M : α → K κ →L[ℂ] K κ) : Prop :=
  ∃ n : ℕ, ∃ z : Fin n → Label, Outside z E ∧
    ∃ d : (Fin n → Bool) → α, ∀ a v w, response r z (d ⁻¹' {a}) (V v) (V w) = ⟪v, M a w⟫_ℂ

/-- A surviving bit is exactly the occupancy of its internal coordinate. -/
theorem Outside.bit_iff {z : Fin n → Label} {E : Set ℂ} (hz : Outside z E)
    (r : ℝ) (x : ℂ) (j : Fin n) :
    bits z r x j = true ↔ internal (z j) ∈ row r x \ E := by
  simp [bits, internal_mem_row_iff (hz j).1, (hz j).2]

theorem measurable_bits (z : Fin n → Label) (r : ℝ) : Measurable (bits z r) := by
  refine Measurable.of_eval fun j ↦ measurable_to_bool ?_
  simpa [bits, preimage] using
    (isClosed_closedSublevel r).measurableSet.preimage
      (measurable_const.sub measurable_id : Measurable fun x ↦ 2 * proj (z j) - x)

theorem measurable_event (z : Fin n → Label) (r : ℝ) (B : Set (Fin n → Bool)) :
    MeasurableSet (bits z r ⁻¹' B) :=
  (measurable_bits z r) (Set.toFinite B).measurableSet

variable (r : ι → ℝ) (z : Fin n → Label) (B : Set (Fin n → Bool))

omit [Fintype ι] in
theorem response_integrable (v w : Space ι) (i : ι) :
    Integrable ((bits z (r i) ⁻¹' B).indicator (fun x ↦ ⟪v i x, w i x⟫_ℂ)) volume :=
  (L2.integrable_inner (𝕜 := ℂ) (v i) (w i)).indicator (measurable_event z _ B)

def mask (f : Space ι) : Space ι :=
  WithLp.toLp 2 fun i ↦
    ((Lp.memLp (f i)).indicator (measurable_event z (r i) B).nullMeasurableSet).toLp _

omit [Fintype ι] in
theorem mask_ae (f : Space ι) (i : ι) :
    ∀ᵐ x ∂volume, mask r z B f i x = (bits z (r i) ⁻¹' B).indicator (f i) x :=
  ((Lp.memLp (f i)).indicator (measurable_event z (r i) B).nullMeasurableSet).coeFn_toLp

def maskLinear : Space ι →ₗ[ℂ] Space ι where
  toFun := mask r z B
  map_add' f g := by
    refine PiLp.ext fun i ↦ Lp.ext ?_
    change ⇑(mask r z B (f + g) i) =ᵐ[volume] ⇑(mask r z B f i + mask r z B g i)
    filter_upwards [mask_ae r z B (f + g) i, Lp.coeFn_add (f i) (g i),
      Lp.coeFn_add (mask r z B f i) (mask r z B g i),
      mask_ae r z B f i, mask_ae r z B g i] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₃, Pi.add_apply, h₄, h₅]
    by_cases hx : bits z (r i) x ∈ B <;> simp only [mem_preimage, indicator, hx,
      ↓reduceIte, PiLp.add_apply, h₂, Pi.add_apply, add_zero]
  map_smul' c f := by
    refine PiLp.ext fun i ↦ Lp.ext ?_
    change ⇑(mask r z B (c • f) i) =ᵐ[volume] ⇑(c • mask r z B f i)
    filter_upwards [mask_ae r z B (c • f) i, Lp.coeFn_smul c (f i),
      Lp.coeFn_smul c (mask r z B f i), mask_ae r z B f i] with x h₁ h₂ h₃ h₄
    by_cases hx : bits z (r i) x ∈ B <;> simp [h₁, h₃, h₄, hx, h₂]

/-- The joint event as a bounded operator on the whole physical register. -/
def event : Space ι →L[ℂ] Space ι :=
  (maskLinear r z B).mkContinuous 1 fun f ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (Lp.norm_le_norm_of_ae_le ?_) _
    filter_upwards [mask_ae r z B f i] with x hx
    change ‖mask r z B f i x‖ ≤ ‖f i x‖
    rw [hx]
    exact norm_indicator_le_norm_self _ _

theorem event_ae (f : Space ι) (i : ι) :
    ∀ᵐ x ∂volume, event r z B f i x = (bits z (r i) ⁻¹' B).indicator (f i) x :=
  mask_ae _ _ _ _ _

theorem response_eq_inner (v w : Space ι) :
    response r z B v w = ⟪v, event r z B w⟫_ℂ := by
  rw [response, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [event_ae r z B w i] with x hx
  by_cases h : bits z (r i) x ∈ B <;> simp [hx, h]

theorem event_inter (D : Set (Fin n → Bool)) :
    event r z B * event r z D = event r z (B ∩ D) := by
  refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun i ↦ Lp.ext ?_
  rw [mul_apply_eq_comp]
  filter_upwards [event_ae r z B (event r z D f) i, event_ae r z D f i,
    event_ae r z (B ∩ D) f i] with x h₁ h₂ h₃
  by_cases hb : bits z (r i) x ∈ B <;> by_cases hd : bits z (r i) x ∈ D <;>
    simp [h₁, h₂, h₃, hb, hd]

theorem event_idem : event r z B * event r z B = event r z B := by
  rw [event_inter, inter_self]

theorem event_selfAdjoint : IsSelfAdjoint (event r z B) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪event r z B f, g⟫_ℂ = ⟪f, event r z B g⟫_ℂ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [event_ae r z B f i, event_ae r z B g i] with x hf hg
  by_cases h : bits z (r i) x ∈ B <;> simp [hf, hg, h]

theorem event_isPositive : (event r z B).IsPositive := by
  have h := ContinuousLinearMap.isPositive_adjoint_comp_self (event r z B)
  have he := (event_selfAdjoint r z B).star_eq
  rw [ContinuousLinearMap.star_eq_adjoint] at he
  rw [he] at h
  change (event r z B * event r z B).IsPositive at h
  rwa [event_idem] at h

/-- Keeping just the true value of one bit gives the original site projection. -/
theorem event_bit (j : Fin n) :
    event r z {b | b j = true} = site r (2 * proj (z j)) := by
  refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [event_ae r z {b | b j = true} f i,
    site_ae r (2 * proj (z j)) f i] with x hx hy
  by_cases h : 2 * proj (z j) - x ∈ closedSublevel (r i) <;>
    simp [hx, hy, bits, h, value, window]

end TDCSG.Physics.ObservationMenu
