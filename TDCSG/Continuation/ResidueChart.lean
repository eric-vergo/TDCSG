/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BridgeAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope

/-!
# Analytic functions from scalar residues

A chart specifies a complex algebra, no topology on that algebra. A coordinate
generates the kernels of the scalar characters. Noninvertible translates fit in
an affine copy of the disk. Two divisions at each point yield differentiability.
-/

@[expose] public section

open Filter Metric Set Topology TDCSG.Continuation.Element

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

/-- Algebraic data on an open disk. The scale in the last condition may
depend on the element. No continuity of any function is assumed. -/
structure ResidueChart where
  center : ℂ
  radius : ℝ
  pos : 0 < radius
  A : Type
  [ring : CommRing A]
  [alg : Algebra ℂ A]
  Z : A
  nonunit : ∀ c ∈ ball center radius, ¬ IsUnit (Z - algebraMap ℂ A c)
  divide : ∀ c ∈ ball center radius, ∀ a : A,
    ∃ w : ℂ, Z - algebraMap ℂ A c ∣ a - algebraMap ℂ A w
  scale : ∀ a : A, ∃ u : ℂ, u ≠ 0 ∧ ∀ w : ℂ,
    ¬ IsUnit (a - algebraMap ℂ A w) → center + u * w ∈ ball center radius

attribute [instance] ResidueChart.ring ResidueChart.alg

namespace ResidueChart

variable (D : ResidueChart)

def disk := ball D.center D.radius

/-- The scalar remainder at an interior point, extended by zero elsewhere. -/
def value (a : D.A) (c : ℂ) : ℂ := by
  classical
  exact if h : c ∈ D.disk then (D.divide c h a).choose else 0

variable {c : ℂ}

theorem dvd_sub (a : D.A) (hc : c ∈ D.disk) :
    D.Z - algebraMap ℂ D.A c ∣ a - algebraMap ℂ D.A (D.value a c) := by
  rw [value, dite_eq_left hc]
  exact (D.divide c hc a).choose_spec

theorem value_eq {a : D.A} {w : ℂ} (hc : c ∈ D.disk)
    (h : D.Z - algebraMap ℂ D.A c ∣ a - algebraMap ℂ D.A w) : D.value a c = w := by
  by_contra hn
  apply D.nonunit c hc
  have he := _root_.dvd_sub h (D.dvd_sub a hc)
  rw [sub_sub_sub_cancel_left, ← map_sub] at he
  exact isUnit_of_dvd_unit he ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map _)

/-- The unique residue map is a character. -/
def character (hc : c ∈ D.disk) : D.A →ₐ[ℂ] ℂ where
  toFun a := D.value a c
  map_zero' := D.value_eq hc (by simp)
  map_one' := D.value_eq hc (by simp)
  map_add' a b := D.value_eq hc (by
    rw [map_add, add_sub_add_comm]
    exact dvd_add (D.dvd_sub a hc) (D.dvd_sub b hc))
  map_mul' a b := D.value_eq hc (by
    rw [map_mul, show a * b - _ =
      (a - algebraMap ℂ D.A (D.value a c)) * b +
        algebraMap ℂ D.A (D.value a c) * (b - algebraMap ℂ D.A (D.value b c)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (D.dvd_sub a hc) _)
      (dvd_mul_of_dvd_right (D.dvd_sub b hc) _))
  commutes' _ := D.value_eq hc (by simp)

@[simp] theorem character_Z (hc : c ∈ D.disk) : D.character hc D.Z = c :=
  D.value_eq hc dvd_rfl

theorem bound (a : D.A) : ∃ M : ℝ, ∀ z ∈ D.disk, ‖D.value a z‖ ≤ M := by
  obtain ⟨u, hu, h⟩ := D.scale a
  refine ⟨D.radius / ‖u‖, fun z hz ↦ ?_⟩
  have hm := h _ (not_isUnit_of_not_isUnit_dvd (D.nonunit z hz) (D.dvd_sub a hz))
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, mul_comm] at hm
  exact (le_div_iff₀ (norm_pos_iff.mpr hu)).mpr hm.le

theorem expansion {a q : D.A} (h : a - algebraMap ℂ D.A (D.value a c) =
    (D.Z - algebraMap ℂ D.A c) * q) {z : ℂ} (hz : z ∈ D.disk) :
    D.value a z - D.value a c = (z - c) * D.value q z := by
  have he := congrArg (D.character hz) h
  rw [map_sub, AlgHom.commutes, map_mul, map_sub, AlgHom.commutes, character_Z] at he
  exact he

/-- A single division gives continuity by the bound for its quotient. -/
theorem continuousAt (a : D.A) (hc : c ∈ D.disk) : ContinuousAt (D.value a) c := by
  obtain ⟨q, hq⟩ := D.dvd_sub a hc
  obtain ⟨M, hM⟩ := D.bound q
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun z ↦ ‖z - c‖ * M) (𝓝 c) (𝓝 0) := by
    simpa [Pi.mul_def] using ((continuousAt_id.sub continuousAt_const).norm.mul
      (continuousAt_const (y := M)) : ContinuousAt (fun z ↦ ‖z - c‖ * M) c).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  filter_upwards [isOpen_ball.eventually_mem hc] with z hz
  rw [D.expansion hq hz, norm_mul]
  exact mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _)

/-- Every quotient gives the same derivative, even with zero divisors in the ring. -/
theorem hasDerivAt {a q : D.A} (hc : c ∈ D.disk)
    (h : a - algebraMap ℂ D.A (D.value a c) = (D.Z - algebraMap ℂ D.A c) * q) :
    HasDerivAt (D.value a) (D.value q c) c := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply ((D.continuousAt q hc).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds hc)] with z hz hmem
  rw [slope_def_field, D.expansion h hmem, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)]

theorem analytic (a : D.A) : AnalyticOnNhd ℂ (D.value a) D.disk := by
  refine DifferentiableOn.analyticOnNhd (fun c hc ↦ ?_) isOpen_ball
  obtain ⟨q, hq⟩ := D.dvd_sub a hc
  exact (D.hasDerivAt hc hq).differentiableAt.differentiableWithinAt

private def extensions (s : Set ℂ) : Subalgebra ℂ (s → ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f s ∧ g = fun z : s ↦ f z}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  zero_mem' := ⟨0, fun _ _ ↦ analyticAt_const, rfl⟩
  one_mem' := ⟨1, fun _ _ ↦ analyticAt_const, rfl⟩
  algebraMap_mem' w := ⟨fun _ ↦ w, fun _ _ ↦ analyticAt_const, rfl⟩

variable {s : Set ℂ}

/-- The exceptional translates in the concrete algebra are exactly the values on the set. -/
private theorem nonunit_iff (a : extensions s) (w : ℂ) :
    ¬ IsUnit (a - algebraMap ℂ (extensions s) w) ↔ ∃ z : s, a.val z = w := by
  constructor
  · intro h
    by_contra! hn
    apply h
    let b := a - algebraMap ℂ (extensions s) w
    have hne (z : s) : b.val z ≠ 0 := sub_ne_zero.mpr (hn z)
    obtain ⟨f, hf, he⟩ := b.property
    have hfn (z : ℂ) (hz : z ∈ s) : f z ≠ 0 := by
      rw [he] at hne
      exact hne ⟨z, hz⟩
    have hi : b.val⁻¹ ∈ extensions s :=
      ⟨f⁻¹, fun z hz ↦ (hf z hz).inv (hfn z hz), by rw [he]; rfl⟩
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : extensions s)
      (Subtype.ext (funext fun z ↦ mul_inv_cancel₀ (hne z)))
  · rintro ⟨z, hz⟩ h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    have he : (a.val z - w) * b.val z = 1 := congrArg (fun g : extensions s ↦ g.val z) hb
    simp [hz] at he

private def coord (s : Set ℂ) : extensions s :=
  ⟨fun z ↦ z.val, id, fun _ _ ↦ analyticAt_id, rfl⟩

private theorem nonunit_coord (s : Set ℂ) (w : ℂ) :
    ¬ IsUnit (coord s - algebraMap ℂ (extensions s) w) ↔ w ∈ s := by
  rw [nonunit_iff]
  exact ⟨fun ⟨z, hz⟩ ↦ (show z.val = w from hz) ▸ z.property, fun hw ↦ ⟨⟨w, hw⟩, rfl⟩⟩

private theorem divide_coord {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f s) (c : ℂ) :
    coord s - algebraMap ℂ (extensions s) c ∣
      (⟨fun z ↦ f z, f, hf, rfl⟩ : extensions s) - algebraMap ℂ (extensions s) (f c) :=
  ⟨⟨fun z ↦ dslope f c z, dslope f c, hf.dslope c, rfl⟩,
    Subtype.ext (funext fun z ↦ (sub_smul_dslope f c z.val).symm)⟩

private theorem exists_scale (x : ℂ) {r : ℝ} (hr : 0 < r)
    (a : extensions (closedBall x r)) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ w : ℂ, ¬ IsUnit (a - algebraMap ℂ (extensions (closedBall x r)) w) →
      x + u * w ∈ ball x r := by
  obtain ⟨f, hf, he⟩ := a.property
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hf.continuousOn
  have hM' := (norm_nonneg _).trans (hM x (mem_closedBall_self hr.le))
  have hu : 0 < r / (M + 1) := by positivity
  refine ⟨↑(r / (M + 1)), by exact_mod_cast hu.ne', fun w hw ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (nonunit_iff a w).mp hw
  rw [he, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hu, div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : 0 < M + 1)).mpr
  exact mul_lt_mul_of_pos_left ((hM _ z.property).trans_lt (lt_add_one M)) hr

/-- One algebra represents all functions analytic on a neighbourhood of a closed disk.
The coordinate's noninvertible translates recover exactly that closed disk. -/
theorem exists_closedDisk (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ D : ResidueChart, D.disk = ball x r ∧
      (∀ c, ¬ IsUnit (D.Z - algebraMap ℂ D.A c) ↔ c ∈ closedBall x r) ∧
      ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall x r) → ∃ a : D.A, EqOn (D.value a) f D.disk := by
  let D : ResidueChart := {
    center := x
    radius := r
    pos := hr
    A := extensions (closedBall x r)
    Z := coord _
    nonunit := fun c hc ↦ (nonunit_coord _ c).mpr (ball_subset_closedBall hc)
    divide := by
      rintro c _ ⟨g, f, hf, rfl⟩
      exact ⟨_, divide_coord hf c⟩
    scale := exists_scale x hr }
  refine ⟨D, rfl, nonunit_coord _, fun f hf ↦ ?_⟩
  exact ⟨(⟨fun z ↦ f z, f, hf, rfl⟩ : extensions (closedBall x r)),
    fun z hz ↦ D.value_eq hz (divide_coord hf z)⟩

end ResidueChart

end

end TDCSG.Continuation.AnalyticPath
