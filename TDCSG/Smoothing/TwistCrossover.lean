/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Two radii on a potential contour

The two tails include their letter weights. At a fixed exterior level of potential
`V`, the fast fraction is `h` and the positive speeds divided by `V` are `A` and `B`.
The angle runs over the upper semicircle. Reflection gives the other half.
-/

@[expose] public section

open Real Set

namespace TDCSG.Smoothing.TwistCrossover

/-- Both squared radii determine the abscissa and the squared height. The determinant
of the map to squared radii gives the area factor on each half of the plane. -/
theorem two_circles (x y : ℝ) :
    let t := x ^ 2 + y ^ 2
    let s := (x - 1) ^ 2 + y ^ 2
    (1 + t - s) / 2 = x ∧
    t - ((1 + t - s) / 2) ^ 2 = y ^ 2 ∧
    (2 * x) * (2 * y) - (2 * y) * (2 * (x - 1)) = 4 * y := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- The signed Jacobian of the potential level and fast fraction in the two squared
radii. Here `P` and `Q` are the two weighted tails and their negative derivatives
are the weighted angular speeds. -/
theorem level_jacobian {P Q : ℝ → ℝ} {t s α a b : ℝ}
    (hP : HasDerivAt P (-a) t) (hQ : HasDerivAt Q (-b) s)
    (hV : 0 < P t + Q s) (hα : 0 < α) :
    let u := fun x y ↦ -log (P x + Q y) / α
    let h := fun x y ↦ Q y / (P x + Q y)
    deriv (fun x ↦ u x s) t * deriv (h t) s -
      deriv (u t) s * deriv (fun x ↦ h x s) t =
        -(a * b) / (α * (P t + Q s) ^ 2) := by
  have h₀ := hP.add_const (Q s)
  have h₁ := hQ.const_add (P t)
  have hu₀ := ((h₀.log hV.ne').neg.div_const α).deriv
  have hu₁ := ((h₁.log hV.ne').neg.div_const α).deriv
  have hh₀ := ((hasDerivAt_const t (Q s)).div h₀ hV.ne').deriv
  have hh₁ := (hQ.div h₁ hV.ne').deriv
  dsimp
  erw [hu₀, hu₁, hh₀, hh₁]
  field_simp
  ring

/-- Eliminate the unknown angular derivative of the first squared radius. The derivative
of the second squared radius is `k * dt + 2 * y` with `k` its radial partial derivative. -/
theorem fraction_deriv {h : ℝ → ℝ} {θ A B k y dt : ℝ}
    (h₀ : HasDerivAt (fun x ↦ 1 - h x) (-A * dt) θ)
    (h₁ : HasDerivAt h (-B * (k * dt + 2 * y)) θ)
    (hw : 0 < A + k * B) :
    HasDerivAt h (-2 * y * A * B / (A + k * B)) θ := by
  have he := h₀.unique (h₁.const_sub 1)
  have hh : -B * (k * dt + 2 * y) = -2 * y * A * B / (A + k * B) := by
    rw [eq_div_iff hw.ne']
    linear_combination k * B * he
  rwa [← hh]

/-- Upper-contour substitution with doubled variance integrand.
The input derivatives are of the two normalized tail contributions. Only the
interior of the angular interval is needed, even at a collinear end. -/
theorem diffusion_eq {α V p q : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    {h A B y k dt : ℝ → ℝ} (hc : ContinuousOn h (uIcc 0 π))
    (h₀ : ∀ θ ∈ Ioo 0 π, HasDerivAt (fun x ↦ 1 - h x) (-A (h θ) * dt θ) θ)
    (h₁ : ∀ θ ∈ Ioo 0 π, HasDerivAt h (-B (h θ) * (k θ * dt θ + 2 * y (h θ))) θ)
    (hw : ∀ θ ∈ Ioo 0 π, 0 < A (h θ) + k θ * B (h θ))
    (hpos : ∀ θ ∈ Ioo 0 π, 0 < A (h θ) * B (h θ) * y (h θ)) :
    (∫ θ in (0 : ℝ)..π, 2 * (α / (A (h θ) + k θ * B (h θ))) * (q / (2 * p)) *
      (-2 * y (h θ) * A (h θ) * B (h θ) * V / (α * q)) ^ 2) =
    (2 * V ^ 2 / (α * p * q)) * ∫ v in h π..h 0, A v * B v * y v := by
  let j := fun θ ↦ -2 * y (h θ) * A (h θ) * B (h θ) / (A (h θ) + k θ * B (h θ))
  have hd : ∀ θ ∈ Ioo (min 0 π) (max 0 π), HasDerivAt h (j θ) θ := by
    rw [min_eq_left pi_pos.le, max_eq_right pi_pos.le]
    exact fun θ hθ ↦ fraction_deriv (h₀ θ hθ) (h₁ θ hθ) (hw θ hθ)
  have hn : ∀ θ ∈ Ioo (min 0 π) (max 0 π), j θ ≤ 0 := by
    rw [min_eq_left pi_pos.le, max_eq_right pi_pos.le]
    intro θ hθ
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hpos θ hθ]) (hw θ hθ).le
  rw [intervalIntegral.integral_symm (h 0) (h π),
    ← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos hc hd hn,
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le pi_pos.le
  intro θ hθ
  dsimp [j]
  have hden := hw θ hθ
  field_simp

/-- Strict monotonicity and nonvanishing of the transformed integral. Continuity
and nonnegativity of the fraction weight are needed only on the realizable interval. -/
theorem fraction_strictAntiOn_and_integral_pos
    {h A B y k dt : ℝ → ℝ} (hc : ContinuousOn h (Icc 0 π))
    (h₀ : ∀ θ ∈ Ioo 0 π, HasDerivAt (fun x ↦ 1 - h x) (-A (h θ) * dt θ) θ)
    (h₁ : ∀ θ ∈ Ioo 0 π, HasDerivAt h (-B (h θ) * (k θ * dt θ + 2 * y (h θ))) θ)
    (hw : ∀ θ ∈ Ioo 0 π, 0 < A (h θ) + k θ * B (h θ))
    (hpos : ∀ θ ∈ Ioo 0 π, 0 < A (h θ) * B (h θ) * y (h θ))
    (hf : ContinuousOn (fun v ↦ A v * B v * y v) (Icc (h π) (h 0)))
    (hn : ∀ v ∈ Icc (h π) (h 0), 0 ≤ A v * B v * y v) :
    StrictAntiOn h (Icc 0 π) ∧ 0 < ∫ v in h π..h 0, A v * B v * y v := by
  have ha : StrictAntiOn h (Icc 0 π) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) hc
    rw [interior_Icc]
    intro θ hθ
    rw [(fraction_deriv (h₀ θ hθ) (h₁ θ hθ) (hw θ hθ)).deriv]
    exact div_neg_of_neg_of_pos (by linarith [hpos θ hθ]) (hw θ hθ)
  have hl : (0 : ℝ) ∈ Icc 0 π := left_mem_Icc.mpr pi_pos.le
  have hr : π ∈ Icc 0 π := right_mem_Icc.mpr pi_pos.le
  have hm : π / 2 ∈ Ioo 0 π := ⟨half_pos pi_pos, half_lt_self pi_pos⟩
  have hm' := Ioo_subset_Icc_self hm
  refine ⟨ha, intervalIntegral.integral_pos (ha hl hr pi_pos) hf
    (fun v hv ↦ hn v (Ioc_subset_Icc_self hv)) ?_⟩
  exact ⟨h (π / 2), ⟨(ha hm' hr hm.2).le, (ha hl hm' hm.1).le⟩, hpos _ hm⟩

/-- Factorization at the inner tangency. The positive part gives the squared ordinate in
the two-circle domain and zero outside. -/
theorem height_factor (r s : ℝ) :
    let z := s - (r - 1) ^ 2
    r ^ 2 - ((1 + r ^ 2 - s) / 2) ^ 2 = z * (r - z / 4) := by
  dsimp
  ring

/-- Sharp support cutoff on a realizable exponential contour. The fraction `h`
cannot exceed the exponential of the signed gap times the fast rate. -/
theorem fraction_le_exp_gap {R r S β h : ℝ} (hR : 1 ≤ R) (hr : R ≤ r)
    (hβ : 0 < β) (hh : 0 < h) (hs : (r - 1) ^ 2 ≤ S - log h / β) :
    h ≤ exp (β * (S - (R - 1) ^ 2)) := by
  apply (log_le_iff_le_exp hh).mp
  have hsq : (R - 1) ^ 2 ≤ (r - 1) ^ 2 := by gcongr
  have hlog : log h / β ≤ S - (R - 1) ^ 2 := by linarith
  rw [mul_comm]
  exact (div_le_iff₀ hβ).mp hlog

/-- Uniform remainder when replacing the radius by its first Taylor polynomial.
Here `x` can be arbitrarily large, as happens near the far fraction endpoint. -/
theorem radius_error {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) :
    0 ≤ R + x / (2 * R) - √(R ^ 2 + x) ∧
    R + x / (2 * R) - √(R ^ 2 + x) ≤ x ^ 2 / (8 * R ^ 3) := by
  let r := √(R ^ 2 + x)
  have hr : R ≤ r := by
    calc
      _ = √(R ^ 2) := (sqrt_sq hR.le).symm
      _ ≤ _ := sqrt_le_sqrt (by linarith)
  have hr2 : r ^ 2 = R ^ 2 + x := sq_sqrt (by positivity)
  have hid : R + x / (2 * R) - r = (r - R) ^ 2 / (2 * R) := by
    field_simp
    linarith
  change 0 ≤ R + x / (2 * R) - r ∧ _
  have hlin : 0 ≤ R + x / (2 * R) - r := hid.symm ▸ by positivity
  refine ⟨hlin, ?_⟩
  calc
    _ = (r - R) ^ 2 / (2 * R) := hid
    _ ≤ (x / (2 * R)) ^ 2 / (2 * R) := by gcongr; linarith
    _ = _ := by ring

/-- A second-order bound on both factors of the squared height.
For `s` fixed, the two tangencies differ by a width of four radii. -/
theorem height_remainders {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (s : ℝ) :
    let z := s - (√(R ^ 2 + x) - 1) ^ 2
    let q := s - (R - 1) ^ 2 - (1 - 1 / R) * x
    0 ≤ q - z ∧ q - z ≤ x ^ 2 / (4 * R ^ 3) ∧
    4 * (R + x / (2 * R)) - q - (4 * √(R ^ 2 + x) - z) = q - z := by
  have e := radius_error hR hx
  have hr := sq_sqrt (show 0 ≤ R ^ 2 + x by positivity)
  dsimp
  simp only [div_eq_mul_inv, mul_inv_rev] at e ⊢
  refine ⟨?_, ?_, ?_⟩
  · linarith [e.1]
  · linarith [e.2]
  · linarith

end TDCSG.Smoothing.TwistCrossover
