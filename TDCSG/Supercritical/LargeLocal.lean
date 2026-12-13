/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Group
import TDCSG.Supercritical.ContractionAngle
import TDCSG.CriticalRadius.Nonempty
import TDCSG.CriticalRadius.StrictOrbit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# A central region of dense motion for large orders

A commutator and two of its rotations give an irrational return map on a short
segment. Two independent such segments through every point of the region
give a neighborhood, and connectedness gives the entire region.
-/

public section

open Complex Filter Metric Set Topology
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {r : ℝ} {p q : ℂ}

private noncomputable def unitTurn (l : ℕ) := exp (-(2 * π * I / l))

private theorem turn_bounds {l L : ℕ} (hl : 7 ≤ l) (hL : 0 < L) (hle : L ≤ l) :
    0 < ‖1 - unitTurn l‖ ∧ ‖1 - unitTurn l‖ < 1 ∧ ‖1 - unitTurn l‖ ≤ 7 / (L : ℝ) := by
  have h := (contraction_spec (.inr hl)).2
  rw [contraction, ite_eq_right (by omega)] at h
  refine ⟨h.1, h.2, ?_⟩
  rw [unitTurn, norm_sub_rev,
    show -(2 * π * I / l) = I * ((-(2 * π / l) : ℝ) : ℂ) by push_cast; ring]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_neg, Real.norm_of_nonneg (by positivity)]
  exact div_le_div₀ (by norm_num) (by linarith [Real.pi_lt_d2])
    (by positivity) (by exact_mod_cast hle)

/-- An isometry with bounded displacement of zero, realized on a smaller central disk. -/
private structure Realized (m n : ℕ) (f : ℂ ≃ᵢ ℂ) (d : ℝ) : Prop where
  drift : ‖f 0‖ ≤ d
  reach : ∀ {x : ℂ} {r : ℝ}, ‖x‖ + 1 + d ≤ r → f x ∈ orbit m n r r x

variable {d e : ℝ} {f g : ℂ ≃ᵢ ℂ}

private theorem Realized.bound (hf : Realized m n f d) (x : ℂ) : ‖f x‖ ≤ ‖x‖ + d := by
  have h := dist_triangle (f x) (f 0) 0
  rw [f.dist_eq, dist_zero_right, dist_zero_right, dist_zero_right] at h
  exact h.trans (by gcongr; exact hf.drift)

private theorem Realized.trans (hf : Realized m n f d) (hg : Realized m n g e) :
    Realized m n (f.trans g) (d + e) := by
  refine ⟨(hg.bound (f 0)).trans (by gcongr; exact hf.drift), ?_⟩
  intro x r hx
  have he := (norm_nonneg _).trans hg.drift
  rw [← CriticalRadius.orbit_eq_of_mem (hf.reach (x := x) (r := r) (by linarith))]
  exact hg.reach (by linarith [hf.bound x])

/-- Reverse the first path to its starting point, then follow the second path. -/
private theorem Realized.shift (hf : Realized m n f d) (hg : Realized m n g d)
    {w x : ℂ} (hw : ∀ z, f z + w = g z) (hx : ‖x‖ + 1 + 2 * d ≤ r) :
    x + w ∈ orbit m n r r x := by
  have hnorm := dist_triangle x 0 (f 0)
  have hpre : ‖f.symm x‖ + 1 + d ≤ r := by
    rw [← dist_zero_right, ← f.dist_eq, f.apply_symm_apply]
    rw [dist_zero_right, dist_comm (0 : ℂ), dist_zero_right] at hnorm
    linarith [hf.drift]
  have hmem := hf.reach hpre
  rw [f.apply_symm_apply] at hmem
  rw [CriticalRadius.orbit_eq_of_mem hmem, ← f.apply_symm_apply x, hw, f.apply_symm_apply]
  exact hg.reach hpre

private theorem realized_rotation {l : ℕ} {c : ℂ} (hc : ‖c‖ = 1)
    (hg : ∀ r, diskPerm l c r ∈ GG m n r r) (hd : ‖1 - unitTurn l‖ ≤ d) :
    Realized m n (rotationIsometry l c) d := by
  constructor
  · rw [rotationIsometry_apply, rotation,
      show c + exp (-(2 * π * I / l)) * (0 - c) = (1 - unitTurn l) * c by
        unfold unitTurn; ring, norm_mul, hc, mul_one]
    exact hd
  intro x r hx
  have hmem : x ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le x c, norm_nonneg (1 - unitTurn l)]
  have ha := apply_mem_orbit (hg r) (mem_orbit_self m n r r x)
  rwa [diskPerm_apply, diskRotation_of_mem hmem] at ha

private theorem realized_rotated_shift {w : ℂ} (hf : Realized m n f d)
    (hg : Realized m n g d) (hw : ∀ z, f z + w = g z)
    (ha : Realized m n (rotationIsometry m leftCenter) e) (k : ℕ)
    {x : ℂ} (hx : ‖x‖ + 1 + 2 * (d + k * e) ≤ r) :
    x + unitTurn m ^ k * w ∈ orbit m n r r x := by
  induction k generalizing f g d w with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hx
    rw [pow_zero, one_mul]
    exact hf.shift hg hw hx
  | succ k ih =>
    rw [pow_succ, mul_assoc]
    apply ih (hf.trans ha) (hg.trans ha)
    · intro z
      change rotation m leftCenter (f z) + unitTurn m * w = rotation m leftCenter (g z)
      rw [← hw]
      unfold rotation unitTurn
      ring
    · push_cast at hx
      linarith

/-- The commutator vector and three successive rotations of it work in both signs. -/
private theorem four_steps (hm : 7 ≤ m) (hn : 7 ≤ n) :
    let d : ℝ := 7 / (min m n : ℕ)
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 2 * d ∧ ∀ k : ℕ, k ≤ 3 → ∀ {x : ℂ} {r : ℝ},
      ‖x‖ + 1 + 10 * d ≤ r →
      x + unitTurn m ^ k * w ∈ orbit m n r r x ∧
      x - unitTurn m ^ k * w ∈ orbit m n r r x := by
  intro d
  have hpos : 0 < min m n := by omega
  obtain ⟨ha, -, ha'⟩ := turn_bounds hm hpos (min_le_left _ _)
  obtain ⟨hb, hb₁, hb'⟩ := turn_bounds hn hpos (min_le_right _ _)
  have hd : 0 < d := ha.trans_le ha'
  let w := 2 * (1 - unitTurn m) * (1 - unitTurn n)
  have A := realized_rotation (l := m) (c := leftCenter) (by simp [leftCenter])
    (fun r ↦ permA_mem_GG m n r r) ha'
  have B := realized_rotation (l := n) (c := rightCenter) (by simp [rightCenter])
    (fun r ↦ permB_mem_GG m n r r) hb'
  have hw (z : ℂ) : rotation m leftCenter (rotation n rightCenter z) + w =
      rotation n rightCenter (rotation m leftCenter z) := by
    unfold rotation leftCenter rightCenter w unitTurn
    ring
  refine ⟨w, mul_ne_zero (mul_ne_zero two_ne_zero (norm_pos_iff.mp ha))
    (norm_pos_iff.mp hb), ?_, ?_⟩
  · unfold w
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    exact (mul_le_of_le_one_right (by positivity) hb₁.le).trans (by gcongr)
  intro k hk x r hx
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have hxr : ‖x‖ + 1 + 2 * (d + d + k * d) ≤ r := by
    linarith [mul_le_mul_of_nonneg_right hk' hd.le]
  constructor
  · exact realized_rotated_shift (B.trans A) (A.trans B) hw A k hxr
  · rw [sub_eq_add_neg, ← mul_neg]
    exact realized_rotated_shift (A.trans B) (B.trans A) (fun z ↦ by
      change rotation n rightCenter (rotation m leftCenter z) + -w = _
      rw [← hw z, add_neg_cancel_right]
      rfl) A k hxr

private theorem turn_trace (hm : 7 ≤ m) :
    ∃ α : ℝ, Irrational α ∧ α ∈ Ioo 0 1 ∧
      (α : ℂ) * unitTurn m = 1 + unitTurn m ^ 2 - unitTurn m := by
  let θ := 2 * π / m
  let τ := 2 * Real.cos θ
  obtain ⟨hτ, hi, -⟩ := CriticalRadius.translations_twentyNine_of_seven_le hm
  have hτ' : τ < 2 := by
    have hm' : (6 : ℝ) < m := by exact_mod_cast (show 6 < m by omega)
    have hθ : 0 < θ := by unfold θ; positivity
    have hθ' : θ ≤ π := (div_le_iff₀ (by linarith : 0 < (m : ℝ))).mpr
      (by nlinarith [Real.pi_pos])
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hθ' hθ
    rw [Real.cos_zero] at hc
    unfold τ
    linarith
  change 1 < τ at hτ
  refine ⟨τ - 1, by simpa [τ, θ] using hi.sub_natCast 1, ⟨by linarith, by linarith⟩, ?_⟩
  have ht : (τ : ℂ) = unitTurn m + (unitTurn m)⁻¹ := by
    rw [show unitTurn m = exp (-((θ : ℂ) * I)) by unfold unitTurn θ; push_cast; ring_nf,
      Complex.exp_neg, inv_inv]
    simp only [τ, ofReal_mul, ofReal_ofNat, ofReal_cos, Complex.cos]
    rw [neg_mul, Complex.exp_neg]
    ring
  rw [ofReal_sub, ofReal_one, ht, sub_mul, add_mul,
    inv_mul_cancel₀ (show unitTurn m ≠ 0 from exp_ne_zero _)]
  ring

private theorem dense_fractional_steps {S : Set ℝ} {α : ℝ}
    (hS : IsClosed S) (hi : Irrational α) (h₀ : 0 ∈ S)
    (hstep : ∀ t ∈ S ∩ Ico 0 1, Int.fract (t + α) ∈ S) :
    Ioo 0 1 ⊆ S := by
  have hk (k : ℕ) : Int.fract (k * α) ∈ S := by
    induction k with
    | zero => simpa
    | succ k ih =>
      have h := hstep _ ⟨ih, Int.fract_nonneg _, Int.fract_lt_one _⟩
      rwa [Int.fract_fract_add, ← add_one_mul, ← Nat.cast_succ] at h
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hd : DenseRange (fun k : ℕ ↦ k • (α : AddCircle (1 : ℝ))) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa using hi
  have ho : IsOpenMap ((↑) : ℝ → AddCircle (1 : ℝ)) := QuotientAddGroup.isOpenMap_coe
  intro t ht
  by_contra h
  obtain ⟨k, x, ⟨hx, hx'⟩, he⟩ := hd.exists_mem_open (ho _ (isOpen_Ioo.inter hS.isOpen_compl))
    ((show (Ioo (0 : ℝ) 1 ∩ Sᶜ).Nonempty from ⟨t, ht, h⟩).image _)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_fract (k * α)] at he
  have he' : x = Int.fract (k * α) := by
    apply AddCircle.injOn_coe_Ico 1 0 _ _ he
    · rw [zero_add]
      exact ⟨hx.1.le, hx.2⟩
    · rw [zero_add]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  exact hx' (he'.symm ▸ hk k)

/-- On an open disk where a translation preserves orbits it also preserves their closures. -/
private theorem shift_closure {c v x : ℂ} {D : ℝ}
    (hs : ∀ {y : ℂ}, ‖y - c‖ < D → y + v ∈ orbit m n r r y)
    (hx : x ∈ closure (orbit m n r r p)) (hx' : ‖x - c‖ < D) :
    x + v ∈ closure (orbit m n r r p) := by
  have h := (mem_closure_iff_frequently.mp hx).and_eventually
    ((isOpen_lt (continuous_id.sub (continuous_const (y := c))).norm
      (continuous_const (y := D))).mem_nhds hx')
  refine mem_closure_iff_frequently.mpr ?_
  apply ((continuous_id.add (continuous_const (y := v))).tendsto x).frequently
  exact h.mono fun y hy ↦ (CriticalRadius.orbit_eq_of_mem hy.1).subset (hs hy.2)

/-- Subtract the central step first, then add the two neighboring steps. This order
keeps every intermediate point within two step lengths of the initial point. -/
private theorem positive_segment {S : Set ℂ} {x u w : ℂ} {α D : ℝ}
    (hS : IsClosed S) (hu : ‖u‖ = 1)
    (hi : Irrational α) (hα : α ∈ Ioo 0 1) (he : (α : ℂ) * u = 1 + u ^ 2 - u)
    (hs : ∀ k : ℕ, k ≤ 3 → ∀ y ∈ S, ‖y‖ < D → y + u ^ k * w ∈ S ∧ y - u ^ k * w ∈ S)
    (hx : x ∈ S) (hx' : ‖x‖ + 2 * ‖w‖ < D) (j : ℕ) (hj : j ≤ 1)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    x + t • (u ^ (j + 1) * w) ∈ S := by
  let v := u ^ (j + 1) * w
  have hnorm (k : ℕ) : ‖u ^ k * w‖ = ‖w‖ := by rw [norm_mul, norm_pow, hu, one_pow, one_mul]
  have bound (s : ℝ) (hs : |s| ≤ 2) : ‖x + s • v‖ < D := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, show ‖v‖ = ‖w‖ from hnorm _]
    exact lt_of_le_of_lt (by gcongr) hx'
  let f (s : ℝ) := x + s • v
  have hf : Continuous f := by unfold f; fun_prop
  refine dense_fractional_steps (hS.preimage hf) hi (by simpa [f]) ?_ ht
  rintro s ⟨hmem, h₀, h₁⟩
  change x + s • v ∈ S at hmem
  have h₁' : x + s • v - v ∈ S := (hs (j + 1) (by omega) _ hmem
    (bound _ (abs_le.mpr ⟨by linarith, by linarith⟩))).2
  rw [show x + s • v - v = x + (s - 1) • v by rw [sub_smul, one_smul]; abel] at h₁'
  have h₂ := (hs j (by omega) _ h₁' (bound _ (abs_le.mpr ⟨by linarith, by linarith⟩))).1
  have hb : ‖x + (s - 1) • v + u ^ j * w‖ < D := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [hnorm]
    have h := norm_add_le x ((s - 1) • v)
    rw [norm_smul, Real.norm_eq_abs, show ‖v‖ = ‖w‖ from hnorm _] at h
    have hle : |s - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [mul_le_of_le_one_left (norm_nonneg w) hle]
  have h₃ := (hs (j + 2) (by omega) _ h₂ hb).1
  have eqn : x + (s - 1) • v + u ^ j * w + u ^ (j + 2) * w = x + (s + α) • v := by
    simp only [real_smul, ofReal_sub, ofReal_add, ofReal_one, v, pow_add, pow_one]
    linear_combination -(u ^ j * w) * he
  rw [eqn] at h₃
  change x + Int.fract (s + α) • v ∈ S
  by_cases h : s + α < 1
  · rwa [Int.fract_eq_self.mpr ⟨by linarith [hα.1], h⟩]
  · rw [← Int.fract_sub_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith [hα.2]⟩,
      sub_smul, one_smul, ← add_sub_assoc]
    exact (hs (j + 1) (by omega) _ h₃ (bound _ (abs_le.mpr
      ⟨by linarith [hα.1], by linarith [hα.2]⟩))).2

private theorem interior_of_two_segments {S U : Set ℂ} {u v x : ℂ}
    (hU : IsOpen U) (hx : x ∈ S ∩ U) (hu : u ≠ 0) (h : (v / u).im ≠ 0)
    (hs : ∀ y ∈ S ∩ U, ∀ t : ℝ, |t| < 1 → y + t • u ∈ S ∧ y + t • v ∈ S) :
    x ∈ interior S := by
  let b (z : ℂ) := ((z - x) / u).im / (v / u).im
  let a (z : ℂ) := ((z - x) / u).re - b z * (v / u).re
  have coord (z : ℂ) : x + b z • v + a z • u = z := by
    have he : (b z : ℂ) * (v / u) + a z = (z - x) / u := by
      apply Complex.ext
      · simp [a]
      · simp [b, div_mul_cancel₀ _ h]
    have hm := congrArg (· * u) he
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu] at hm
    rw [add_assoc, real_smul, real_smul, hm, add_sub_cancel]
  have hb : Tendsto b (𝓝 x) (𝓝 0) := by
    have hc : Continuous b := by unfold b; fun_prop
    simpa [b] using hc.tendsto x
  have ha : Tendsto a (𝓝 x) (𝓝 0) := by
    have hc : Continuous a := by unfold a b; fun_prop
    simpa [a, b] using hc.tendsto x
  have hb' : Tendsto (fun z ↦ x + b z • v) (𝓝 x) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (hb.smul (tendsto_const_nhds (x := v)))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hb (ball_mem_nhds 0 one_pos), hb' (hU.mem_nhds hx.2),
    ha (ball_mem_nhds 0 one_pos)] with z hz hz' hz''
  have hy := (hs x hx (b z) (by simpa [mem_ball] using hz)).2
  exact coord z ▸ (hs _ ⟨hy, hz'⟩ (a z) (by simpa [mem_ball] using hz'')).1

private theorem interior_of_steps {S : Set ℂ} {x u w : ℂ} {α D : ℝ}
    (hS : IsClosed S) (hu : ‖u‖ = 1) (hu' : u.im ≠ 0) (hw : w ≠ 0)
    (hi : Irrational α) (hα : α ∈ Ioo 0 1) (he : (α : ℂ) * u = 1 + u ^ 2 - u)
    (hs : ∀ k : ℕ, k ≤ 3 → ∀ y ∈ S, ‖y‖ < D → y + u ^ k * w ∈ S ∧ y - u ^ k * w ∈ S)
    (hx : x ∈ S) (hx' : ‖x‖ + 2 * ‖w‖ < D) : x ∈ interior S := by
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hmul := mul_ne_zero hne hw
  apply interior_of_two_segments (U := {y : ℂ | ‖y‖ + 2 * ‖w‖ < D})
    (v := u ^ 2 * w) (isOpen_lt (by fun_prop) continuous_const) ⟨hx, hx'⟩ hmul
  · rw [sq, mul_assoc, mul_div_cancel_right₀ _ hmul]
    exact hu'
  rintro y ⟨hy, hb⟩ t ht
  have h (j : ℕ) (hj : j ≤ 1) : y + t • (u ^ (j + 1) * w) ∈ S := by
    rcases lt_trichotomy t 0 with ht' | rfl | ht'
    · have hs' : ∀ k : ℕ, k ≤ 3 → ∀ y ∈ S, ‖y‖ < D →
          y + u ^ k * (-w) ∈ S ∧ y - u ^ k * (-w) ∈ S := by
        intro k hk z hz hz'
        simpa only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using (hs k hk z hz hz').symm
      have ht₀ : -t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [(abs_lt.mp ht).1]⟩
      simpa using positive_segment hS hu hi hα he hs' hy (by rwa [norm_neg]) j hj ht₀
    · simpa
    · exact positive_segment hS hu hi hα he hs hy hb j hj ⟨ht', (abs_lt.mp ht).2⟩
  exact ⟨by simpa using h 0 (by decide), h 1 le_rfl⟩

/-- Four consecutive rotations of a nonzero translation, available with both signs on
a disk, give orbit closure interior two step lengths inside that disk. -/
theorem mem_interior_closure_orbit_of_four_steps (hm : 7 ≤ m) {w x c : ℂ} {D : ℝ}
    (hw : w ≠ 0) (hs : ∀ k : ℕ, k ≤ 3 → ∀ y : ℂ, ‖y - c‖ < D →
      y + exp (-(2 * π * I / m)) ^ k * w ∈ orbit m n r r y ∧
      y - exp (-(2 * π * I / m)) ^ k * w ∈ orbit m n r r y)
    (hx : x ∈ closure (orbit m n r r p)) (hx' : ‖x - c‖ + 2 * ‖w‖ < D) :
    x ∈ interior (closure (orbit m n r r p)) := by
  obtain ⟨α, hi, hα, he⟩ := turn_trace hm
  have hu : (unitTurn m).im ≠ 0 := by
    rw [unitTurn, show -(2 * π * I / m) = ((-(2 * π / m) : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I_im, Real.sin_neg]
    have hm' : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
    exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (by linarith : (0 : ℝ) < m)).mpr (by nlinarith [Real.pi_pos]))).ne'
  let S := (fun z : ℂ ↦ z + c) ⁻¹' closure (orbit m n r r p)
  have hS : IsClosed S := isClosed_closure.preimage (by fun_prop)
  have moves : ∀ k : ℕ, k ≤ 3 → ∀ y ∈ S, ‖y‖ < D →
      y + unitTurn m ^ k * w ∈ S ∧ y - unitTurn m ^ k * w ∈ S := by
    intro k hk y hy hy'
    have hmem : y + c ∈ closure (orbit m n r r p) := hy
    have hyc : ‖y + c - c‖ < D := by simpa
    have h₁ := shift_closure (v := unitTurn m ^ k * w)
      (fun hz ↦ (hs k hk _ hz).1) hmem hyc
    have h₂ := shift_closure (v := -(unitTurn m ^ k * w))
      (fun hz ↦ by rw [← sub_eq_add_neg]; exact (hs k hk _ hz).2) hmem hyc
    unfold S
    simp only [mem_preimage, add_right_comm y _ c, sub_eq_add_neg]
    exact ⟨h₁, h₂⟩
  have hxi := interior_of_steps hS (norm_exp_rotationAngle _) hu hw hi hα he moves
    (x := x - c) (by simpa [S]) hx'
  have hc : Continuous (fun z : ℂ ↦ z - c) := by fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(hc.tendsto x) (mem_interior_iff_mem_nhds.mp hxi)] with y hy
  simpa [S] using hy

/-- Every seed in the central open ball approximates the entire ball. -/
theorem mem_closure_orbit_of_large_orders (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hp : ‖p‖ + 1 + 100 / (min m n : ℕ) < r) (hq : ‖q‖ + 1 + 100 / (min m n : ℕ) < r) :
    q ∈ closure (orbit m n r r p) := by
  let L : ℝ := (min m n : ℕ)
  let d := 7 / L
  let D := r - 1 - 10 * d
  let B := ball (0 : ℂ) (r - 1 - 100 / L)
  let S := closure (orbit m n r r p)
  have hL : 0 < L := by unfold L; exact_mod_cast (show 0 < min m n by omega)
  obtain ⟨w, hw, hw', hs⟩ := four_steps hm hn
  have moves (k : ℕ) (hk : k ≤ 3) (y : ℂ) (hy : ‖y - 0‖ < D) :=
    hs k hk (x := y) (r := r) (by
      change ‖y‖ + 1 + 10 * d ≤ r
      rw [sub_zero] at hy
      unfold D at hy
      linarith)
  have hloc : ∀ x ∈ S ∩ B, x ∈ interior S := by
    rintro x ⟨hx, hx'⟩
    rw [mem_ball, dist_zero_right] at hx'
    refine mem_interior_closure_orbit_of_four_steps hm hw moves hx ?_
    rw [sub_zero]
    change ‖w‖ ≤ 2 * d at hw'
    unfold D d
    unfold d at hw'
    simp only [div_eq_mul_inv] at hx' hw' ⊢
    linarith [inv_pos.mpr hL]
  change ‖p‖ + 1 + 100 / L < r at hp
  change ‖q‖ + 1 + 100 / L < r at hq
  have hpB : p ∈ B := by rw [mem_ball, dist_zero_right]; linarith
  have hqB : q ∈ B := by rw [mem_ball, dist_zero_right]; linarith
  have hsub : B ⊆ interior S := by
    apply (convex_ball (0 : ℂ) _).isPreconnected.subset_of_closure_inter_subset
      isOpen_interior ⟨p, hpB, hloc p ⟨subset_closure (mem_orbit_self _ _ _ _ _), hpB⟩⟩
    rintro x ⟨hx, hx'⟩
    exact hloc x ⟨closure_minimal interior_subset isClosed_closure hx, hx'⟩
  exact interior_subset (hsub hqB)

/-- A strict margin suffices for infinitude at both equal and unequal orders. -/
theorem infinite_orbit_of_large_orders_of_lt (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hp : ‖p‖ + 1 + 100 / (min m n : ℕ) < r) :
    (orbit m n r r p).Infinite := by
  intro hf
  have ho : IsOpen {z : ℂ | ‖z‖ + 1 + 100 / (min m n : ℕ) < r} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨q, hq, hmiss⟩ := (hf.countable.dense_compl ℝ).inter_open_nonempty _ ho ⟨p, hp⟩
  exact hmiss (hf.isClosed.closure_subset (mem_closure_orbit_of_large_orders hm hn hp hq))

/-- A uniform margin of twice the local density bound guarantees an infinite orbit. -/
theorem infinite_orbit_of_large_orders (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hp : ‖p‖ + 1 + 200 / (min m n : ℕ) ≤ r) :
    (orbit m n r r p).Infinite := by
  have hL : 0 < min m n := by omega
  apply infinite_orbit_of_large_orders_of_lt hm hn
  exact lt_of_lt_of_le (by gcongr; norm_num) hp

end TDCSG.Supercritical
