/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Necklace
import TDCSG.CriticalRadius.RadiusLens
import TDCSG.CriticalRadius.FoldedWalk
import TDCSG.CriticalRadius.StrictOrbit

/-!
# A minimum in the overlap at the polygon contact radius

Take a minimum of the norm among the overlap points of an orbit, with both
coordinates nonnegative. A single turn and then a pair of turns bound its
real part. Two pairs in opposite orders give an exactly vertical translation.
The disk tests include equality at contact.
-/

public section

open Complex Metric Set TDCSG.CriticalRadius TDCSG.CriticalRadius.FoldedWalk
open scoped Real ComplexConjugate

namespace TDCSG.Supercritical.SharpOverlap

variable {n : ℕ} {r b : ℝ} {p z : ℂ}

/-- The clockwise multiplier is `u = a - t I`. The quantities `s` and `τ` are
the squared chord and the tangent of half a step. -/
private structure Data (n : ℕ) (r b : ℝ) where
  u : ℂ
  a : ℝ
  t : ℝ
  s : ℝ
  τ : ℝ
  turn : u = exp (-(2 * π * I / n))
  unit : ‖u‖ = 1
  real : u.re = a
  imag : u.im = -t
  chord : s = b ^ 2
  pos : 0 < s
  small : s ≤ 1 / 10000
  cosine : a = 1 - s / 2
  tpos : 0 < t
  tsmall : t ≤ 1 / 100
  τpos : 0 < τ
  product : t * τ = s / 2
  radius : r ^ 2 = 1 + 4 * s + τ ^ 2
  rpos : 0 ≤ r
  order : n ≠ 0

private noncomputable def parameters (hn : 25 ≤ n) (hb : b = 2 * Real.sin (π / n))
    (hsmall : b ≤ 1 / 100) (hr : r = necklaceRadius n) : Data n r b := by
  let x := π / n
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hc : 0 < Real.cos x := by
    have h : 3 / 4 ≤ Real.cos x := three_quarters_le_cos_pi_div (by omega)
    linarith
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by unfold x; positivity)
    ((div_lt_iff₀ (by linarith : (0 : ℝ) < n)).mpr (by nlinarith [Real.pi_pos]))
  change b = 2 * Real.sin x at hb
  have hb' : 0 < b := by linarith
  let u := exp (-(2 * π * I / n))
  have hu : u = exp (((-(2 * x) : ℝ) : ℂ) * I) := by unfold u x; push_cast; ring_nf
  refine ⟨u, 1 - b ^ 2 / 2, b * Real.cos x, b ^ 2, Real.sin x / Real.cos x, rfl,
    norm_exp_rotationAngle n, ?_, ?_, rfl, by positivity, ?_, rfl, by positivity, ?_,
    by positivity, ?_, ?_, ?_, by omega⟩
  · rw [hu, exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_two_mul_eq_one_sub, hb]
    ring
  · rw [hu, exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_two_mul, hb]
  · nlinarith
  · exact (mul_le_of_le_one_right hb'.le (Real.cos_le_one _)).trans hsmall
  · rw [hb]
    field_simp
  · rw [hr, necklaceRadius, Real.sq_sqrt (by positivity)]
    change (Real.cos x)⁻¹ ^ 2 + 16 * Real.sin x ^ 2 = _
    rw [hb]
    field_simp
    linear_combination -(Real.sin_sq_add_cos_sq x)
  · rw [hr, necklaceRadius]
    positivity

namespace Data

private theorem apos (d : Data n r b) : 99 / 100 ≤ d.a := by linarith [d.small, d.cosine]

private noncomputable def σ (d : Data n r b) : ℝ := d.a ^ 2 - d.t ^ 2

private theorem unit_sq (d : Data n r b) : d.a ^ 2 + d.t ^ 2 = 1 := by
  have h := normSq_eq_norm_sq d.u
  rw [d.unit, normSq_apply, d.real, d.imag] at h
  nlinarith

private theorem sigma_bounds (d : Data n r b) : 9 / 10 ≤ d.σ ∧ d.σ ≤ 1 := by
  unfold σ
  constructor <;> nlinarith [d.unit_sq, d.tpos, d.tsmall]

private theorem unit_conj (d : Data n r b) : d.u * conj d.u = 1 := by
  rw [mul_conj, ← Complex.sq_norm, d.unit]
  norm_num

private theorem left_sq (z : ℂ) :
    dist z leftCenter ^ 2 = ‖z‖ ^ 2 + 1 + 2 * z.re := by
  rw [dist_eq_norm, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq]
  simp [leftCenter]

private theorem right_sq (z : ℂ) :
    dist z rightCenter ^ 2 = ‖z‖ ^ 2 + 1 - 2 * z.re := by
  rw [dist_eq_norm, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq]
  simp [rightCenter]

private theorem in_overlap (d : Data n r b) (hl : ‖z‖ ^ 2 + 2 * z.re ≤ 4 * d.s + d.τ ^ 2)
    (hr : ‖z‖ ^ 2 - 2 * z.re ≤ 4 * d.s + d.τ ^ 2) : z ∈ overlap r := by
  constructor
  · rw [leftDisk, mem_closedBall]
    exact (sq_le_sq₀ dist_nonneg d.rpos).mp (by linarith [left_sq z, d.radius])
  · rw [rightDisk, mem_closedBall]
    exact (sq_le_sq₀ dist_nonneg d.rpos).mp (by linarith [right_sq z, d.radius])

/-- A clockwise pair, first around the left center, then around the right. -/
private noncomputable def Q (d : Data n r b) (z : ℂ) := d.u ^ 2 * z - d.s * d.u

/-- The corresponding counterclockwise pair. -/
private noncomputable def P (d : Data n r b) (z : ℂ) := conj (d.Q (conj z))

private theorem Q_re (d : Data n r b) (z : ℂ) :
    (d.Q z).re = d.σ * z.re + 2 * d.a * d.t * z.im - d.s * d.a := by
  simp [Q, σ, sq, mul_re, mul_im, d.real, d.imag]
  ring

private theorem Q_sq (d : Data n r b) (z : ℂ) :
    ‖d.Q z‖ ^ 2 = ‖z‖ ^ 2 + d.s ^ 2 - 2 * d.s * (d.a * z.re + d.t * z.im) := by
  rw [show d.Q z = d.u * (d.u * z - d.s) by unfold Q; ring, norm_mul, d.unit, one_mul,
    ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, norm_mul, d.unit]
  simp [mul_re, d.real, d.imag]
  ring

private theorem P_Q (d : Data n r b) (z : ℂ) :
    d.P (d.Q z) = z - 2 * d.s * conj d.u := by
  simp only [P, Q, map_sub, map_mul, map_pow, conj_conj, conj_ofReal]
  linear_combination (d.u * conj d.u * z + z - d.s * conj d.u) * d.unit_conj

private theorem Q_P (d : Data n r b) (z : ℂ) :
    d.Q (d.P z) = z - 2 * d.s * d.u := by
  simpa [P, map_ofNat] using congrArg conj (d.P_Q (conj z))

private theorem Q_mem (d : Data n r b) (hz : z ∈ overlap r) (hy : d.Q z ∈ overlap r) :
    d.Q z ∈ orbit n n r r z := by
  have ha : d.u + conj d.u = 2 - d.s := by
    apply Complex.ext <;> simp [d.real, d.cosine]; ring
  have hs : (d.u - 1) ^ 2 = -(d.s : ℂ) * d.u := by
    linear_combination d.u * ha - d.unit_conj
  have he : rotation n rightCenter (rotation n leftCenter z) = d.Q z := by
    unfold rotation Q leftCenter rightCenter
    rw [← d.turn]
    linear_combination hs
  have h₁ : rotation n leftCenter z ∈ closedBall rightCenter r := by
    rw [mem_closedBall, ← dist_rotation n rightCenter, he]
    exact hy.2
  have h := apply_mem_orbit (permB_mem_GG n n r r)
    (apply_mem_orbit (permA_mem_GG n n r r) (mem_orbit_self n n r r z))
  rwa [permB, permA, diskPerm_apply, diskPerm_apply, diskRotation_of_mem hz.1,
    diskRotation_of_mem h₁, he] at h

private theorem conj_overlap (hz : z ∈ overlap r) : conj z ∈ overlap r := by
  have hd (c : ℂ) (hc : conj c = c) : dist (conj z) c = dist z c := by
    rw [dist_eq_norm, ← hc, ← map_sub, norm_conj, dist_eq_norm, hc]
  exact ⟨mem_closedBall.mpr ((hd leftCenter (by simp [leftCenter])).trans_le
    (mem_closedBall.mp hz.1)), mem_closedBall.mpr ((hd rightCenter (by simp [rightCenter])).trans_le
      (mem_closedBall.mp hz.2))⟩

private theorem P_mem (d : Data n r b) (hz : z ∈ overlap r) (hy : d.P z ∈ overlap r) :
    d.P z ∈ orbit n n r r z := by
  have h₁ : d.Q (conj z) ∈ overlap r := by simpa [P] using conj_overlap hy
  simpa [P] using conj_mem_orbit d.order (d.Q_mem (conj_overlap hz) h₁)

private theorem smaller_mem (hz : z ∈ overlap r) {w : ℂ} (h : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2)
    (hx : -z.re ≤ w.re) (hx' : w.re ≤ z.re) : w ∈ overlap r := by
  have hd : dist z leftCenter ≤ r := hz.1
  constructor
  · apply mem_closedBall.mpr
    exact le_trans ((sq_le_sq₀ dist_nonneg dist_nonneg).mp
      (by linarith [left_sq w, left_sq z])) hd
  · apply mem_closedBall.mpr
    exact le_trans ((sq_le_sq₀ dist_nonneg dist_nonneg).mp
      (by linarith [right_sq w, left_sq z])) hd

private def Minimum (n : ℕ) (r : ℝ) (p : ℂ) : Prop :=
  ∀ z ∈ orbit n n r r p, z ∈ overlap r → ‖p‖ ≤ ‖z‖

/-- Turning counterclockwise around the right center rules out a large ordinate. -/
private theorem ordinate (d : Data n r b) (hp : p ∈ overlap r) (hx : 0 ≤ p.re)
    (hmin : Minimum n r p) : p.im ≤ d.τ := by
  let z := conj (rotation n rightCenter (conj p))
  have hR : dist z rightCenter = dist p rightCenter := by
    have hd (x : ℂ) : dist (conj x) rightCenter = dist x rightCenter := by
      have hc : conj rightCenter = rightCenter := by simp [rightCenter]
      rw [dist_eq_norm, ← hc, ← map_sub, norm_conj, dist_eq_norm, hc]
    rw [hd, dist_rotation, hd]
  have hx' : z.re = 1 + d.a * (p.re - 1) - d.t * p.im := by
    unfold z rotation
    rw [← d.turn]
    simp [rightCenter, mul_re, d.real, d.imag]
    ring
  by_contra! h
  have hlt : z.re < p.re := by
    rw [d.cosine] at hx'
    nlinarith [mul_lt_mul_of_pos_left h d.tpos, d.product, mul_nonneg d.pos.le hx]
  have hR' := congrArg (· ^ 2) hR
  rw [right_sq, right_sq] at hR'
  have hz : z ∈ overlap r := by
    refine ⟨mem_closedBall.mpr ?_, mem_closedBall.mpr (hR.trans_le (mem_closedBall.mp hp.2))⟩
    have hL : dist p leftCenter ≤ r := hp.1
    exact le_trans ((sq_le_sq₀ dist_nonneg dist_nonneg).mp
      (by linarith [left_sq z, left_sq p])) hL
  have h₀ := apply_mem_orbit (permB_mem_GG n n r r) (mem_orbit_self n n r r (conj p))
  rw [permB, diskPerm_apply, diskRotation_of_mem (conj_overlap hp).2] at h₀
  have horb : z ∈ orbit n n r r p := by simpa [z] using conj_mem_orbit d.order h₀
  linarith [pow_le_pow_left₀ (norm_nonneg _) (hmin z horb hz) 2]

private theorem Q_upper (d : Data n r b) (hx : 0 ≤ z.re) (hy : z.im ≤ d.τ) :
    (d.Q z).re ≤ z.re := by
  have ha : 0 ≤ d.a := by linarith [d.apos]
  have h : d.t * z.im ≤ d.s / 2 :=
    (mul_le_mul_of_nonneg_left hy d.tpos.le).trans_eq d.product
  rw [d.Q_re]
  linarith [mul_le_mul_of_nonneg_left h ha,
    mul_le_mul_of_nonneg_right d.sigma_bounds.2 hx]

/-- The clockwise pair bounds the abscissa by half the squared chord divided by
the cosine of a full step. -/
private theorem abscissa (d : Data n r b) (hp : p ∈ overlap r) (hx : 0 ≤ p.re)
    (hy : 0 ≤ p.im) (hy' : p.im ≤ d.τ) (hmin : Minimum n r p) :
    p.re ≤ 3 / 5 * d.s := by
  by_contra! h
  have ha : 0 < d.a := by linarith [d.apos]
  have hax : d.s / 2 < d.a * p.re := by
    linarith [mul_le_mul_of_nonneg_right d.apos hx, d.pos]
  have hlt : ‖d.Q p‖ ^ 2 < ‖p‖ ^ 2 := by
    rw [d.Q_sq]
    have hax' := hax.trans_le (le_add_of_nonneg_right (mul_nonneg d.tpos.le hy))
    linarith [mul_lt_mul_of_pos_left hax' d.pos]
  have hlo : -p.re ≤ (d.Q p).re := by
    have he : d.σ + 1 = 2 * d.a ^ 2 := by unfold σ; linarith [d.unit_sq]
    rw [d.Q_re]
    linarith [congrArg (· * p.re) he, mul_lt_mul_of_pos_left hax ha,
      mul_nonneg (mul_nonneg ha.le d.tpos.le) hy]
  have hq := smaller_mem hp hlt.le hlo (d.Q_upper hx hy')
  exact hlt.not_ge (pow_le_pow_left₀ (norm_nonneg _) (hmin _ (d.Q_mem hp hq) hq) 2)

/-- At either end of the vertical step, the first pair stays in the closed overlap. -/
private theorem Q_inside (d : Data n r b) (hx : 0 ≤ z.re) (hx' : z.re ≤ 3 / 5 * d.s)
    (hy : |z.im| ≤ d.τ) : d.Q z ∈ overlap r := by
  have hσ := d.sigma_bounds.1
  have ha : 0 ≤ d.a := by linarith [d.apos]
  have hlo : -(d.s / 2) ≤ d.t * z.im := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hy).1 d.tpos.le, d.product]
  have hRe : d.σ * z.re - 2 * d.s * d.a ≤ (d.Q z).re := by
    rw [d.Q_re]
    linarith [mul_le_mul_of_nonneg_left hlo ha]
  have hsq : ‖d.Q z‖ ^ 2 ≤ z.re ^ 2 + d.τ ^ 2 + 2 * d.s ^ 2 := by
    have h : z.im ^ 2 ≤ d.τ ^ 2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hy 2
    have hh : -(d.s / 2) ≤ d.a * z.re + d.t * z.im :=
      hlo.trans (le_add_of_nonneg_left (mul_nonneg ha hx))
    rw [d.Q_sq, Complex.sq_norm, normSq_apply]
    linarith [mul_le_mul_of_nonneg_left hh d.pos.le]
  apply d.in_overlap
  · have hx₂ := pow_le_pow_left₀ hx hx' 2
    linarith [d.Q_upper hx (abs_le.mp hy).2, mul_le_mul_of_nonneg_left d.small d.pos.le, d.pos]
  · have hx₂ : z.re ≤ 2 * d.σ := by linarith [d.small]
    linarith [mul_le_mul_of_nonneg_left hx₂ hx, congrArg (d.s * ·) d.cosine]

/-- At the common endpoint, the right disk test is sharp at `x = 0`, `y = τ`.
The ordinate after the first two pairs is nonnegative in the descent case. -/
private theorem common_inside (d : Data n r b) (hx : 0 ≤ z.re) (hx' : z.re ≤ 3 / 5 * d.s)
    (hy : 2 * d.s * d.t < z.im) (hy' : z.im ≤ d.τ) : d.P (d.Q z) ∈ overlap r := by
  rw [d.P_Q]
  let w := z - 2 * d.s * conj d.u
  have hw : w.re = z.re - 2 * d.s * d.a := by simp [w, d.real]
  have hw' : w.im = z.im - 2 * d.s * d.t := by simp [w, d.imag]
  have hneg : w.re ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left d.apos d.pos.le, d.pos]
  have hxr : w.re ^ 2 ≤ (2 * d.s * d.a) ^ 2 := by
    rw [← neg_sq]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hyr : w.im ^ 2 ≤ (d.τ - 2 * d.s * d.t) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have he : (2 * d.s * d.a) ^ 2 + (d.τ - 2 * d.s * d.t) ^ 2 + 4 * d.s * d.a =
      4 * d.s + d.τ ^ 2 := by
    linear_combination 4 * d.s ^ 2 * d.unit_sq - 4 * d.s * d.product + 4 * d.s * d.cosine
  have h : ‖w‖ ^ 2 - 2 * w.re ≤ 4 * d.s + d.τ ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    linarith
  exact d.in_overlap (by change ‖w‖ ^ 2 + 2 * w.re ≤ _; linarith) h

/-- Following one order of the pairs and reversing the other translates
vertically by four times the squared chord times the sine of a step. -/
private theorem vertical (d : Data n r b) (hp : p ∈ overlap r) (hx : 0 ≤ p.re)
    (hx' : p.re ≤ 3 / 5 * d.s) (hy : p.im ≤ d.τ) (hmin : Minimum n r p) :
    p.im ≤ 2 * d.s * d.t := by
  by_contra! h
  let z := p - (4 * d.s * d.t : ℝ) * I
  have hz : z.re = p.re := by simp [z]
  have hz' : z.im = p.im - 4 * d.s * d.t := by simp [z]
  have hpos := mul_pos d.pos d.tpos
  have hlt : ‖z‖ ^ 2 < ‖p‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, hz, hz']
    linarith [mul_lt_mul_of_pos_left h hpos]
  have hzo := smaller_mem hp hlt.le (by linarith) hz.le
  have hQ := d.Q_inside hx hx' (abs_le.mpr ⟨by linarith, hy⟩)
  have hP : d.P z ∈ overlap r := by
    apply conj_overlap
    apply d.Q_inside
    · simp [hz, hx]
    · simpa [hz] using hx'
    · rw [conj_im, abs_neg, hz']
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : d.Q (d.P z) = d.P (d.Q p) := by
    rw [d.Q_P, d.P_Q]
    apply Complex.ext <;> simp [d.real, d.imag, hz, hz']; ring
  have hu := d.common_inside hx hx' h hy
  have h₁ := d.Q_mem hp hQ
  have h₂ := d.P_mem hQ hu
  have h₃ := d.P_mem hzo hP
  have h₄ := d.Q_mem hP (he.symm ▸ hu)
  rw [he] at h₄
  have horb : z ∈ orbit n n r r p := by
    rw [← orbit_eq_of_mem h₁, ← orbit_eq_of_mem h₂, orbit_eq_of_mem h₄, orbit_eq_of_mem h₃]
    exact mem_orbit_self _ _ _ _ _
  exact hlt.not_ge (pow_le_pow_left₀ (norm_nonneg _) (hmin z horb hzo) 2)

end Data

/-- A first-quadrant minimum in the closed overlap lies in a small central disk. -/
theorem norm_le_of_sharp_minimum (hn : 25 ≤ n) (hb : b = 2 * Real.sin (π / n))
    (hsmall : b ≤ 1 / 100) (hr : r = necklaceRadius n) (hp : p ∈ overlap r)
    (hx : 0 ≤ p.re) (hy : 0 ≤ p.im)
    (hmin : ∀ z ∈ orbit n n r r p, z ∈ overlap r → ‖p‖ ≤ ‖z‖) :
    ‖p‖ ≤ 3 / 4 * b ^ 2 := by
  let d := parameters hn hb hsmall hr
  have h₁ := d.ordinate hp hx hmin
  have h₂ := d.abscissa hp hx hy h₁ hmin
  have h₃ := d.vertical hp hx h₂ h₁ hmin
  have hnorm : ‖p‖ ≤ p.re + p.im := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hx hy)).mp
    rw [Complex.sq_norm, normSq_apply]
    nlinarith [mul_nonneg hx hy]
  linarith [d.chord, d.pos, mul_le_mul_of_nonneg_left d.tsmall d.pos.le]

end TDCSG.Supercritical.SharpOverlap
