/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.Exterior
public import TDCSG.Family.SpinPath
public import TDCSG.Continuation.ThermalCover

/-!
# A spin coordinate for strict exterior moves

The direction is measured relative to a marked unit ray. On a single exterior
the square of the moving phase gives the physical direction. The radial
coordinate is read on a separate copy with the squared-distance logistic probe.
-/

@[expose] public section

open TDCSG.Family TDCSG.Continuation.ThermalCover ZMod
open scoped Real

namespace TDCSG.Exterior.SpinOdds

noncomputable section

variable {N : ℕ} [NeZero N] {R h r : ℝ} {e q : ℂ} {l : Letter}

/-- The two points `q` and `-q` of the unit circle project to the same site. -/
def point (c e : ℂ) (r : ℝ) (q : ℂ) : ℂ := c + e * r * q ^ 2

theorem point_eq_iff (c : ℂ) (he : ‖e‖ = 1) (hr : 0 < r) (p q : ℂ) :
    point c e r p = point c e r q ↔ p = q ∨ p = -q := by
  have hn : e * (r : ℂ) ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero))
    (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [point, point, add_right_inj, mul_right_inj' hn]
  exact ⟨eq_or_eq_neg_of_sq_eq_sq _ _, by rintro (rfl | rfl) <;> simp⟩

theorem distance (c : ℂ) (he : ‖e‖ = 1) (hr : 0 ≤ r) (hq : ‖q‖ = 1) :
    dist (point c e r q) c = r := by
  simp [point, dist_eq_norm, he, hq, abs_of_nonneg hr]

/-- Positive real odds on the marked lift. -/
def odds (R h r : ℝ) : ℂ := Real.exp (-((r ^ 2 - R ^ 2) / h))

theorem marked (hR : 0 ≤ R) (hr : R < r) (hh : 0 < h) :
    odds R h r ≠ 0 ∧ ‖odds R h r‖ < 1 ∧
      fermi (odds R h r) = (Smoothing.logisticTurns (· ^ 2) 1 1 R h r : ℂ) := by
  refine ⟨Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne', ?_, fermi_logistic ..⟩
  rw [odds, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_lt_one_iff, neg_lt_zero]
  exact div_pos (by nlinarith) hh

/-- The calibration fills the positive radial interval. -/
theorem radial_inverse (R : ℝ) (hh : 0 < h) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    let s := Real.sqrt (R ^ 2 - h * Real.log u)
    R < s ∧ odds R h s = u := by
  have hneg := mul_neg_of_pos_of_neg hh (Real.log_neg hu hu')
  have hs := Real.sq_sqrt (show 0 ≤ R ^ 2 - h * Real.log u by nlinarith)
  refine ⟨by nlinarith [Real.sqrt_nonneg (R ^ 2 - h * Real.log u)], ?_⟩
  rw [odds, hs, show -((R ^ 2 - h * Real.log u - R ^ 2) / h) = Real.log u by
    field_simp; ring, Real.exp_log hu]

open Filter Topology in
/-- Uniqueness of the analytic extension from actual measurements on the
marked ray, also on punctured domains. -/
theorem marked_unique (R : ℝ) (hh : 0 < h) {U : Set ℂ} (hU : IsPreconnected U)
    (hd : ∀ z ∈ U, ‖z‖ < 1) (hray : ∀ r, R < r → odds R h r ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hm : ∀ r, R < r → f (odds R h r) = (Smoothing.logisticTurns (· ^ 2) 1 1 R h r : ℂ)) :
    Set.EqOn f fermi U := by
  have hp (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) : (u : ℂ) ∈ U ∧ f u = fermi u := by
    obtain ⟨hs, he⟩ := radial_inverse R hh hu.1 hu.2
    rw [← he]
    exact ⟨hray _ hs, (hm _ hs).trans (fermi_logistic ..).symm⟩
  let a : ℝ := 1 / 2
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [a]
  have ht : Tendsto Complex.ofReal (𝓝[≠] a) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using Complex.ofReal_injective.ne hx
  refine hf.eqOn_of_preconnected_of_frequently_eq (fun z hz ↦ fermi_analytic (hd z hz))
    hU (hp a ha).1 (ht.frequently (Eventually.frequently ?_))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha.1 ha.2)] with x hx
    using (hp x hx).2

/-- The half-angle in the mathematical orientation. -/
def angleStep (N : ℕ) : Letter → ℝ
  | .a | .b => -(π / N)
  | .aInv | .bInv => π / N

/-- Spin lift with initial value one. -/
def half (N : ℕ) (l : Letter) : ℂ := Complex.exp (angleStep N l * Complex.I)

theorem half_eq (N : ℕ) (l : Letter) :
    half N l = clockwiseSpinPhase (-angleStep N l) := by
  simp [half, clockwiseSpinPhase]

theorem half_norm (N : ℕ) (l : Letter) : ‖half N l‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem half_sq (N : ℕ) (l : Letter) : half N l ^ 2 = l.factor N := by
  rw [half, ← Complex.exp_nat_mul]
  cases l <;> simp only [angleStep, Letter.factor] <;> push_cast <;> congr 1 <;> ring

theorem half_inv (N : ℕ) (l : Letter) : half N (inverseLetter l) = (half N l)⁻¹ := by
  rw [half, half, ← Complex.exp_neg]
  cases l <;> simp [angleStep, inverseLetter]

/-- Spin transport on the first moving-frame line, testing the strict exterior
at each current site, with identity on the rim. -/
def carry (N : ℕ) (R : ℝ) : List Letter → ℂ → ℂ → ℂ
  | [], _, q => q
  | l :: w, z, q => carry N R w (step N R l z)
      (if R < dist z l.center then half N l * q else q)

theorem inactive (N : ℕ) (k : ℕ) {z : ℂ} (hz : dist z l.center ≤ R) :
    run N R (List.replicate k l) z = z ∧ carry N R (List.replicate k l) z q = q := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    simpa only [List.replicate_succ, run, carry, step, ite_eq_right hz.not_gt] using ih

/-- Both directions and both centers use the actual word, read from the left. -/
theorem repeat_step (N : ℕ) (l : Letter) (he : ‖e‖ = 1) (hq : ‖q‖ = 1)
    (hR : 0 ≤ R) (hr : R < r) (k : ℕ) :
    let z := point l.center e r q
    let w := List.replicate k l
    Active N R w z ∧ run N R w z = point l.center e r (half N l ^ k * q) ∧
      carry N R w z q = half N l ^ k * q := by
  induction k generalizing q with
  | zero => simp [Active, run, carry]
  | succ k ih =>
    have hd : R < dist (point l.center e r q) l.center := by
      rwa [distance _ he (hR.trans hr.le) hq]
    have hs : step N R l (point l.center e r q) = point l.center e r (half N l * q) := by
      rw [step, ite_eq_left hd, Letter.glob, point, point, add_sub_cancel_left, mul_pow, half_sq]
      ring
    simpa only [List.replicate_succ, run, carry, Active, hd, ite_true, true_and, hs,
      pow_succ, mul_assoc] using ih (show ‖half N l * q‖ = 1 by
        rw [norm_mul, half_norm, hq, one_mul])

/-- A positive mathematical angle uses the library's inverse-direction letters. -/
def Positive (l : Letter) : Prop := l = .aInv ∨ l = .bInv

theorem Positive.angle {l : Letter} (hl : Positive l) (N : ℕ) : angleStep N l = π / N := by
  rcases hl with rfl | rfl <;> rfl

theorem Positive.power (hl : Positive l) (k : ℕ) :
    half N l ^ k = stdAddChar (k : ZMod (2 * N)) := by
  rw [half, hl.angle, ← Complex.exp_nat_mul, stdAddChar_apply, toCircle_natCast]
  push_cast
  congr 1
  ring

theorem Positive.turn (hl : Positive l) : half N l ^ N = -1 := by
  rw [half, hl.angle, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  push_cast
  congr 1
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]

theorem Positive.inverse_sign (hl : Positive l) :
    half N (inverseLetter l) ^ (N - 1) = -half N l := by
  have hn : half N l ≠ 0 := Complex.exp_ne_zero _
  rw [half_inv, inv_pow, inv_eq_iff_eq_inv, ← neg_inv]
  apply mul_right_cancel₀ hn
  rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos N), hl.turn, neg_mul, inv_mul_cancel₀ hn]

theorem Positive.period (hl : Positive l) (k : ℕ) :
    half N l ^ k = 1 ↔ 2 * N ∣ k := by
  rw [hl.power, ← AddChar.map_zero_eq_one (stdAddChar (N := 2*N)),
    injective_stdAddChar.eq_iff, natCast_eq_zero_iff]

/-- The angular interpolation on the spin circle projects to a strict
exterior path, with twice the angle. Its odds remain constant in modulus. -/
theorem interpolation (c : ℂ) (he : ‖e‖ = 1) (hq : ‖q‖ = 1) (hR : 0 ≤ R)
    (hr : R < r) (θ : ℝ) (t : unitInterval) :
    let z := point c e r (arc q θ t)
    dist z c = r ∧ z = c + arc (point c e r q - c) (2 * θ) t ∧
      odds R h (dist z c) * arc q θ t = arc (odds R h r * q) θ t := by
  have hq' : ‖arc q θ t‖ = 1 := by
    rw [arc, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hq]
  refine ⟨distance c he (hR.trans hr.le) hq', ?_, ?_⟩
  · rw [point, arc_pow, point, add_sub_cancel_left, arc, arc]
    norm_num
    ring
  · rw [distance c he (hR.trans hr.le) hq', arc, arc]
    ring

/-- Signed winding of the projected path, including intermediate times. -/
theorem winding (l : Letter) (y : ℂ) (k : ℕ) (t : unitInterval) :
    arc y (k * angleStep N l) t ^ (2 * N) =
      arc (y ^ (2 * N)) (if l = .aInv ∨ l = .bInv then k * (2 * π) else -(k * (2 * π))) t := by
  rw [arc_pow]
  congr 1
  cases l <;> simp [angleStep] <;> field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]

/-- Continuing the marked observation uses the physical half-angle for every
intermediate time. The endpoint is read in the initial inverse coordinate. -/
theorem transport_word (N : ℕ) [NeZero N] (l : Letter) (k : ℕ) {y : ℂ}
    (hy : y ≠ 0) (hd : ‖y‖ < 1) :
    ∃ ha : AnalyticAt ℂ (fun z ↦ fermi (half N l ^ k * z)) y,
      Transport (2 * N) y (k * angleStep N l) fermi
        (view (2 * N) hy (fermi_analytic hd)) (view (2 * N) hy ha) := by
  have hn : half N l ^ k * y ≠ 0 := mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) hy
  have hm : ‖half N l ^ k * y‖ < 1 := by rwa [norm_mul, norm_pow, half_norm, one_pow, one_mul]
  have hf : AnalyticAt ℂ (fun z ↦ fermi (half N l ^ k * z)) y :=
    (fermi_analytic hm).comp (analyticAt_const.mul analyticAt_id)
  refine ⟨hf, ?_⟩
  have hj : ∃ j : ZMod (2 * N), half N l ^ k = stdAddChar j := by
    have hpow : half N l ^ (2 * N) = 1 := by
      rcases show Positive l ∨ Positive (inverseLetter l) by cases l <;>
        simp [Positive, inverseLetter] with hl | hl
      · exact (hl.period _).mpr dvd_rfl
      · have := (hl.period (N := N) _).mpr dvd_rfl
        rwa [half_inv, inv_pow, inv_eq_one] at this
    obtain ⟨j, hj⟩ := (mem_pure (D := 2*N) (a := -(half N l ^ k))).mpr
      (by rw [neg_neg, ← pow_mul, mul_comm, pow_mul, hpow, one_pow])
    exact ⟨j, (neg_inj.mp hj).symm⟩
  obtain ⟨j, hj⟩ := hj
  rw [hj] at hn hm
  rw [← view_rotate j hy hn (fermi_analytic hm) hf (by simp only [hj, Filter.EventuallyEq.rfl])]
  exact transport _ hy hd _ (fun _ ↦ fermi_analytic) hn
    (by rw [← hj, half, ← Complex.exp_nat_mul]; push_cast; ring_nf) hm

/-- The observed endpoint of analytic continuation is the logistic germ
rotated by the spin carried by the literal exterior word. -/
theorem marked_word (N : ℕ) [NeZero N] (l : Letter) (k : ℕ)
    (he : ‖e‖ = 1) (hR : 0 ≤ R) (hr : R < r) (hh : 0 < h) :
    let w := List.replicate k l
    let z := point l.center e r 1
    let s := carry N R w z 1
    let x := odds R h r
    Active N R w z ∧ run N R w z = point l.center e r s ∧
      ∃ (hx : x ≠ 0) (hd : ‖x‖ < 1) (ha : AnalyticAt ℂ (fun y ↦ fermi (s * y)) x),
        Transport (2 * N) x (k * angleStep N l) fermi
          (view (2 * N) hx (fermi_analytic hd)) (view (2 * N) hx ha) := by
  obtain ⟨hx, hd, _⟩ := marked hR hr hh
  obtain ⟨ha, hz, hs⟩ := repeat_step N l he norm_one hR hr k
  dsimp only
  rw [hs, mul_one]
  exact ⟨ha, by simpa using hz, hx, hd, transport_word N l k hx hd⟩

end

end TDCSG.Exterior.SpinOdds
