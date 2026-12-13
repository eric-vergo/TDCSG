/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.LargeLocal
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.Supercritical.ContractionAngle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Local density with a quadratic radius margin

The real part of each rotation's translation term is quadratic in its angle.
Short paths therefore stay inside both disks on a narrow rectangle near zero.
-/

public section

open Complex Metric Set
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {r : ℝ} {p q : ℂ}

private noncomputable def phase (l : ℕ) := exp (-(2 * π * I / l))

variable {s : ℝ} {k l : ℕ} {z c : ℂ}

/-- Bounds that reserve space for another `k` turns. Here `s` is the square root
of the excess squared radius. -/
private def Safe (s : ℝ) (k : ℕ) (z : ℂ) : Prop :=
  ‖z‖ + k * (4 / 125 * s) ≤ 29 / 50 * s ∧
  |z.re| + k * (19 / 1000 * s ^ 2) ≤ 8 / 25 * s ^ 2

private theorem Safe.mono (hz : Safe s k z) (hs : 0 ≤ s) (hl : l ≤ k) : Safe s l z := by
  constructor
  · exact le_trans (by gcongr) hz.1
  · exact le_trans (by gcongr) hz.2

private theorem Safe.bounds (hz : Safe s k z) (hs : 0 ≤ s) :
    ‖z‖ ≤ 29 / 50 * s ∧ |z.re| ≤ 8 / 25 * s ^ 2 := by
  simpa [Safe] using hz.mono hs (Nat.zero_le _)

private theorem dist_sq_at_center (hc : c = leftCenter ∨ c = rightCenter) (z : ℂ) :
    dist z c ^ 2 = ‖z‖ ^ 2 + 1 - 2 * c.re * z.re := by
  rw [dist_eq_norm, ← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq]
  rcases hc with rfl | rfl <;> simp [leftCenter, rightCenter]

private theorem Safe.inside (hz : Safe s k z) (hs : 0 ≤ s) (hr : 1 < r) (he : s ^ 2 = r ^ 2 - 1)
    (hc : c = leftCenter ∨ c = rightCenter) : z ∈ closedBall c r := by
  obtain ⟨ha, hb⟩ := hz.bounds hs
  have ha' := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hc' : -(c.re * z.re) ≤ |z.re| := by
    rcases hc with rfl | rfl
    · simpa [leftCenter] using le_abs_self z.re
    · simpa [rightCenter] using neg_le_abs z.re
  rw [mem_closedBall]
  nlinarith [dist_sq_at_center hc z, sq_nonneg s]

private theorem Safe.step (hz : Safe s (k + 1) z) (hs : 0 ≤ s)
    (hc : c = leftCenter ∨ c = rightCenter) {y : ℂ} (he : dist y c = dist z c)
    (hd : |‖y‖ - ‖z‖| ≤ 4 / 125 * s) : Safe s k y := by
  obtain ⟨ha, hb⟩ := hz
  push_cast at ha hb
  have hy : ‖y‖ + k * (4 / 125 * s) ≤ 29 / 50 * s := by linarith [(abs_le.mp hd).2]
  have hsum : ‖y‖ + ‖z‖ ≤ 2 * (29 / 50 * s) := by
    linarith [show 0 ≤ (k : ℝ) * (4 / 125 * s) by positivity]
  have he' := congrArg (· ^ 2) he
  rw [dist_sq_at_center hc, dist_sq_at_center hc] at he'
  have hd' : 2 * |y.re - z.re| = |‖y‖ - ‖z‖| * (‖y‖ + ‖z‖) := by
    have h₁ : ‖y‖ ^ 2 - ‖z‖ ^ 2 = c.re * (2 * (y.re - z.re)) := by linarith
    have h₂ : |c.re| = 1 := by rcases hc with rfl | rfl <;> simp [leftCenter, rightCenter]
    rw [← abs_of_nonneg (show 0 ≤ ‖y‖ + ‖z‖ by positivity), ← abs_mul,
      show (‖y‖ - ‖z‖) * (‖y‖ + ‖z‖) = ‖y‖ ^ 2 - ‖z‖ ^ 2 by ring,
      h₁, abs_mul, h₂, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb' : |y.re - z.re| ≤ 19 / 1000 * s ^ 2 := by
    have hb'' := mul_le_mul hd hsum (by positivity) (by positivity)
    nlinarith [sq_nonneg s]
  exact ⟨hy, by linarith [abs_sub_abs_le_abs_sub y.re z.re]⟩

private theorem Safe.ten_steps (hs : 0 < s) (hs' : s ^ 2 ≤ 3)
    (hp : |p.re| ≤ s ^ 2 / 8) (hp' : |p.im| ≤ s / 8)
    (hz : ‖z - p‖ < s ^ 2 / 200) : Safe s 10 z := by
  have hsq : ‖p‖ ^ 2 ≤ (s / 4) ^ 2 := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) hp 2
    have hb := pow_le_pow_left₀ (abs_nonneg _) hp' 2
    rw [sq_abs] at ha hb
    rw [Complex.sq_norm, normSq_apply]
    nlinarith [mul_le_mul_of_nonneg_right hs' (sq_nonneg s)]
  have hnorm : ‖p‖ ≤ s / 4 := by nlinarith [norm_nonneg p]
  constructor
  · push_cast
    nlinarith [norm_le_norm_sub_add z p, show s ≤ 2 by nlinarith]
  · have hre := abs_re_le_norm (z - p)
    rw [sub_re] at hre
    push_cast
    linarith [abs_sub_abs_le_abs_sub z.re p.re, sq_nonneg s]

private structure Path (m n : ℕ) (r s : ℝ) (f : ℂ ≃ᵢ ℂ) (k : ℕ) : Prop where
  forward : ∀ {l z}, Safe s (l + k) z → Safe s l (f z) ∧ f z ∈ orbit m n r r z
  backward : ∀ {l z}, Safe s (l + k) (f z) → Safe s l z ∧ f z ∈ orbit m n r r z

variable {f g : ℂ ≃ᵢ ℂ}

private theorem Path.trans (hf : Path m n r s f k) (hg : Path m n r s g l) :
    Path m n r s (f.trans g) (k + l) := by
  constructor
  · intro i z hz
    rw [Nat.add_comm k l, ← Nat.add_assoc] at hz
    obtain ⟨h₁, h₂⟩ := hf.forward hz
    obtain ⟨h₃, h₄⟩ := hg.forward h₁
    exact ⟨h₃, (CriticalRadius.orbit_eq_of_mem h₂).subset h₄⟩
  · intro i z hz
    rw [← Nat.add_assoc] at hz
    obtain ⟨h₁, h₂⟩ := hg.backward (z := f z) hz
    obtain ⟨h₃, h₄⟩ := hf.backward h₁
    exact ⟨h₃, (CriticalRadius.orbit_eq_of_mem h₄).subset h₂⟩

private theorem Path.difference (hf : Path m n r s f k) (hg : Path m n r s g k)
    {w : ℂ} (hw : ∀ y, f y + w = g y) (hz : Safe s (k + k) z) :
    z + w ∈ orbit m n r r z := by
  obtain ⟨h₁, h₂⟩ := hf.backward (z := f.symm z) (by rwa [f.apply_symm_apply] : Safe s (k + k) _)
  rw [f.apply_symm_apply] at h₂
  rw [CriticalRadius.orbit_eq_of_mem h₂, ← f.apply_symm_apply z, hw, f.apply_symm_apply]
  exact (hg.forward (l := 0) (by rwa [zero_add])).2

private theorem single_turn (hc : c = leftCenter ∨ c = rightCenter) (hs : 0 ≤ s)
    (hr : 1 < r) (he : s ^ 2 = r ^ 2 - 1) (hg : diskPerm l c r ∈ GG m n r r)
    (hd : ‖1 - phase l‖ ≤ 4 / 125 * s) :
    Path m n r s (rotationIsometry l c) 1 := by
  let f := rotationIsometry l c
  have hc' : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp [leftCenter, rightCenter]
  have hnorm (x : ℂ) : |‖f x‖ - ‖x‖| ≤ 4 / 125 * s := by
    have hdist : dist (f x) (f 0) = ‖x‖ := by rw [f.dist_eq, dist_zero_right]
    have h₀ : ‖f 0‖ ≤ 4 / 125 * s := by
      change ‖rotation l c 0‖ ≤ _
      rw [show rotation l c 0 = (1 - phase l) * c by unfold rotation phase; ring,
        norm_mul, hc', mul_one]
      exact hd
    rw [← dist_zero_right (f x), ← hdist]
    rw [dist_comm (f x) 0, dist_comm (f x) (f 0)]
    exact (abs_dist_sub_le 0 (f 0) (f x)).trans (by simpa using h₀)
  have horb {k : ℕ} {x : ℂ} (hx : Safe s k x) : f x ∈ orbit m n r r x := by
    have h := apply_mem_orbit hg (mem_orbit_self m n r r x)
    rwa [diskPerm_apply, diskRotation_of_mem (hx.inside hs hr he hc)] at h
  constructor
  · intro i x hx
    exact ⟨hx.step hs hc (dist_rotation l c x) (hnorm x), horb hx⟩
  · intro i x hx
    have h := hx.step hs hc (dist_rotation l c x).symm (by rw [abs_sub_comm]; exact hnorm x)
    exact ⟨h, horb h⟩

private theorem Path.rotated (hf : Path m n r s f k) (hg : Path m n r s g k)
    {w : ℂ} (hw : ∀ y, f y + w = g y) (ha : Path m n r s (rotationIsometry m leftCenter) 1)
    (j : ℕ) (hz : Safe s (k + j + (k + j)) z) :
    z + phase m ^ j * w ∈ orbit m n r r z := by
  induction j generalizing f g k w with
  | zero =>
    rw [pow_zero, one_mul]
    exact hf.difference hg hw hz
  | succ j ih =>
    rw [pow_succ, mul_assoc]
    apply ih (hf.trans ha) (hg.trans ha)
    · intro y
      change rotation m leftCenter (f y) + phase m * w = rotation m leftCenter (g y)
      rw [← hw]
      unfold rotation phase
      ring
    · rwa [show k + 1 + j = k + j.succ by omega]

private theorem phase_bound {L : ℕ} (hl : 7 ≤ l) (hL : 0 < L) (hle : L ≤ l)
    (hs : 0 < s) (h : 40000 / (L : ℝ) ^ 2 ≤ s ^ 2) :
    0 < ‖1 - phase l‖ ∧ ‖1 - phase l‖ ≤ 4 / 125 * s := by
  have hn := (contraction_spec (.inr hl)).2.1
  rw [contraction, ite_eq_right (by omega)] at hn
  have hL' : (0 : ℝ) < L := by positivity
  have hlo : 200 / (L : ℝ) ≤ s := by
    have hs' : (200 / (L : ℝ)) ^ 2 ≤ s ^ 2 := by rw [div_pow]; norm_num; exact h
    nlinarith
  refine ⟨hn, ?_⟩
  rw [phase, norm_sub_rev,
    show -(2 * π * I / l) = I * ((-(2 * π / l) : ℝ) : ℂ) by push_cast; ring]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_neg, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (32 / 5) / (L : ℝ) := div_le_div₀ (by norm_num) (by linarith [Real.pi_lt_d2])
      hL' (by exact_mod_cast hle)
    _ = 4 / 125 * (200 / (L : ℝ)) := by ring
    _ ≤ _ := by gcongr

private theorem box_interior (hm : 7 ≤ m) (hn : 7 ≤ n) (hs : 0 < s) (hs' : s ^ 2 ≤ 3)
    (hr : 1 < r) (he : s ^ 2 = r ^ 2 - 1) (h : 40000 / (min m n : ℕ) ^ 2 ≤ s ^ 2)
    (hq : |q.re| ≤ s ^ 2 / 8) (hq' : |q.im| ≤ s / 8)
    (hqS : q ∈ closure (orbit m n r r p)) :
    q ∈ interior (closure (orbit m n r r p)) := by
  have hL : 0 < min m n := by omega
  obtain ⟨ha, ha'⟩ := phase_bound hm hL (min_le_left _ _) hs h
  obtain ⟨hb, hb'⟩ := phase_bound hn hL (min_le_right _ _) hs h
  have A := single_turn (Or.inl rfl) hs.le hr he (permA_mem_GG m n r r) ha'
  have B := single_turn (Or.inr rfl) hs.le hr he (permB_mem_GG m n r r) hb'
  let w := 2 * (1 - phase m) * (1 - phase n)
  have hw₀ : w ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (norm_pos_iff.mp ha)) (norm_pos_iff.mp hb)
  have hw (x : ℂ) : rotation m leftCenter (rotation n rightCenter x) + w =
      rotation n rightCenter (rotation m leftCenter x) := by
    unfold rotation leftCenter rightCenter w phase
    ring
  refine mem_interior_closure_orbit_of_four_steps hm (c := q) (D := s ^ 2 / 200)
    hw₀ ?_ hqS ?_
  · intro j hj x hx
    have hz : Safe s (2 + j + (2 + j)) x :=
      (Safe.ten_steps hs hs' hq hq' hx).mono hs.le (by omega)
    constructor
    · exact (B.trans A).rotated (A.trans B) hw A j hz
    · rw [sub_eq_add_neg, ← mul_neg]
      exact (A.trans B).rotated (B.trans A) (fun y ↦ by
        change rotation n rightCenter (rotation m leftCenter y) + -w = _
        rw [← hw y, add_neg_cancel_right]
        rfl) A j hz
  · unfold w
    rw [sub_self, norm_zero, zero_add, norm_mul, norm_mul, Complex.norm_ofNat]
    calc
      _ ≤ 2 * (2 * (4 / 125 * s) * (4 / 125 * s)) := by gcongr
      _ < _ := by nlinarith [sq_pos_of_pos hs]

private theorem convex_box (s : ℝ) :
    Convex ℝ {z : ℂ | |z.re| ≤ s ^ 2 / 8 ∧ |z.im| ≤ s / 8} := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  have haux {u v t : ℝ} (hu : |u| ≤ t) (hv : |v| ≤ t) : |a * u + b * v| ≤ t := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc
      _ ≤ a * t + b * t := by gcongr
      _ = t := by rw [← add_mul, hab, one_mul]
  simpa [smul_re, smul_im] using And.intro (haux hx hy) (haux hx' hy')

private theorem interior_quadratic_box (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hr : 1 < r) (hr' : r ≤ 2) (h : 40000 / (min m n : ℕ) ^ 2 ≤ r ^ 2 - 1)
    (hp : |p.re| ≤ (r ^ 2 - 1) / 8) (hp' : |p.im| ≤ √(r ^ 2 - 1) / 8)
    (hq : |q.re| ≤ (r ^ 2 - 1) / 8) (hq' : |q.im| ≤ √(r ^ 2 - 1) / 8) :
    q ∈ interior (closure (orbit m n r r p)) := by
  let s := √(r ^ 2 - 1)
  have hpos : 0 < r ^ 2 - 1 := by nlinarith
  have hs : 0 < s := Real.sqrt_pos.mpr hpos
  have he : s ^ 2 = r ^ 2 - 1 := Real.sq_sqrt hpos.le
  have hs' : s ^ 2 ≤ 3 := by nlinarith
  let K := {z : ℂ | |z.re| ≤ s ^ 2 / 8 ∧ |z.im| ≤ s / 8}
  let S := closure (orbit m n r r p)
  rw [← he] at h hp hq
  have hloc : ∀ x ∈ S ∩ K, x ∈ interior S :=
    fun x hx ↦ box_interior hm hn hs hs' hr he h hx.2.1 hx.2.2 hx.1
  have hpK : p ∈ K := ⟨hp, hp'⟩
  have hsub : K ⊆ interior S := by
    apply (convex_box s).isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨p, hpK, hloc p ⟨subset_closure (mem_orbit_self _ _ _ _ _), hpK⟩⟩
    rintro x ⟨hx, hx'⟩
    exact hloc x ⟨closure_minimal interior_subset isClosed_closure hx, hx'⟩
  exact hsub ⟨hq, hq'⟩

/-- A rectangle of local density with a margin quadratic in the larger turn angle. -/
theorem mem_closure_orbit_of_quadratic_margin (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hr : 1 < r) (hr' : r ≤ 2) (h : 40000 / (min m n : ℕ) ^ 2 ≤ r ^ 2 - 1)
    (hp : |p.re| ≤ (r ^ 2 - 1) / 8) (hp' : |p.im| ≤ √(r ^ 2 - 1) / 8)
    (hq : |q.re| ≤ (r ^ 2 - 1) / 8) (hq' : |q.im| ≤ √(r ^ 2 - 1) / 8) :
    q ∈ closure (orbit m n r r p) := by
  exact interior_subset (interior_quadratic_box hm hn hr hr' h hp hp' hq hq')

/-- Every seed in the rectangle of local density has infinite orbit. -/
theorem infinite_orbit_of_quadratic_margin (hm : 7 ≤ m) (hn : 7 ≤ n)
    (hr : 1 < r) (hr' : r ≤ 2) (h : 40000 / (min m n : ℕ) ^ 2 ≤ r ^ 2 - 1)
    (hp : |p.re| ≤ (r ^ 2 - 1) / 8) (hp' : |p.im| ≤ √(r ^ 2 - 1) / 8) :
    (orbit m n r r p).Infinite := by
  intro hf
  have hmem := interior_quadratic_box hm hn hr hr' h hp hp' hp hp'
  obtain ⟨q, hq, hmiss⟩ := (hf.countable.dense_compl ℝ).inter_open_nonempty _
    isOpen_interior ⟨p, hmem⟩
  exact hmiss (hf.isClosed.closure_subset (interior_subset hq))

end TDCSG.Supercritical
