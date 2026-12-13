/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SplitChord
public import Mathlib.Algebra.IsPrimePow
import TDCSG.CriticalRadius.QuarticCosets
import TDCSG.CriticalRadius.SliceWidthField
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# A unique pulled-back boundary center

Suppose a critical switch ray lies on finitely many parallel lines, its radius is
transcendental and its normalized width support has at least three heights. Each
radius vector in this height class avoids every line with algebraic coefficients.
Consequently all boundary contacts in the orbit of such a vector based at a disk
center pull back to that same center. At prime power orders the physical disk
label is also fixed.
-/

public section

namespace TDCSG.CriticalRadius

open Complex IntermediateField Metric Polynomial Set

private theorem ReachableFrame.exists_center_polynomial {n : ℕ} {r : ℝ} {z d e : ℂ}
    {f : ℂ × ℂ} (hf : ReachableFrame n r z f)
    (hde : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), c = d ∨ c = e) :
    ∃ P : ℤ[X], P.eval 1 = 0 ∧
      f.1 * d + f.2 = d + (e - d) * aeval (Letter.factor n .a) P := by
  induction hf with
  | one => exact ⟨0, eval_zero, by simp⟩
  | @step u b c _ hc _ ih =>
    obtain ⟨P, hP, hval⟩ := ih
    change u * d + b = _ at hval
    rcases hde c hc with rfl | rfl
    · refine ⟨X * P, by simp [hP], ?_⟩
      simp only [map_mul, aeval_X]
      linear_combination Letter.factor n .a * hval
    · refine ⟨1 + X * (P - 1), by simp [hP], ?_⟩
      simp only [map_add, map_one, map_mul, aeval_X, map_sub]
      linear_combination Letter.factor n .a * hval

/-- At a prime power order, a reachable frame taking a disk center to a disk center
fixes that center. This is independent of the radius and seed. -/
theorem ReachableFrame.center_eq_of_isPrimePow {n : ℕ} {r : ℝ} {z d e : ℂ} {f : ℂ × ℂ}
    (hf : ReachableFrame n r z f) (hpow : IsPrimePow n)
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (he : e ∈ ({leftCenter, rightCenter} : Set ℂ)) (heq : f.1 * d + f.2 = e) : e = d := by
  by_contra hne
  have hde : ∀ c ∈ ({leftCenter, rightCenter} : Set ℂ), c = d ∨ c = e := by
    simp only [mem_insert_iff, mem_singleton_iff] at hd he ⊢
    grind
  obtain ⟨P, hP, hval⟩ := hf.exists_center_polynomial hde
  have hroot : aeval (Letter.factor n .a) (1 - P) = 0 := by
    rw [map_sub, map_one]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hval - heq
  have hprim := isPrimitiveRoot_factor hpow.ne_zero
  have hdvd := minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hpow.pos) hroot
  rw [← cyclotomic_eq_minpoly hprim hpow.pos] at hdvd
  have hdiv : eval 1 (cyclotomic n ℤ) ∣ eval 1 (1 - P) :=
    _root_.map_dvd (evalRingHom (1 : ℤ)) hdvd
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let : Fact p.Prime := ⟨hp⟩
  rw [eval_one_cyclotomic_prime_pow, eval_sub, eval_one, hP, sub_zero] at hdiv
  exact hp.not_dvd_one (by exact_mod_cast hdiv)

variable {n : ℕ} (hn : n ≠ 0) {p V : ℂ} {a c : ℕ → ℂ}
  (h : IsSwitchRay n (criticalRadius n) p a c) (hV : ‖V‖ = 1)
  (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
  {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
  (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
  (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y)) (hcard : 3 ≤ S.card)
  {x : ℂ} (hx : ‖x‖ = criticalRadius n) (hy : IsAlgebraic ℚ ((-x / V).im - Y))

include hn h hV hf hs htr hY hcard hx hy

namespace IsNormalizedWidthSupport

/-- Every nonzero algebraic multiple of a radius vector in the height class
has transcendental imaginary part. -/
theorem transcendental_im_mul_of_three_le_card {α : ℂ} (hα : IsAlgebraic ℚ α)
    (hα₀ : α ≠ 0) : Transcendental ℚ (α * x).im := by
  intro hlin
  let u := -x / V
  let β := -α * V
  let t := ((a j - p) / V).im
  let K := algebraicClosure ℚ ℝ
  let F := K⟮t⟯
  have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV h.infinite_range_pulledBack
    h.center h.step hf
  have hβ : IsAlgebraic ℚ β := hα.neg.mul hVa
  have hu : IsAlgebraic ℚ (u.im - t) := by
    simpa only [sub_sub_sub_cancel_right] using hy.sub hY
  have hmul : β * u = α * x := by
    simp only [β, u]
    field_simp
  rw [← hmul, mul_im] at hlin
  by_cases hi : β.im = 0
  · have hr : β.re ≠ 0 := fun he ↦
      mul_ne_zero (neg_ne_zero.mpr hα₀) hV₀ (Complex.ext he hi)
    apply transcendental_of_isAlgebraic_sub_slice_height hn hV h.infinite_range_pulledBack
      h.center h.active h.step hf j hu htr
    simpa only [hi, zero_mul, add_zero, ← mul_assoc, inv_mul_cancel₀ hr, one_mul] using
      (isAlgebraic_re hβ).inv.mul hlin
  have ha {d : ℝ} (hd : IsAlgebraic ℚ d) : d ∈ F :=
    F.algebraMap_mem ⟨_, mem_algebraicClosure_iff.mpr hd⟩
  have him : u.im ∈ F := by
    simpa only [sub_add_cancel] using F.add_mem (ha hu) (mem_adjoin_simple_self K t)
  have hre : u.re ∈ F := by
    have hm := F.sub_mem (ha hlin) (F.mul_mem (ha (isAlgebraic_re hβ)) him)
    simpa only [add_sub_cancel_left, mul_div_cancel_left₀ _ hi] using
      F.div_mem hm (ha (isAlgebraic_im hβ))
  apply sq_notMem_adjoin_slice_height_of_three_le_card hn h hV hf hs htr j hY hcard
  have hu' : ‖u‖ = criticalRadius n := by rw [show u = -x / V from rfl, norm_div, norm_neg,
    hV, div_one, hx]
  rw [← hu', Complex.sq_norm, normSq_apply]
  exact F.add_mem (F.mul_mem hre hre) (F.mul_mem him him)

/-- A radius vector in the height class lies on no real affine line with algebraic
coefficients. -/
theorem transcendental_linear_of_three_le_card {s t : ℝ} (hs' : IsAlgebraic ℚ s)
    (ht : IsAlgebraic ℚ t) (hne : s ≠ 0 ∨ t ≠ 0) :
    Transcendental ℚ (s * x.re + t * x.im) := by
  let α : ℂ := ⟨t, s⟩
  have hα : IsAlgebraic ℚ α := by
    have hI : IsAlgebraic ℚ I :=
      IsAlgebraic.of_pow (n := 2) (by decide) (I_sq ▸ isAlgebraic_one.neg)
    rw [← re_add_im α]
    exact ((isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).mpr ht).add
      (((isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).mpr hs').mul hI)
  have hα₀ : α ≠ 0 := fun he ↦ hne.elim (· (congrArg im he)) (· (congrArg re he))
  rw [add_comm]
  simpa only [mul_im, α] using
    transcendental_im_mul_of_three_le_card hn h hV hf hs htr j hY hcard hx hy hα hα₀

/-- No nonzero algebraic translation takes a radius vector in the height class
back to the circle, even at a different height. -/
theorem norm_add_eq_iff_of_three_le_card {δ : ℂ} (hδ : IsAlgebraic ℚ δ) :
    ‖x + δ‖ = criticalRadius n ↔ δ = 0 := by
  refine ⟨fun he ↦ ?_, by rintro rfl; rwa [add_zero]⟩
  by_contra hne
  have hne' : δ.re ≠ 0 ∨ δ.im ≠ 0 := not_and_or.mp (fun h ↦ hne (Complex.ext h.1 h.2))
  have hr := isAlgebraic_re hδ
  have hi := isAlgebraic_im hδ
  apply transcendental_linear_of_three_le_card hn h hV hf hs htr j hY hcard hx hy hr hi hne'
  have heq := congrArg (· ^ 2) (he.trans hx.symm)
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im] at heq
  have htwo : IsAlgebraic ℚ (2 : ℝ) := by simpa using isAlgebraic_natCast (R := ℚ) (A := ℝ) 2
  convert ((hr.mul hr).add (hi.mul hi)).neg.mul htwo.inv using 1
  linear_combination heq / 2

/-- A reachable frame makes a boundary contact precisely when the test center
pulls back to the initial center. -/
theorem frame_boundary_iff_of_three_le_card {d e : ℂ}
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (he : e ∈ ({leftCenter, rightCenter} : Set ℂ)) {f : ℂ × ℂ}
    (hframe : ReachableFrame n (criticalRadius n) (d + x) f) :
    f.1 * (d + x) + f.2 ∈ sphere e (criticalRadius n) ↔ f.1 * d + f.2 = e := by
  have hpow := hframe.pow_fst_eq_one hn
  have hα := isAlgebraic_of_pow_eq_one hn hpow
  have hnorm := norm_eq_one_of_pow_eq_one hpow hn
  have hne := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
  let δ := (f.1 * d + f.2 - e) / f.1
  have hδ : IsAlgebraic ℚ δ := by
    unfold δ
    rw [div_eq_mul_inv]
    exact (((hα.mul (isAlgebraic_of_mem_centers hd)).add (hframe.isAlgebraic_snd hn)).sub
      (isAlgebraic_of_mem_centers he)).mul hα.inv
  have heq : f.1 * (d + x) + f.2 - e = f.1 * (x + δ) := by
    unfold δ
    rw [mul_add f.1 x, mul_div_cancel₀ _ hne]
    ring
  rw [mem_sphere, dist_eq_norm, heq, norm_mul, hnorm, one_mul,
    norm_add_eq_iff_of_three_le_card hn h hV hf hs htr j hY hcard hx hy hδ]
  simp only [δ, div_eq_zero_iff, hne, or_false, sub_eq_zero]

/-- Every boundary contact in the full orbit is a rotation of the starting offset
about its own disk center. -/
theorem exists_rotation_of_orbit_boundary_of_three_le_card {d e z : ℂ}
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (he : e ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hz : z ∈ orbit n n (criticalRadius n) (criticalRadius n) (d + x))
    (hb : z ∈ sphere e (criticalRadius n)) : ∃ α : ℂ, α ^ n = 1 ∧ z = e + α * x := by
  rw [← image_reachableFrames_eq_orbit hn] at hz
  obtain ⟨f, hframe, rfl⟩ := hz
  have heq := (frame_boundary_iff_of_three_le_card hn h hV hf hs htr j hY hcard hx hy
    hd he hframe).mp hb
  exact ⟨f.1, ReachableFrame.pow_fst_eq_one hframe hn, by linear_combination heq⟩

/-- At prime power orders the full orbit meets the boundary exactly in the
rotations of the starting point about the starting center. -/
theorem orbit_boundary_iff_of_isPrimePow_of_three_le_card (hpow : IsPrimePow n)
    {d e z : ℂ} (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (he : e ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    z ∈ orbit n n (criticalRadius n) (criticalRadius n) (d + x) ∧
      z ∈ sphere e (criticalRadius n) ↔ e = d ∧ ∃ α : ℂ, α ^ n = 1 ∧ z = d + α * x := by
  constructor
  · rintro ⟨hz, hb⟩
    rw [← image_reachableFrames_eq_orbit hn] at hz
    obtain ⟨f, hframe, rfl⟩ := hz
    have heq := (frame_boundary_iff_of_three_le_card hn h hV hf hs htr j hY hcard hx hy
      hd he hframe).mp hb
    have hlabel := ReachableFrame.center_eq_of_isPrimePow hframe hpow hd he heq
    exact ⟨hlabel, f.1, ReachableFrame.pow_fst_eq_one hframe hn,
      by linear_combination heq + hlabel⟩
  · rintro ⟨hde, α, hα, rfl⟩
    subst e
    refine ⟨?_, by rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul,
      norm_eq_one_of_pow_eq_one hα hn, one_mul, hx]⟩
    let : NeZero n := ⟨hn⟩
    obtain ⟨k, _, rfl⟩ := (isPrimitiveRoot_factor hn).eq_pow_of_pow_eq_one hα
    have hmem : d + x ∈ closedBall d (criticalRadius n) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hx]
    have hrot := apply_mem_orbit (pow_mem (diskPerm_mem_GG_of_mem_centers hd) k)
      (mem_orbit_self n n (criticalRadius n) (criticalRadius n) (d + x))
    rw [Equiv.Perm.coe_pow, show ⇑(diskPerm n d (criticalRadius n)) =
      diskRotation n d (criticalRadius n) from rfl, iterate_diskRotation_of_mem hmem,
      iterate_rotation, add_sub_cancel_left] at hrot
    exact hrot

/-- No algebraic affine map sends the offset to a distinct radius vector of the
same height class. -/
theorem transcendental_sub_mul_of_three_le_card {w : ℂ} (hw : ‖w‖ = criticalRadius n)
    (hw' : IsAlgebraic ℚ ((-w / V).im - Y)) (hne : x ≠ w)
    {α : ℂ} (hα : IsAlgebraic ℚ α) : Transcendental ℚ (w - α * x) := by
  intro hδ
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV h.infinite_range_pulledBack
    h.center h.step hf
  have hα₁ : α = 1 := by
    by_contra hne'
    have hV₀ := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
    apply transcendental_im_mul_of_three_le_card hn h hV hf hs htr j hY hcard hx hy
      ((hα.sub isAlgebraic_one).mul hVa.inv) (mul_ne_zero (sub_ne_zero.mpr hne') (inv_ne_zero hV₀))
    have he : (α - 1) * V⁻¹ * x = -x / V - -w / V - (w - α * x) * V⁻¹ := by
      simp only [div_eq_mul_inv]
      ring
    rw [he, sub_im, sub_im]
    simpa only [sub_sub_sub_cancel_right] using (hy.sub hw').sub (isAlgebraic_im (hδ.mul hVa.inv))
  rw [hα₁, one_mul] at hδ
  apply hne
  exact (sub_eq_zero.mp ((norm_add_eq_iff_of_three_le_card hn h hV hf hs htr j hY hcard
    hx hy hδ).mp (by rw [add_sub_cancel, hw]))).symm

/-- Distinct offsets in the height class have disjoint full orbits for any choices
of the two disk labels. -/
theorem disjoint_orbits_of_three_le_card {w : ℂ} (hw : ‖w‖ = criticalRadius n)
    (hw' : IsAlgebraic ℚ ((-w / V).im - Y)) (hne : x ≠ w) {d e : ℂ}
    (hd : d ∈ ({leftCenter, rightCenter} : Set ℂ))
    (he : e ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    Disjoint (orbit n n (criticalRadius n) (criticalRadius n) (d + x))
      (orbit n n (criticalRadius n) (criticalRadius n) (e + w)) := by
  rw [Set.disjoint_left]
  intro z hxz hwz
  have hm : e + w ∈ orbit n n (criticalRadius n) (criticalRadius n) (d + x) := by
    rw [← orbit_eq_of_mem hxz, orbit_eq_of_mem hwz]
    exact mem_orbit_self _ _ _ _ _
  obtain ⟨α, hα, heq⟩ := exists_rotation_of_orbit_boundary_of_three_le_card
    hn h hV hf hs htr j hY hcard hx hy hd he hm (by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, hw])
  apply transcendental_sub_mul_of_three_le_card hn h hV hf hs htr j hY hcard hx hy hw hw'
    hne (isAlgebraic_of_pow_eq_one hn hα)
  rw [add_left_cancel heq, sub_self]
  exact isAlgebraic_zero

end IsNormalizedWidthSupport

end TDCSG.CriticalRadius
