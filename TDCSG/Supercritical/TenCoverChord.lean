/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.OverlapSector
public import TDCSG.Suspension.ClockWords
import TDCSG.Suspension.ItineraryValidity
import TDCSG.CriticalRadius.Statements

/-!
# The order-ten chord as a target for overlap orbits

At the first radius each interior point of the critical chord has infinite orbit.
At the three-polygon contact radius this persists in two closed rectangles, one
along the chord and one along its reflection in the real axis.
-/

@[expose] public section

open Complex Metric Set TDCSG.Suspension
open scoped Real goldenRatio ComplexConjugate

namespace TDCSG.Supercritical.TenCover

/-- The first omitted switch of the three-polygon trap. -/
noncomputable def radius : ℝ := √(34 - 14 * √5)

theorem sqrt_five_bounds : 2.236 < √5 ∧ √5 < 2.2361 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

theorem radius_bounds : 1.64 < radius ∧ radius < 1.7 :=
  ⟨Real.lt_sqrt_of_sq_lt (by linarith [sqrt_five_bounds.2]),
    (Real.sqrt_lt' (by norm_num)).2 (by linarith [sqrt_five_bounds.1])⟩

private theorem chord_margin : criticalRadius 10 + 19 / 200 ≤ radius := by
  have h : criticalRadius 10 < 1.544 := by
    rw [CriticalRadius.criticalRadius_ten, Real.goldenRatio]
    exact (Real.sqrt_lt' (by norm_num)).2 (by linarith [sqrt_five_bounds.1])
  linarith [radius_bounds.1]

private theorem chord_phase_infinite {n : ℕ} (C : Chord n) (hi : Irrational C.tau)
    {u : ℝ} (hu : u ∈ Ico 0 1) :
    (orbit n n (criticalRadius n) (criticalRadius n) (C.point (C.phase u))).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ C.point (C.phase (Int.fract (u + k * C.tau)))) ?_ ?_
  · have hinj : Function.Injective (fun x ↦ C.point (C.phase x)) := by
      intro x y he
      have h : (2 * x - 1) * C.half = (2 * y - 1) * C.half :=
        smul_left_injective ℝ C.dir_ne he
      linarith [mul_right_cancel₀ C.half_pos.ne' h]
    intro i j hij
    obtain ⟨m, hm⟩ := Int.fract_eq_fract.mp (hinj hij)
    by_contra h
    have hn : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    apply (hi.intCast_mul hn).ne_int m
    push_cast
    linear_combination hm
  · intro k
    induction k with
    | zero =>
      simpa [Int.fract_eq_self.mpr hu] using
        mem_orbit_self n n (criticalRadius n) (criticalRadius n) (C.point (C.phase u))
    | succ k ih =>
      let t := Int.fract (u + k * C.tau)
      have ht : t ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have h := applyWord_mem_orbit (C.word (C.phase t)) ih
      rw [C.applyWord_eq (C.phase_mem ht), C.next_phase ht] at h
      simpa [t, Int.fract_fract_add, Nat.cast_succ, add_mul, add_assoc] using h

/-- Every interior phase of the critical tenfold chord has infinite orbit. -/
theorem infinite_orbit_tenChord {s : ℝ} (hs : |s| < √5) :
    (orbit 10 10 (criticalRadius 10) (criticalRadius 10) (tenChord.point s)).Infinite := by
  have hh : tenChord.half = √5 := by
    change 2 * φ - 1 = _
    rw [Real.goldenRatio]
    ring
  let t := (s + √5) / (2 * √5)
  have ht : t ∈ Ico 0 1 :=
    ⟨div_nonneg (by linarith [(abs_lt.mp hs).1]) (by positivity),
      (div_lt_one (by positivity)).2 (by linarith [(abs_lt.mp hs).2])⟩
  have he : tenChord.phase t = s := by
    rw [Chord.phase, hh]
    unfold t
    field_simp
    ring
  rw [← he]
  exact chord_phase_infinite tenChord (tenChord_tau.symm ▸ beta_irrational) ht

/-- Coordinates in the orthonormal frame with first axis along a unit direction. -/
noncomputable def target (d : ℂ) : Set ℂ :=
  {z | |(z * conj d).re| ≤ 447 / 200 ∧ |(z * conj d).im| ≤ 19 / 200}

theorem convex_target (d : ℂ) : Convex ℝ (target d) := by
  intro x hx y hy a b ha hb hab
  have bound {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ r) : |a * u + b * v| ≤ r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)).trans
      (by rw [← add_mul, hab, one_mul])
  change |((a • x + b • y) * conj d).re| ≤ _ ∧ |((a • x + b • y) * conj d).im| ≤ _
  simp only [add_mul, smul_mul_assoc, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  exact ⟨bound hx.1 hy.1, bound hx.2 hy.2⟩

/-- Orthogonal projection into the interior of a chord, followed by transport
through the available radius margin, proves infinitude throughout a target. -/
theorem infinite_orbit_of_mem_target {d z : ℂ}
    (hd : d = tenChord.dir ∨ d = conj tenChord.dir) (hz : z ∈ target d) :
    (orbit 10 10 radius radius z).Infinite := by
  have hu : ‖tenChord.dir‖ = 1 := by
    change ‖Five.Cyc.embed Ten.dirU‖ = _
    rw [Ten.embed_dirU, norm_pow, Five.norm_zeta, one_pow]
  have hu' : ‖d‖ = 1 := by rcases hd with rfl | rfl <;> simp [hu]
  let v := z * conj d
  have hv : |v.re| < √5 := hz.1.trans_lt (by linarith [sqrt_five_bounds.1])
  have hmem : v.re • d ∈ ({tenChord.point v.re, -tenChord.point v.re,
      conj (tenChord.point v.re), -conj (tenChord.point v.re)} : Set ℂ) := by
    rcases hd with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (by simp [Chord.point, real_smul])))
  apply infinite_orbit_of_mem_seed_symmetry_ball (by decide) (infinite_orbit_tenChord hv)
    hmem chord_margin
  have he : v * d = z := by simp [v, mul_assoc, conj_mul', hu']
  rw [mem_closedBall, dist_eq_norm, real_smul, ← he, ← sub_mul, norm_mul, hu', mul_one,
    show v - (v.re : ℂ) = v.im * I by linear_combination v.re_add_im.symm,
    norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  exact hz.2

end TDCSG.Supercritical.TenCover
