/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.Orbit
public import TDCSG.Supercritical.Equality
import TDCSG.Family.FrameSet
import TDCSG.CriticalRadius.IntervalOrbit
import TDCSG.Finiteness

/-!
# Density dichotomy for exterior orbits

At order at least three, a mobile orbit has the same closure as the mobile set
iff the order is noncrystallographic. At crystallographic orders each bounded
piece of the orbit is finite.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical

namespace TDCSG.Exterior

variable {n : ℕ} {r : ℝ} {x : ℂ}

/-- Unrestricted affine words approximate any target by using a sufficiently large
auxiliary interior radius. -/
theorem dense_globalWord (hn : Admissible n n) (x : ℂ) :
    Dense {y | ∃ w, globalWord n w x = y} := by
  intro y
  obtain ⟨R, hR⟩ := exists_gt (max (superRadius n n) (max (dist x leftCenter) (dist y leftCenter)))
  obtain ⟨hs, hx, hy⟩ := by simpa only [max_lt_iff] using hR
  have ha : x ∈ closedUnion R := .inl (mem_closedBall.mpr hx.le)
  have hb : y ∈ closedUnion R := .inl (mem_closedBall.mpr hy.le)
  apply closure_mono _ ((allDense_of_superRadius_lt hn hs).2 x ha hb)
  rw [← image_reachableFrames_eq_orbit (show n ≠ 0 from ne_of_gt (lt_of_lt_of_le (by decide) hn.1))]
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨w, -, he, -⟩ := exists_word_of_reachableFrame hf
  exact ⟨w, he x⟩

/-- The exterior orbit is dense throughout the mobile set, for every radius. -/
theorem closure_orbit (hn : Admissible n n) (hx : Mobile r x) :
    closure (orbit n r x) = closure {y | Mobile r y} := by
  refine le_antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
  · rintro _ ⟨w, rfl⟩
    exact hx.run n w
  · intro y hy
    have he : orbit n r x = {z | ∃ w, globalWord n w x = z} ∩ {z | Mobile r z} :=
      Set.ext fun _ ↦ (mem_orbit_iff hn.1 hx).trans and_comm
    rw [he]
    exact (isOpen_mobile r).closure_inter ⟨dense_globalWord hn x y, hy⟩

private theorem global_mem_interior (n : ℕ) (w : List Letter) (x : ℂ) :
    ∃ R : ℝ, globalWord n w x ∈ TDCSG.orbit n n R R x := by
  have hv : ∃ R : ℝ, WordValid n R w x x := by
    induction w generalizing x with
    | nil => exact ⟨0, trivial⟩
    | cons l w ih =>
      obtain ⟨R, hw⟩ := ih (l.glob n x)
      exact ⟨max R (dist x l.center), mem_closedBall.mpr (le_max_right ..),
        mem_closedBall.mpr (le_max_right ..), hw.mono (le_max_left ..)⟩
  obtain ⟨R, hR⟩ := hv
  refine ⟨R, ?_⟩
  rw [← IntervalWalk.applyWord_eq_globalWord_of_valid hR]
  exact applyWord_mem_orbit _ (mem_orbit_self ..)

open Complex
open scoped Real

private theorem finite_lattice_section {η : ℂ} {p q : ℤ} (hη : η ^ 2 = p * η + q)
    (hc : star η = p - η) (him : η.im ≠ 0) (hf : exp (-(2 * π * I / n)) ∈ intLattice η)
    (R : ℝ) : ({y | ∃ w, globalWord n w x = y} ∩ closedBall 0 R).Finite := by
  apply (((intLattice.finite_inter_closedBall him 1).prod
    (intLattice.finite_inter_closedBall him (R + ‖x‖))).image
      (fun ut : ℂ × ℂ ↦ ut.1 * x + ut.2)).subset
  rintro _ ⟨⟨w, rfl⟩, hy⟩
  obtain ⟨_, g, hg, he⟩ := global_mem_interior n w x
  obtain ⟨u, hu, hu1, t, ht, e⟩ := exists_affine hη hc hf hf hg x
  rw [he] at e
  refine ⟨(u, t), ⟨⟨hu, by simp [hu1]⟩, ⟨ht, ?_⟩⟩, e.symm⟩
  rw [mem_closedBall, dist_zero_right] at hy ⊢
  have h : t = globalWord n w x - u * x := by rw [e]; ring
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add hy (by rw [norm_mul, hu1, one_mul]))

/-- At crystallographic orders even a bounded part of an exterior orbit is finite. -/
theorem finite_orbit_inter_closedBall (hn : 2 < n) (h : ¬ Admissible n n)
    (r : ℝ) (x : ℂ) (R : ℝ) : (orbit n r x ∩ closedBall 0 R).Finite := by
  by_cases hx : Mobile r x
  · suffices hf : ({y | ∃ w, globalWord n w x = y} ∩ closedBall 0 R).Finite from
      hf.subset fun _ hy ↦ ⟨((mem_orbit_iff hn hx).mp hy.1).2, hy.2⟩
    have hm : Nat.lcm n n ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
      by_contra h'
      exact h ⟨hn, hn, h'⟩
    rcases (lcm_mem_iff n n).mp hm with ⟨h4, -⟩ | ⟨h6, -⟩
    · refine finite_lattice_section I_sq_eq_int_mul_add conj_I_eq_int_sub (by simp) ?_ _
      rw [exp_rotationAngle_eq_pow (by norm_num) h4, exp_neg_two_pi_I_div_four]
      exact intLattice.pow_mem I_sq_eq_int_mul_add (intLattice.neg_mem intLattice.self_mem) _
    · refine finite_lattice_section exp_neg_two_pi_I_div_six_sq conj_exp_neg_two_pi_I_div_six
        im_exp_neg_two_pi_I_div_six_ne_zero ?_ _
      rw [exp_rotationAngle_eq_pow (by norm_num) h6]
      exact intLattice.pow_mem exp_neg_two_pi_I_div_six_sq intLattice.self_mem _
  · rw [orbit_of_not_mobile hx]
    exact (finite_singleton _).inter_of_left _

theorem isClosed_orbit (hn : 2 < n) (h : ¬ Admissible n n) (r : ℝ) (x : ℂ) :
    IsClosed (orbit n r x) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  obtain ⟨R, hR⟩ := exists_gt (dist y 0)
  have hs := (finite_orbit_inter_closedBall hn h r x R).isClosed
  have hz := isOpen_ball.closure_inter (s := orbit n r x) ⟨hy, mem_ball.mpr hR⟩
  exact (closure_minimal (inter_subset_inter_right _ ball_subset_closedBall) hs hz).1

/-- The order alone decides density in the mobile set. -/
theorem closure_orbit_iff (hn : 2 < n) (hx : Mobile r x) :
    closure (orbit n r x) = closure {y | Mobile r y} ↔ Admissible n n := by
  refine ⟨fun he ↦ ?_, fun h ↦ closure_orbit h hx⟩
  by_contra h
  rw [(isClosed_orbit hn h r x).closure_eq] at he
  obtain ⟨R, hR⟩ := exists_gt (dist x 0)
  apply infinite_of_mem_nhds x _ (finite_orbit_inter_closedBall hn h r x R)
  rw [he]
  exact Filter.inter_mem (Filter.mem_of_superset ((isOpen_mobile r).mem_nhds hx) subset_closure)
    (closedBall_mem_nhds_of_mem hR)

end TDCSG.Exterior

end
