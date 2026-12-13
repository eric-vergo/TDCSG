/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Supercritical.Existence
import Mathlib.Algebra.Polynomial.Roots
import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.DiskUnion

/-!
# Small translations from an infinite orbit

At a larger radius, each orbit path transports a whole ball of perturbations with one of
finitely many linear parts. Two nearby endpoints with the same linear part yield a small
translation on a fixed neighborhood of the initial point.
-/

public section

open Complex Metric Polynomial Set
open scoped Real

namespace TDCSG.Supercritical

variable {m n : ℕ} {r s : ℝ} {x : ℂ}

private def transports (m n : ℕ) (r s : ℝ) (x q u : ℂ) : Prop :=
  ∀ y ∈ closedBall x (s - r), q + u * (y - x) ∈ orbit m n s s y

private theorem transport_orbit (hm : 0 < m) (hn : 0 < n) (r s : ℝ) (x : ℂ) :
    orbit m n r r x ⊆ {q | ∃ u ∈ nthRootsFinset (m.lcm n) (1 : ℂ),
      transports m n r s x q u} := by
  let L := m.lcm n
  have hL : 0 < L := Nat.lcm_pos hm hn
  let S := {q | ∃ u ∈ nthRootsFinset L (1 : ℂ), transports m n r s x q u}
  have hpres {k : ℕ} {c : ℂ} (hk : 0 < k) (hd : k ∣ L)
      (hg : diskPerm k c s ∈ GG m n s s) : diskPerm k c r ∈ preserving S := by
    apply mem_preserving_of_mapsTo hk.ne' (iterate_diskRotation_self hk.ne' c r)
    rintro q ⟨u, hu, ht⟩
    rw [diskPerm_apply]
    by_cases hq : q ∈ closedBall c r
    · rw [diskRotation_of_mem hq]
      let z := exp (-(2 * π * I / k))
      have hz : z ∈ nthRootsFinset L (1 : ℂ) := by
        apply (mem_nthRootsFinset hL _).2
        obtain ⟨a, ha⟩ := hd
        rw [ha, pow_mul, exp_rotationAngle_pow_self hk.ne', one_pow]
      refine ⟨z * u, by simpa only [one_mul] using mul_mem_nthRootsFinset hz hu, ?_⟩
      intro y hy
      have hu' : ‖u‖ = 1 := by
        apply (pow_left_inj₀ (norm_nonneg u) zero_le_one hL.ne').1
        rw [← norm_pow, (mem_nthRootsFinset hL _).1 hu, norm_one, one_pow]
      have he : dist (q + u * (y - x)) q = dist y x := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hu', one_mul, dist_eq_norm]
      have hmem : q + u * (y - x) ∈ closedBall c s := by
        rw [mem_closedBall]
        linarith [dist_triangle (q + u * (y - x)) q c, mem_closedBall.mp hq,
          mem_closedBall.mp hy]
      have ha := apply_mem_orbit hg (ht y hy)
      rw [diskPerm_apply, diskRotation_of_mem hmem] at ha
      convert ha using 1
      unfold rotation z
      ring
    · rw [diskRotation_of_notMem hq]
      exact ⟨u, hu, ht⟩
  apply orbit_subset (S := S)
  · refine ⟨1, one_mem_nthRootsFinset hL, fun y _ ↦ ?_⟩
    simpa using mem_orbit_self m n s s y
  · exact hpres hm (Nat.dvd_lcm_left _ _) (permA_mem_GG m n s s)
  · exact hpres hn (Nat.dvd_lcm_right _ _) (permB_mem_GG m n s s)

/-- An orbit path transports perturbations up to and including the radius increase.
Its linear part is a root of unity of order dividing the least common multiple. -/
theorem exists_orbit_transport_of_mem (hm : 0 < m) (hn : 0 < n)
    {q : ℂ} (hq : q ∈ orbit m n r r x) :
    ∃ u : ℂ, u ^ (m.lcm n) = 1 ∧
      ∀ y ∈ closedBall x (s - r), q + u * (y - x) ∈ orbit m n s s y := by
  obtain ⟨u, hu, ht⟩ := transport_orbit hm hn r s x hq
  exact ⟨u, (mem_nthRootsFinset (Nat.lcm_pos hm hn) _).mp hu, ht⟩

private theorem close_pair (hm : 0 < m) (hn : 0 < n) (hx : x ∈ closedUnion r)
    (hinf : (orbit m n r r x).Infinite) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ a b : ℂ, a ≠ b ∧ dist a b < ε ∧
      transports m n r s x a u ∧ transports m n r s x b u := by
  classical
  have hK : IsCompact (closedUnion r) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p ↦ ball p (ε / 2)) (fun _ ↦ isOpen_ball)
    fun p _ ↦ mem_iUnion.2 ⟨p, mem_ball_self (by positivity)⟩
  let B (u p : ℂ) := {q ∈ ball p (ε / 2) | transports m n r s x q u}
  let U := nthRootsFinset (m.lcm n) (1 : ℂ)
  by_contra hf
  have hB (u : ℂ) (hu : u ∈ U) (p : ℂ) : (B u p).Subsingleton := by
    have hL := Nat.lcm_pos hm hn
    have hu' : ‖u‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg u) zero_le_one hL.ne').1
      rw [← norm_pow, (mem_nthRootsFinset hL _).1 hu, norm_one, one_pow]
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    by_contra hne
    exact hf ⟨u, hu', a, b, hne, by
      linarith [dist_triangle_right a b p, mem_ball.mp ha, mem_ball.mp hb], ha', hb'⟩
  refine hinf ((U.finite_toSet.biUnion fun u hu ↦
    t.finite_toSet.biUnion fun p _ ↦ (hB u hu p).finite).subset ?_)
  intro q hq
  obtain ⟨u, hu, hu'⟩ := transport_orbit hm hn r s x hq
  obtain ⟨p, hp, hqp⟩ :=
    mem_iUnion₂.mp (ht (closure_orbit_subset_closedUnion hx (subset_closure hq)))
  exact mem_iUnion₂.mpr ⟨u, hu, mem_iUnion₂.mpr ⟨p, hp, hqp, hu'⟩⟩

/-- Every infinite orbit supplies arbitrarily small nontrivial translations on a fixed
ball when the radius is increased. -/
theorem localShifts_of_infinite (hm : 0 < m) (hn : 0 < n) (hrs : r < s)
    (hx : x ∈ closedUnion r) (hinf : (orbit m n r r x).Infinite) :
    ∃ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ v : ℂ, v ≠ 0 ∧ ‖v‖ < ε ∧
      ∀ y ∈ ball x δ, y + v ∈ orbit m n s s y := by
  have hd : 0 < (s - r) / 2 := by linarith
  refine ⟨_, hd, fun ε hε ↦ ?_⟩
  obtain ⟨u, hu, a, b, hab, hdab, ha, hb⟩ :=
    close_pair hm hn hx hinf s (lt_min hε hd)
  let v := (a - b) / u
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hv : ‖v‖ = dist a b := by simp [v, hu, dist_eq_norm]
  refine ⟨v, div_ne_zero (sub_ne_zero.mpr hab) hu₀, hv.trans_lt (lt_min_iff.mp hdab).1, ?_⟩
  intro y hy
  have hy' := mem_ball.mp hy
  have hya := ha y (mem_closedBall.mpr (by linarith))
  have hyb := hb (y + v) (mem_closedBall.mpr (by
    have he : dist (y + v) y = ‖v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    linarith [(lt_min_iff.mp hdab).2, dist_triangle (y + v) y x]))
  have he : b + u * (y + v - x) = a + u * (y - x) := by
    unfold v
    field_simp
    ring
  rw [he] at hyb
  rw [← CriticalRadius.orbit_eq_of_mem hya, CriticalRadius.orbit_eq_of_mem hyb]
  exact mem_orbit_self _ _ _ _ _

/-- Above universal infinitude every interior point has a neighborhood admitting
arbitrarily short translations along orbits. -/
theorem localShifts_of_allInfinite (h : Admissible m n) (hr : 2 ≤ r) (hrs : r < s)
    (hall : AllInfinite m n r (closedUnion r)) (hx : x ∈ openUnion s) :
    ∃ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ v : ℂ, v ≠ 0 ∧ ‖v‖ < ε ∧
      ∀ y ∈ ball x δ, y + v ∈ orbit m n s s y := by
  obtain ⟨t, hrt, hts, hxt⟩ : ∃ t, r ≤ t ∧ t < s ∧ x ∈ closedUnion t := by
    rcases hx with hx | hx
    · exact ⟨_, le_max_left _ _, max_lt hrs (mem_ball.mp hx),
        Or.inl (mem_closedBall.mpr (le_max_right _ _))⟩
    · exact ⟨_, le_max_left _ _, max_lt hrs (mem_ball.mp hx),
        Or.inr (mem_closedBall.mpr (le_max_right _ _))⟩
  exact localShifts_of_infinite (by linarith [h.left_le]) (by linarith [h.right_le]) hts hxt
    ((hall.mono_radius h.left_le h.right_le h.orders hr hrt).2 x hxt)

end TDCSG.Supercritical
