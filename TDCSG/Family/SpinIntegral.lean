/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SpinKernel

import Mathlib.Algebra.Ring.GeomSum

/-!
# Integrality of spin phases and boundary distances

The affine displacement in coordinates based at the left centre is twice an algebraic
integer after subtracting the rotation given by the phase. A lift fixing the plane with
a nonsign phase forces integrality of the scaled squared radius.
-/

@[expose] public section

open Complex Equiv Filter Metric Set
open scoped BigOperators Topology

namespace TDCSG.Family

open CriticalRadius

private theorem isIntegral_spinLiftPhase {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) (z : ℂ) :
    IsIntegral ℤ (spinLiftPhase G z) := by
  apply IsIntegral.of_pow (show 0 < 2 * n by omega)
  rw [spinLiftPhase_pow hn hr hG]
  exact isIntegral_one

private theorem isIntegral_center_offset {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    IsIntegral ℤ ((c + 1) / 2) := by
  rcases mem_insert_iff.1 hc with h | h
  · simpa [h, leftCenter] using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  · simpa [mem_singleton_iff.1 h, rightCenter] using (isIntegral_one : IsIntegral ℤ (1 : ℂ))

private theorem isIntegral_spinLiftGenerator_displacement {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (z : ℂ) :
    IsIntegral ℤ ((spinPerm c (encode n r) z + 1 -
      spinLiftPhase (spinLiftGenerator n r c) z ^ 2 * (z + 1)) / 2) := by
  have hG : spinLiftGenerator n r c ∈ spinLiftGroup n r := by
    apply Subgroup.subset_closure
    rcases hc with h | h
    · rw [h]
      exact mem_insert _ _
    · rw [mem_singleton_iff.1 h]
      exact mem_insert_of_mem _ (mem_singleton _)
  have hphase := isIntegral_spinLiftPhase hn hr hG z
  rw [spinLiftPhase_spinLiftGenerator hn hr hc] at hphase ⊢
  have he : spinPerm c (encode n r) z =
      c + spinGatePhase c (encode n r) z ^ 2 * (z - c) := by
    simp only [spinPerm_apply, spinGatePhase]
    split_ifs <;> simp
  rw [he]
  convert (isIntegral_center_offset hc).mul (isIntegral_one.sub (hphase.pow 2)) using 1
  ring

/-- The affine displacement of a lifted permutation in left-centred coordinates is twice
an algebraic integer. -/
theorem isIntegral_spinLift_displacement {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) (z : ℂ) :
    IsIntegral ℤ ((G.1 z + 1 - spinLiftPhase G z ^ 2 * (z + 1)) / 2) := by
  refine Subgroup.closure_induction
    (p := fun F _ ↦ ∀ y, IsIntegral ℤ ((F.1 y + 1 - spinLiftPhase F y ^ 2 * (y + 1)) / 2))
    ?_ ?_ ?_ ?_ hG z
  · rintro _ (rfl | rfl) y
    · exact isIntegral_spinLiftGenerator_displacement hn hr (c := leftCenter) (by simp) y
    · exact isIntegral_spinLiftGenerator_displacement hn hr (c := rightCenter) (by simp) y
  · intro y
    simpa using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  · intro F H hF hH hFI hHI y
    rw [spinLiftPhase_mul hn hr hF hH, mul_pow]
    change IsIntegral ℤ ((F.1 (H.1 y) + 1 -
      spinLiftPhase F (H.1 y) ^ 2 * spinLiftPhase H y ^ 2 * (y + 1)) / 2)
    convert (hFI (H.1 y)).add (((isIntegral_spinLiftPhase hn hr hF (H.1 y)).pow 2).mul
      (hHI y)) using 1
    ring
  · intro F hF hFI y
    let x := F.1.symm y
    have hx : F.1 x = y := F.1.apply_symm_apply y
    have hInv := (spinLiftGroup n r).inv_mem hF
    have hp := spinLiftPhase_mul hn hr hInv hF x
    rw [inv_mul_cancel, spinLiftPhase_one, hx] at hp
    have hsq : spinLiftPhase F⁻¹ y ^ 2 * spinLiftPhase F x ^ 2 = 1 := by
      rw [← mul_pow, ← hp, one_pow]
    have h := (((isIntegral_spinLiftPhase hn hr hInv y).pow 2).mul (hFI x)).neg
    convert h using 1
    change (x + 1 - spinLiftPhase F⁻¹ y ^ 2 * (y + 1)) / 2 =
      -(spinLiftPhase F⁻¹ y ^ 2 * ((F.1 x + 1 - spinLiftPhase F x ^ 2 * (x + 1)) / 2))
    rw [hx]
    linear_combination -((x + 1) / 2) * hsq

private theorem eventually_mem_closedBall_iff {f : ℂ → ℂ} {z c : ℂ} {r : ℝ}
    (hf : ContinuousAt f z) (hne : dist (f z) c ≠ r) :
    ∀ᶠ y in 𝓝 z, f z ∈ closedBall c r ↔ f y ∈ closedBall c r := by
  have hd : ContinuousAt (fun y ↦ dist (f y) c) z := hf.dist continuousAt_const
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [hd.eventually (gt_mem_nhds h)] with y hy
    exact iff_of_true (mem_closedBall.2 h.le) (mem_closedBall.2 hy.le)
  · filter_upwards [hd.eventually (lt_mem_nhds h)] with y hy
    exact iff_of_false (fun hz ↦ h.not_ge (mem_closedBall.1 hz))
      (fun hz ↦ hy.not_ge (mem_closedBall.1 hz))

private theorem continuousAt_letter_perm_of_dist_ne {n : ℕ} {r : ℝ} {l : Letter} {x : ℂ}
    (hne : dist x l.center ≠ r) : ContinuousAt (l.perm n r) x := by
  have htest := eventually_mem_closedBall_iff (c := l.center) (r := r) continuousAt_id hne
  by_cases hx : x ∈ closedBall l.center r
  · have hcont : Continuous (l.glob n) := by unfold Letter.glob; fun_prop
    exact hcont.continuousAt.congr_of_eventuallyEq
      (htest.mono fun _ h ↦ Letter.perm_apply_of_mem (h.1 hx))
  · apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [htest] with y hy
    have hfix : diskPerm n l.center r y = y :=
      diskRotation_of_notMem fun hm ↦ hx (hy.2 hm)
    cases l
    · exact hfix
    · exact Perm.inv_eq_iff_eq.mpr hfix.symm
    · exact hfix
    · exact Perm.inv_eq_iff_eq.mpr hfix.symm

/-- A point isolated by finitely many disk tests has an orbit point on a disk boundary. -/
theorem exists_disk_boundary_of_finitelyIsolated {n : ℕ} {r : ℝ} {z : ℂ}
    (hz : FinitelyIsolated n r z) :
    ∃ g : GG n n r r, ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ), dist (g.1 z) c = r := by
  classical
  by_contra! hno
  have hd {x : ℂ} (hx : x ∈ orbit n n r r z) {c : ℂ}
      (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) : dist x c ≠ r := by
    obtain ⟨g, hg, rfl⟩ := hx
    exact hno ⟨g, hg⟩ c hc
  have hword (w : List Letter) (x : ℂ) (hx : x ∈ orbit n n r r z) :
      ContinuousAt (applyWord n r w) x := by
    induction w generalizing x with
    | nil => exact continuousAt_id
    | cons l w ih =>
      have hc : l.center ∈ ({leftCenter, rightCenter} : Set ℂ) := by
        cases l <;> simp [Letter.center]
      exact (ih _ (apply_mem_orbit (l.perm_mem_GG n r) hx)).comp
        (continuousAt_letter_perm_of_dist_ne (hd hx hc))
  obtain ⟨T, hT⟩ := hz
  have htests (t : T) :
      ∀ᶠ y in 𝓝 z, t.1 ∈ diskTestSignature n r z ↔ t.1 ∈ diskTestSignature n r y := by
    obtain ⟨w, hw⟩ := exists_applyWord_eq t.1.1.property
    have hcont : ContinuousAt (fun y ↦ t.1.1.1 y) z :=
      (hword w z (mem_orbit_self n n r r z)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (hw y).symm)
    exact eventually_mem_closedBall_iff hcont (hno t.1.1 t.1.2 t.1.2.property)
  have he : ∀ᶠ y in 𝓝 z, y = z := (Filter.eventually_all.2 htests).mono fun y hy ↦
    hT y fun t ht ↦ hy ⟨t, ht⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 he
  have hdist : dist (z + (ε / 2 : ℝ)) z = ε / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_of_nonneg (half_pos hε).le]
  have hb : z + (ε / 2 : ℝ) ∈ ball z ε := by
    rw [mem_ball, hdist]
    exact half_lt_self hε
  exact (ne_of_gt (half_pos hε)) (hdist.symm.trans (by rw [hball _ hb, dist_self]))

/-- A nonsign phase in a lift fixing the plane forces the scaled squared radius
`n^2 * r^2 / 4` to be an algebraic integer. -/
theorem isIntegral_radius_sq_of_pure_spinLiftPhase_sq_ne_one {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) {G : Perm SpinBundle}
    (hG : ((1 : Perm ℂ), G) ∈ spinLiftGroup n r) {z : ℂ}
    (hz : spinLiftPhase ((1 : Perm ℂ), G) z ^ 2 ≠ 1) :
    IsIntegral ℤ ((n : ℂ) ^ 2 * (r : ℂ) ^ 2 / 4) := by
  let F := ((1 : Perm ℂ), G)
  let u := spinLiftPhase F z ^ 2
  have hu : u ^ n = 1 := by
    change (spinLiftPhase F z ^ 2) ^ n = 1
    rw [← pow_mul, spinLiftPhase_pow hn hr hG]
  have hgeom : ∑ j ∈ Finset.range n, u ^ j = 0 := by
    have h := geom_sum_mul u n
    rw [hu, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hz)
  have hs (j : ℕ) : IsIntegral ℤ ((1 - u ^ j) * (z + 1) / 2) := by
    have h := isIntegral_spinLift_displacement hn hr ((spinLiftGroup n r).pow_mem hG j) z
    have hphase := spinLiftPhase_pow_of_fixed hn hr hG (show F.1 z = z by rfl) j
    rw [hphase, pow_right_comm _ j 2] at h
    have he : (F ^ j).1 z = z := by simp [F]
    change IsIntegral ℤ (((F ^ j).1 z + 1 - u ^ j * (z + 1)) / 2) at h
    rw [he] at h
    convert h using 1
    ring
  have hzInt : IsIntegral ℤ ((n : ℂ) * (z + 1) / 2) := by
    have h := IsIntegral.sum (s := Finset.range n) (fun j ↦ (1 - u ^ j) * (z + 1) / 2)
      (fun j _ ↦ hs j)
    rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib, hgeom] at h
    simpa using h
  obtain ⟨g, c, hc, hdist⟩ := exists_disk_boundary_of_finitelyIsolated
    (finitelyIsolated_of_pure_spinLiftPhase_sq_ne_one hn hr hG hz)
  obtain ⟨L, hL⟩ := exists_spinLift hr.le g.2
  let H := ((g : Perm ℂ), L)
  let b := (n : ℂ) * (g.1 z - c) / 2
  have hN : IsIntegral ℤ (n : ℂ) := by simpa using (isIntegral_intCast (R := ℤ) (B := ℂ) (n : ℤ))
  have hD := isIntegral_spinLift_displacement hn hr hL z
  have hphase := isIntegral_spinLiftPhase hn hr hL z
  have hb : IsIntegral ℤ b := by
    convert ((hN.mul hD).add ((hphase.pow 2).mul hzInt)).sub
      (hN.mul (isIntegral_center_offset hc)) using 1
    change b = (n : ℂ) * ((g.1 z + 1 - spinLiftPhase H z ^ 2 * (z + 1)) / 2) +
      spinLiftPhase H z ^ 2 * ((n : ℂ) * (z + 1) / 2) - (n : ℂ) * ((c + 1) / 2)
    dsimp only [b]
    ring
  have hnrm : ‖b‖ = (n : ℝ) * r / 2 := by
    dsimp only [b]
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_two, ← dist_eq_norm, hdist]
  have h := hb.mul (map_isIntegral_int (starRingEnd ℂ) hb)
  convert h using 1
  rw [mul_conj, ← Complex.sq_norm, hnrm]
  push_cast
  ring

end TDCSG.Family

end
