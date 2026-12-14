/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ProjectionHeightThreshold
import TDCSG.CriticalRadius.AnnulusSize
import TDCSG.CriticalRadius.MixedFrameGapRay
import TDCSG.CriticalRadius.OrbitSphere

/-!
# Quantitative gaps below the mixed-order first radius

Successive blocks of an injective frame ray force pulled-back disk centres into the
outer annulus. A sufficiently thin annulus puts those centres on a common circle.
-/

@[expose] public section

open Complex Metric Set TDCSG.Supercritical

namespace TDCSG.CriticalRadius.ProjectionHeight

private theorem exists_three_mem_overlapping_windows {m n : ℕ} {p : ℂ} {r : ℝ}
    (a : ActiveFrameRay m n p r) (hN : m.lcm n ≠ 0) {P : ℕ → Prop} {b : ℕ}
    (hblock : ∀ s, ∃ i ∈ Ico s (s + b), P i) (s : ℕ) :
    let L := (4 * (m.lcm n) + 1) * b
    let V := annulusWindow a.test P L s ∩ annulusWindow a.test P L (s + 1)
    ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  intro L V
  let S := {i ∈ Icc (s + 1) (s + L) | P i}
  let M := 4 * (m.lcm n) + 1
  choose j hj hP using fun i : Fin M ↦ hblock (s + 1 + i.1 * b)
  have hj' (i : Fin M) : j i ∈ S := by
    have hle : (i.1 + 1) * b ≤ L := Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.isLt)
    rw [Nat.add_mul, one_mul] at hle
    obtain ⟨hleft, hright⟩ := hj i
    exact ⟨⟨by omega, by omega⟩, hP i⟩
  have hjinj : Function.Injective j := by
    apply StrictMono.injective
    intro i i' hii'
    have hm : (i.1 + 1) * b ≤ i'.1 * b := Nat.mul_le_mul_right b (by exact hii')
    rw [Nat.add_mul, one_mul] at hm
    obtain ⟨_, h₁⟩ := hj i
    obtain ⟨h₂, _⟩ := hj i'
    omega
  have hS : (M : ℕ∞) ≤ S.encard := (le_encard_iff_exists_fin_injective _ _).2 ⟨j, hj', hjinj⟩
  have hv : MapsTo a.test S V := by
    rintro i ⟨⟨hil, hir⟩, hiP⟩
    exact ⟨⟨i, ⟨by omega, hir⟩, hiP, rfl⟩, ⟨i, ⟨hil, by omega⟩, hiP, rfl⟩⟩
  have hV : (3 : ℕ∞) ≤ V.encard := by
    by_contra! h
    have hm : V.encard ≤ 2 := (ENat.lt_add_one_iff' h.ne_top).1 h
    have hle : (M : ℕ∞) ≤ ((4 * (m.lcm n) : ℕ) : ℕ∞) := calc
      _ ≤ S.encard := hS
      _ ≤ ((2 * (m.lcm n) : ℕ) : ℕ∞) * V.encard := a.encard_le_mul_of_mapsTo_test hN hv
      _ ≤ ((2 * (m.lcm n) : ℕ) : ℕ∞) * 2 := by gcongr
      _ = _ := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        rw [mul_right_comm]
        norm_num
    have := ENat.natCast_le_natCast.mp hle
    omega
  obtain ⟨x, hx, hinj⟩ := (le_encard_iff_exists_fin_injective _ _).1 hV
  exact ⟨x 0, hx 0, x 1, hx 1, x 2, hx 2,
    fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (hinj h),
    fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hinj h),
    fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hinj h)⟩

/-- A uniform inverse-power lower bound on the squared gap below the first radius. -/
theorem one_le_mul_sq_threshold_gap_of_le {m n : ℕ} (h : Admissible m n) (k : ℕ)
    {B : ℝ} (hRB : firstRadius m n ≤ B) :
    let R := firstRadius m n
    let f := threshold m n k
    let H : ℝ := 2 * (4 * (m.lcm n : ℝ) + 1) * (k + 1)
    1 ≤ 24 * B ^ 2 * (R ^ 2 - f ^ 2) * (6 * H ^ 4) ^ ((m.lcm n).totient / 2 - 1) := by
  intro R f H
  by_contra! hsmall
  have hN : m.lcm n ≠ 0 := by have := three_le_lcm h; omega
  have hB : 1 ≤ B := (one_lt_firstRadius h).le.trans hRB
  have hf : 0 ≤ f := nonneg_of_mem_radii (isLeast_threshold h k).1
  let b := k + 1
  let L := (4 * (m.lcm n) + 1) * b
  have hHL : H = 2 * (L : ℝ) := by simp [H, L, b, Nat.cast_mul, Nat.cast_add, mul_assoc]
  have hH : 1 ≤ H := by
    have hLn : 1 ≤ L := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hL : (1 : ℝ) ≤ L := by exact_mod_cast hLn
    rw [hHL]
    linarith
  let C := 24 * B ^ 2 * (6 * H ^ 4) ^ ((m.lcm n).totient / 2 - 1)
  have hC : 0 < C := by unfold C; positivity
  have hgap : R ^ 2 - f ^ 2 < 1 / C := (lt_div_iff₀ hC).2 (by
    simpa only [C, mul_assoc, mul_left_comm, mul_comm] using hsmall)
  obtain ⟨δ, hδ, hδ'⟩ := exists_between hgap
  have hinner : R ^ 2 - δ < f ^ 2 := by linarith
  have hsmall' : 24 * B ^ 2 * δ * (6 * H ^ 4) ^ ((m.lcm n).totient / 2 - 1) < 1 := by
    simpa only [C, mul_assoc, mul_left_comm, mul_comm] using (lt_div_iff₀ hC).1 hδ'
  obtain ⟨p, ⟨a⟩⟩ := exists_activeFrameRay_firstRadius h
  let P (i : ℕ) := f ≤ dist p (a.test i)
  have hblock (s : ℕ) : ∃ i ∈ Ico s (s + b), P i := a.exists_mem_block_threshold_le_dist h s
  have htriples (s : ℕ) := exists_three_mem_overlapping_windows a hN hblock s
  have hsphere (s : ℕ) : ∃ z : ℂ, ∃ t : ℝ, annulusWindow a.test P L s ⊆ sphere z t := by
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := htriples s
    refine exists_sphere_of_thin_annulus_of_cyclotomicSize (p := p) (three_le_lcm h) hB hRB hH
      ?_ ?_ hsmall' hx.1 hy.1 hz.1 hxy hxz hyz
    · rintro _ ⟨i, _, hiP, rfl⟩
      exact ⟨hinner.trans_le (pow_le_pow_left₀ hf hiP 2),
        dist_comm p (a.test i) ▸ mem_closedBall.mp (a.active i)⟩
    · rintro _ ⟨i, hi, _, rfl⟩ _ ⟨j, hj, _, rfl⟩
      rw [hHL]
      exact a.cyclotomicSize_test_sub hN hj.1 hj.2 hi.1 hi.2
  obtain ⟨z, t, hz⟩ := exists_sphere_of_overlapping_windows hsphere htriples
  let A := {u : ℂ | u ∈ cyclotomicField (m.lcm n) ∧ IsIntegral ℤ u} ∩ sphere (z - a.test 0) t
  have hA : A.Finite := finite_cyclotomicIntegers_inter_sphere _ _ _
  have hmaps : MapsTo a.test {i | P i} ((fun u : ℂ ↦ u + a.test 0) '' A) := by
    intro i hi
    obtain ⟨u, hu, hint, _⟩ := a.cyclotomicSize_test_sub hN
      (s := 0) (L := i) (i := i) (j := 0) (Nat.zero_le _) (by simp) le_rfl (Nat.zero_le _)
    refine ⟨a.test i - a.test 0,
      ⟨⟨hu ▸ u.2, hu ▸ hint.map ((cyclotomicField (m.lcm n)).val.restrictScalars ℤ)⟩, ?_⟩,
      sub_add_cancel _ _⟩
    rw [mem_sphere, dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact mem_sphere.mp (hz i hi)
  have hcoef := ENat.natCast_ne_top (2 * (m.lcm n))
  have hfin : {i | P i}.Finite := encard_ne_top_iff.mp
    (ne_top_of_le_ne_top (WithTop.mul_ne_top hcoef (hA.image _).encard_lt_top.ne)
      (a.encard_le_mul_of_mapsTo_test hN hmaps))
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨i, hi, hiP⟩ := hblock (M + 1)
  exact (Nat.not_succ_le_self M) (hi.1.trans (hM hiP))

/-- Every finite frame threshold is strictly below the first infinite-orbit radius. -/
theorem threshold_lt_firstRadius {m n : ℕ} (h : Admissible m n) (k : ℕ) :
    threshold m n k < firstRadius m n := by
  have hle := (isLeast_threshold h k).2 (firstRadius_mem h k)
  refine lt_of_le_of_ne hle fun he ↦ ?_
  have hgap := one_le_mul_sq_threshold_gap_of_le h k le_rfl
  dsimp only at hgap
  rw [he, sub_self, mul_zero, zero_mul] at hgap
  exact one_ne_zero (le_antisymm hgap zero_le_one)

/-- The gap below the first radius is at least a positive constant times
`(k + 1) ^ (-4 * (φ(lcm m n) / 2 - 1))`. -/
theorem inv_pow_mul_le_threshold_gap_of_le {m n : ℕ} (h : Admissible m n) (k : ℕ)
    {B : ℝ} (hRB : firstRadius m n ≤ B) :
    let e := (m.lcm n).totient / 2 - 1
    let C : ℝ := 2 * (4 * (m.lcm n : ℝ) + 1)
    (1 / (48 * B ^ 3 * (6 * C ^ 4) ^ e)) / ((k : ℝ) + 1) ^ (4 * e) ≤
      firstRadius m n - threshold m n k := by
  intro e C
  let R := firstRadius m n
  let f := threshold m n k
  have hB : 1 ≤ B := (one_lt_firstRadius h).le.trans hRB
  have hf : f ≤ R := (threshold_lt_firstRadius h k).le
  have hgap := one_le_mul_sq_threshold_gap_of_le h k hRB
  dsimp only at hgap
  change 1 ≤ 24 * B ^ 2 * (R ^ 2 - f ^ 2) * (6 * (C * (k + 1 : ℝ)) ^ 4) ^ e at hgap
  have hC : 0 < C := by unfold C; positivity
  rw [div_div, div_le_iff₀ (by positivity)]
  change 1 ≤ (R - f) * _
  refine hgap.trans ?_
  rw [show 6 * (C * (k + 1 : ℝ)) ^ 4 = (6 * C ^ 4) * (k + 1 : ℝ) ^ 4 by ring,
    mul_pow, pow_mul, sq_sub_sq]
  calc
    _ ≤ 24 * B ^ 2 * ((2 * B) * (R - f)) *
        ((6 * C ^ 4) ^ e * (((k : ℝ) + 1) ^ 4) ^ e) := by
      have hfr := sub_nonneg.2 hf
      gcongr
      linarith
    _ = _ := by ring

end TDCSG.CriticalRadius.ProjectionHeight

end
