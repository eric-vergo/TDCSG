/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.SpinKernel

/-!
# Splitting the projection of the spin lift

When no point is finitely isolated by disk tests, a lift fixing the plane acts by signs.
For odd order, the lifts with `n`-th root phases give a section of the projection.
For even order, the phase of a lift of the left generator at its centre obstructs a section.
-/

@[expose] public section

open Equiv Matrix Metric Set

namespace TDCSG.Family

/-- Forget the action on the fibres of a lifted disk permutation. -/
def spinLiftProjection (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : spinLiftGroup n r →* GG n n r r where
  toFun g := ⟨g.1.1, by
    have h := Subgroup.mem_map_of_mem (MonoidHom.fst (Perm ℂ) (Perm SpinBundle)) g.2
    rwa [map_spinLiftGroup_fst n hr] at h⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Every planar disk permutation has a lift. -/
theorem spinLiftProjection_surjective (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Function.Surjective (spinLiftProjection n hr) := by
  intro g
  obtain ⟨G, hG⟩ := exists_spinLift hr g.2
  exact ⟨⟨(g.1, G), hG⟩, Subtype.ext rfl⟩

/-- The projection splits if it has a group homomorphism as a right inverse. -/
def SpinLiftSplits (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : Prop :=
  ∃ s : GG n n r r →* spinLiftGroup n r, Function.RightInverse s (spinLiftProjection n hr)

private theorem spinLiftGenerator_mem {n : ℕ} {r : ℝ} {c : ℂ}
    (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    spinLiftGenerator n r c ∈ spinLiftGroup n r := by
  apply Subgroup.subset_closure
  rcases hc with rfl | rfl <;> simp

private theorem spinLiftPhase_generator_pow {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (k : ℕ) (z : ℂ) :
    spinLiftPhase (spinLiftGenerator n r c ^ k) z =
      spinLiftPhase (spinLiftGenerator n r c) z ^ k := by
  rw [spinLiftPhase_spinLiftGenerator hn hr hc]
  have hpow : (spinLiftGenerator n r c ^ k).2 = spinBundlePerm c (encode n r) ^ k :=
    map_pow (MonoidHom.snd (Perm ℂ) (Perm SpinBundle)) (spinLiftGenerator n r c) k
  rw [spinLiftPhase, hpow, spinBundlePerm_pow_apply, spinMatrix, spinPhaseMatrix_pow]
  simp [spinPhaseMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem spinLiftPhase_pow_of_fixed {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) {z : ℂ}
    (hz : G.1 z = z) (k : ℕ) : spinLiftPhase (G ^ k) z = spinLiftPhase G z ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ, spinLiftPhase_mul hn hr ((spinLiftGroup n r).pow_mem hG k) hG, hz, ih]

private theorem spinLiftPhase_signPerm_of_mem {S : Set ℂ} {z : ℂ} (hz : z ∈ S) :
    spinLiftPhase ((1 : Perm ℂ), signPerm S) z = -1 := by
  classical
  simp [spinLiftPhase, hz]

private def rootPhaseSubgroup {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) :
    Subgroup (Perm ℂ × Perm SpinBundle) where
  carrier := {G | G ∈ spinLiftGroup n r ∧ ∀ z, spinLiftPhase G z ^ n = 1}
  mul_mem' {G H} hG hH := by
    refine ⟨(spinLiftGroup n r).mul_mem hG.1 hH.1, fun z ↦ ?_⟩
    rw [spinLiftPhase_mul hn hr hG.1 hH.1, mul_pow, hG.2, hH.2, one_mul]
  one_mem' := ⟨(spinLiftGroup n r).one_mem, by simp⟩
  inv_mem' {G} hG := by
    refine ⟨(spinLiftGroup n r).inv_mem hG.1, fun z ↦ ?_⟩
    rw [spinLiftPhase_inv hn hr hG.1, inv_pow, hG.2, inv_one]

private theorem generator_pow_succ_mem_rootPhaseSubgroup {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    (hr : 0 < r) (ho : Odd n) {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    spinLiftGenerator n r c ^ (n + 1) ∈ rootPhaseSubgroup hn hr := by
  have hG : spinLiftGenerator n r c ∈ spinLiftGroup n r := spinLiftGenerator_mem hc
  refine ⟨(spinLiftGroup n r).pow_mem hG (n + 1), fun z ↦ ?_⟩
  obtain ⟨k, hk⟩ := ho
  rw [spinLiftPhase_generator_pow hn hr hc, ← pow_mul,
    show (n + 1) * n = (2 * n) * (k + 1) by rw [hk]; ring,
    pow_mul, spinLiftPhase_pow hn hr hG, one_pow]

private theorem spinLiftSplits_of_odd {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    (hno : ∀ z : ℂ, ¬ FinitelyIsolated n r z) (ho : Odd n) : SpinLiftSplits n hr.le := by
  let K := rootPhaseSubgroup hn hr
  have hK : K ≤ spinLiftGroup n r := fun _ h ↦ h.1
  let i : K →* spinLiftGroup n r := Subgroup.inclusion hK
  let f := (spinLiftProjection n hr.le).comp i
  have hgen {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) :
      diskPerm n c r ∈ K.map (MonoidHom.fst (Perm ℂ) (Perm SpinBundle)) := by
    refine Subgroup.mem_map.2 ⟨spinLiftGenerator n r c ^ (n + 1),
      generator_pow_succ_mem_rootPhaseSubgroup hn hr ho hc, ?_⟩
    change (spinLiftGenerator n r c ^ (n + 1)).1 = _
    rw [pow_succ, spinLiftGenerator_pow hn hr, Prod.fst_mul, one_mul]
    exact spinPerm_encode c n hr.le
  have hmap : GG n n r r ≤ K.map (MonoidHom.fst (Perm ℂ) (Perm SpinBundle)) := by
    rw [GG_eq_closure]
    apply (Subgroup.closure_le _).2
    rintro _ (rfl | rfl)
    · exact hgen (c := leftCenter) (by simp)
    · exact hgen (c := rightCenter) (by simp)
  have hsurj : Function.Surjective f := by
    intro g
    obtain ⟨a, ha, he⟩ := Subgroup.mem_map.1 (hmap g.2)
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).2
    rintro ⟨⟨g, G⟩, hm⟩ he
    have hg : g = 1 := congrArg Subtype.val he
    subst g
    obtain ⟨S, rfl⟩ := exists_signPerm_of_pure_spinLift_of_not_finitelyIsolated hn hr hm.1 hno
    have hS : S = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro z hz
      have hphase := hm.2 z
      rw [spinLiftPhase_signPerm_of_mem hz, ho.neg_one_pow] at hphase
      norm_num at hphase
    apply Subtype.ext
    change ((1 : Perm ℂ), signPerm S) = (1, (1 : Perm SpinBundle))
    rw [hS]
    exact Prod.ext rfl (Perm.ext fun z ↦ by simp)
  let e := MulEquiv.ofBijective f ⟨hinj, hsurj⟩
  exact ⟨i.comp e.symm.toMonoidHom, fun g ↦ e.apply_symm_apply g⟩

private theorem not_spinLiftSplits_of_even {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    (hno : ¬ FinitelyIsolated n r leftCenter) (he : Even n) : ¬ SpinLiftSplits n hr.le := by
  rintro ⟨s, hs⟩
  let A := spinLiftGenerator n r leftCenter
  have hA : A ∈ spinLiftGroup n r := spinLiftGenerator_mem (c := leftCenter) (by simp)
  have hAn : A ^ n = (1, signPerm (closedBall leftCenter r)) :=
    spinLiftGenerator_pow hn hr leftCenter
  let a : GG n n r r := ⟨permA n r, permA_mem_GG n n r r⟩
  let b := s a
  have hb : b.1.1 = A.1 := by
    have hb' : b.1.1 = permA n r := congrArg Subtype.val (hs a)
    rw [hb']
    exact (spinPerm_encode leftCenter n hr.le).symm
  have hfix : A.1 leftCenter = leftCenter := by
    change spinPerm leftCenter (encode n r) leftCenter = _
    rw [spinPerm_apply_of_mem (mem_closedBall_self (sq_nonneg _))]
    simp
  let H := b.1 * A⁻¹
  have hH : H ∈ spinLiftGroup n r := (spinLiftGroup n r).mul_mem b.2
    ((spinLiftGroup n r).inv_mem hA)
  have hH' : ((1 : Perm ℂ), H.2) = H := Prod.ext (by simp [H, hb]) rfl
  have hHsq : spinLiftPhase H leftCenter ^ 2 = 1 := by
    rw [← hH']
    exact pure_spinLiftPhase_sq_eq_one_of_not_finitelyIsolated hn hr (hH'.symm ▸ hH) hno
  have hHn : spinLiftPhase H leftCenter ^ n = 1 := by
    rcases sq_eq_one_iff.mp hHsq with h | h
    · rw [h, one_pow]
    · rw [h, he.neg_one_pow]
  have hAphase : spinLiftPhase A leftCenter ^ n = -1 := by
    rw [← spinLiftPhase_pow_of_fixed hn hr hA hfix, hAn]
    exact spinLiftPhase_signPerm_of_mem (mem_closedBall_self hr.le)
  have hbphase : spinLiftPhase b.1 leftCenter =
      spinLiftPhase H leftCenter * spinLiftPhase A leftCenter := by
    rw [← show H * A = b.1 by simp [H], spinLiftPhase_mul hn hr hH hA, hfix]
  have han : a ^ n = 1 := by
    apply Subtype.ext
    change (permA n r) ^ n = 1
    rw [show permA n r = A.1 from (spinPerm_encode leftCenter n hr.le).symm]
    change (MonoidHom.fst (Perm ℂ) (Perm SpinBundle) A) ^ n = 1
    rw [← map_pow, hAn]
    rfl
  have hbn : b ^ n = 1 := by
    change s a ^ n = 1
    rw [← map_pow, han, map_one]
  have hfixb : b.1.1 leftCenter = leftCenter := hb ▸ hfix
  have h := spinLiftPhase_pow_of_fixed hn hr b.2 hfixb n
  change spinLiftPhase (b ^ n).1 leftCenter = _ at h
  rw [hbn, Subgroup.coe_one, spinLiftPhase_one, hbphase, mul_pow, hHn, hAphase, one_mul] at h
  norm_num at h

/-- If no point is finitely isolated, the spin-lift projection splits exactly at odd orders. -/
theorem spinLiftSplits_iff_odd_of_not_finitelyIsolated {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    (hr : 0 < r) (hno : ∀ z : ℂ, ¬ FinitelyIsolated n r z) :
    SpinLiftSplits n hr.le ↔ Odd n := by
  refine ⟨fun hs ↦ ?_, spinLiftSplits_of_odd hn hr hno⟩
  rcases n.even_or_odd with he | ho
  · exact (not_spinLiftSplits_of_even hn hr (hno leftCenter) he hs).elim
  · exact ho

/-- At a transcendental radius, the spin-lift projection splits exactly at odd orders. -/
theorem spinLiftSplits_iff_odd_of_not_isAlgebraic {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    (htr : ¬ IsAlgebraic ℚ r) : SpinLiftSplits n hr.le ↔ Odd n :=
  spinLiftSplits_iff_odd_of_not_finitelyIsolated hn hr fun _ h ↦
    htr (isAlgebraic_of_finitelyIsolated hn hr h)

/-- A departure from the odd-order splitting criterion forces algebraicity of the radius. -/
theorem isAlgebraic_of_not_spinLiftSplits_iff_odd {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r)
    (h : ¬ (SpinLiftSplits n hr.le ↔ Odd n)) : IsAlgebraic ℚ r := by
  by_contra htr
  exact h (spinLiftSplits_iff_odd_of_not_isAlgebraic hn hr htr)

end TDCSG.Family

end
