/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.CollisionIsolation
public import TDCSG.Family.SpinKernel
import Mathlib.GroupTheory.OrderOfElement
import TDCSG.CriticalRadius.SplitExamples
import TDCSG.Family.SpinIntegral

/-!
# Spin phases of returning words

The square of the phase of a lifted word is the linear coefficient of its reachable
frame. A frame collision is equivalent to a lift returning to the seed with phase square
different from one. If the orbit meets the disk boundary, such a return forces finite
isolation.
-/

@[expose] public section

open Equiv Metric Set
open TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {r : ℝ} {p : ℂ}

private theorem spinLiftGenerator_fst_apply (hr : 0 < r) (c z : ℂ) :
    (spinLiftGenerator n r c).1 z = diskPerm n c r z := by
  change spinPerm c (encode n r) z = _
  rw [spinPerm_encode c n hr.le]

open Classical in
private theorem spinLiftGenerator_phase_sq (hn : n ≠ 0) (hr : 0 < r)
    {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (z : ℂ) :
    spinLiftPhase (spinLiftGenerator n r c) z ^ 2 =
      if z ∈ closedBall c r then Letter.factor n .a else 1 := by
  classical
  rw [spinLiftPhase_spinLiftGenerator hn hr hc]
  simp only [spinGatePhase, norm_encode_sq n hr.le]
  split_ifs
  · rw [phase_encode n hr, ← Complex.exp_nat_mul]
    simp only [Letter.factor]
    congr 1
    push_cast
    ring
  · exact one_pow _

private theorem reachableFrame_spinLiftGenerator (hn : n ≠ 0) (hr : 0 < r)
    {c : ℂ} (hc : c ∈ ({leftCenter, rightCenter} : Set ℂ)) (z : ℂ) :
    ReachableFrame n r z (spinLiftPhase (spinLiftGenerator n r c) z ^ 2,
      (spinLiftGenerator n r c).1 z - spinLiftPhase (spinLiftGenerator n r c) z ^ 2 * z) := by
  rw [spinLiftGenerator_phase_sq hn hr hc, spinLiftGenerator_fst_apply hr, diskPerm_apply]
  by_cases hz : z ∈ closedBall c r
  · rw [ite_eq_left hz, diskRotation_of_mem hz]
    have hf : ReachableFrame n r z (1, 0) := .one
    have hstep := hf.step hc (by simpa using hz)
    convert hstep using 1
    apply Prod.ext (mul_one _).symm
    simp only [Letter.factor, rotation]
    ring
  · simpa only [ite_eq_right hz, diskRotation_of_notMem hz, one_mul, sub_self] using
      (ReachableFrame.one : ReachableFrame n r z (1, 0))

/-- A lift gives a reachable frame with its phase squared as the linear coefficient. -/
theorem reachableFrame_spinLift (hn : n ≠ 0) (hr : 0 < r)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) :
    ReachableFrame n r p (spinLiftPhase G p ^ 2, G.1 p - spinLiftPhase G p ^ 2 * p) := by
  let s : Set (Perm ℂ × Perm SpinBundle) :=
    {spinLiftGenerator n r leftCenter, spinLiftGenerator n r rightCenter}
  have hfin (c : ℂ) : IsOfFinOrder (spinLiftGenerator n r c) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n * 2, by positivity, ?_⟩
    rw [pow_mul, spinLiftGenerator_pow hn hr]
    apply Prod.ext
    · change (1 : Perm ℂ) ^ 2 = 1
      exact one_pow _
    · exact signPerm_sq _
  have hclosure : (spinLiftGroup n r).toSubmonoid = Submonoid.closure s :=
    Subgroup.closure_toSubmonoid_of_isOfFinOrder fun F hF ↦ by
      rcases hF with rfl | rfl <;> exact hfin _
  have hmem {F : Perm ℂ × Perm SpinBundle} (hF : F ∈ Submonoid.closure s) :
      F ∈ spinLiftGroup n r := by
    rwa [← hclosure] at hF
  have hG' : G ∈ Submonoid.closure s := by rwa [← hclosure]
  refine Submonoid.closure_induction (motive := fun F _ ↦ ∀ z,
    ReachableFrame n r z (spinLiftPhase F z ^ 2, F.1 z - spinLiftPhase F z ^ 2 * z))
    ?_ ?_ ?_ hG' p
  · intro F hF z
    rcases hF with rfl | rfl
    · exact reachableFrame_spinLiftGenerator hn hr (c := leftCenter) (by simp) z
    · exact reachableFrame_spinLiftGenerator hn hr (c := rightCenter) (by simp) z
  · intro z
    simpa using (ReachableFrame.one : ReachableFrame n r z (1, 0))
  · intro F H hF hH ihF ihH z
    have heval : spinLiftPhase H z ^ 2 * z + (H.1 z - spinLiftPhase H z ^ 2 * z) = H.1 z := by
      ring
    have h := (ihH z).comp (heval.symm ▸ ihF (H.1 z))
    simp only [heval] at h
    rw [spinLiftPhase_mul hn hr (hmem hF) (hmem hH), mul_pow, Prod.fst_mul, Perm.mul_apply]
    convert h using 1
    apply Prod.ext
    · rfl
    · dsimp only
      ring

/-- Every reachable frame is obtained from a lift at the seed. -/
theorem _root_.TDCSG.CriticalRadius.ReachableFrame.exists_spinLift
    {f : ℂ × ℂ} (hf : ReachableFrame n r p f) (hn : n ≠ 0) (hr : 0 < r) :
    ∃ G ∈ spinLiftGroup n r, G.1 p = f.1 * p + f.2 ∧ spinLiftPhase G p ^ 2 = f.1 := by
  induction hf with
  | one => exact ⟨1, (spinLiftGroup n r).one_mem, by simp, by simp⟩
  | @step u b c _ hc hball ih =>
    obtain ⟨G, hG, hgp, hphase⟩ := ih
    have hgen : spinLiftGenerator n r c ∈ spinLiftGroup n r := by
      apply Subgroup.subset_closure
      rcases hc with rfl | rfl <;> simp
    have hmem : G.1 p ∈ closedBall c r := by rwa [hgp]
    refine ⟨spinLiftGenerator n r c * G, (spinLiftGroup n r).mul_mem hgen hG, ?_, ?_⟩
    · rw [Prod.fst_mul, Perm.mul_apply, spinLiftGenerator_fst_apply hr, diskPerm_apply,
        diskRotation_of_mem hmem, hgp]
      simp only [Letter.factor, rotation]
      ring
    · rw [spinLiftPhase_mul hn hr hgen hG, mul_pow, spinLiftGenerator_phase_sq hn hr hc,
        ite_eq_left hmem, hphase]

/-- A frame collision is equivalent to a returning lift with phase square different
from one. -/
theorem hasFrameCollision_iff_exists_fixed_spinLiftPhase_sq_ne_one (hn : n ≠ 0) (hr : 0 < r) :
    HasFrameCollision n r p ↔
      ∃ G ∈ spinLiftGroup n r, G.1 p = p ∧ spinLiftPhase G p ^ 2 ≠ 1 := by
  constructor
  · intro h
    obtain ⟨w, hw, hf⟩ := exists_nontrivial_returnFrame_of_hasFrameCollision hn h
    obtain ⟨G, hG, hfix, hphase⟩ := hf.exists_spinLift hn hr
    refine ⟨G, hG, ?_, hphase.trans_ne hw⟩
    simpa only [add_sub_cancel] using hfix
  · rintro ⟨G, hG, hfix, hphase⟩ hinj
    have hf := reachableFrame_spinLift (p := p) hn hr hG
    have h := hinj hf ReachableFrame.one (by simp [hfix])
    exact hphase (congrArg Prod.fst h)

/-- A returning lift with phase square different from one forces finite isolation when
its orbit meets the disk boundary. -/
theorem finitelyIsolated_of_fixed_spinLiftPhase_sq_ne_one (hn : n ≠ 0) (hr : 0 < r)
    (hp : (orbit n n r r p ∩ diskBoundary r).Nonempty)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n r) (hfix : G.1 p = p)
    (hphase : spinLiftPhase G p ^ 2 ≠ 1) : FinitelyIsolated n r p :=
  finitelyIsolated_of_hasFrameCollision_of_nonempty_orbit_inter_diskBoundary hn
    ((hasFrameCollision_iff_exists_fixed_spinLiftPhase_sq_ne_one hn hr).2 ⟨G, hG, hfix, hphase⟩) hp

/-- If the critical radius lies outside the infinite isolation radii, every lift returning
to a seed in a boundary-touching infinite orbit has phase `1` or `-1` there. -/
theorem spinLiftPhase_eq_one_or_eq_neg_one_of_notMem_infiniteIsolationRadii
    (hr : criticalRadius n ∉ infiniteIsolationRadii n)
    (hinf : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p ∩
      diskBoundary (criticalRadius n)).Nonempty)
    {G : Perm ℂ × Perm SpinBundle} (hG : G ∈ spinLiftGroup n (criticalRadius n))
    (hfix : G.1 p = p) : spinLiftPhase G p = 1 ∨ spinLiftPhase G p = -1 := by
  apply sq_eq_one_iff.mp
  by_contra hphase
  have hmem : criticalRadius n ∈ infiniteRadii n := infinite_GG_of_infinite_orbit hinf
  have hn := order_ne_zero_of_nonempty ⟨criticalRadius n, hmem⟩
  have hpos := zero_lt_one.trans_le (one_le_of_mem_infiniteRadii hmem)
  exact hr ⟨p, finitelyIsolated_of_fixed_spinLiftPhase_sq_ne_one hn hpos hp hG hfix hphase, hinf⟩

/-- At the fivefold critical radius there is a finitely isolated seed on the boundary whose
orbit is infinite and whose returning lifts all have phase `1` or `-1` at the seed. -/
theorem exists_finitelyIsolated_mem_diskBoundary_and_infinite_orbit_and_spinLiftPhase_five :
    let R := criticalRadius 5
    ∃ p ∈ diskBoundary R, FinitelyIsolated 5 R p ∧ (orbit 5 5 R R p).Infinite ∧
      ∀ G ∈ spinLiftGroup 5 R, G.1 p = p → spinLiftPhase G p = 1 ∨ spinLiftPhase G p = -1 := by
  dsimp only
  obtain ⟨p, hiso, hinf⟩ :=
    exists_finitelyIsolated_infinite_orbit_criticalRadius_of_mem_quartic_orders (n := 5) (by simp)
  obtain ⟨g, c, hc, hd⟩ := exists_disk_boundary_of_finitelyIsolated hiso
  have horbit : g.1 p ∈ orbit 5 5 (criticalRadius 5) (criticalRadius 5) p := ⟨g.1, g.2, rfl⟩
  have hboundary : g.1 p ∈ diskBoundary (criticalRadius 5) :=
    mem_diskBoundary_iff.2 ⟨c, hc, mem_sphere.2 hd⟩
  have hpos : 0 < criticalRadius 5 := zero_lt_one.trans_le
    (one_le_of_mem_infiniteRadii (infinite_GG_of_infinite_orbit hinf))
  refine ⟨g.1 p, hboundary, hiso.of_mem_orbit horbit, ?_, ?_⟩
  · rwa [orbit_eq_of_mem horbit]
  · intro G hG hfix
    apply sq_eq_one_iff.mp
    by_contra hphase
    have hcollision :=
      (hasFrameCollision_iff_exists_fixed_spinLiftPhase_sq_ne_one (by decide) hpos).2
        ⟨G, hG, hfix, hphase⟩
    apply not_isIntegral_scaled_criticalRadius_five
    simpa only [Nat.cast_ofNat] using hcollision.isIntegral_radius (by decide) hboundary

end TDCSG.Family

end
