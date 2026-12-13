/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ChainEquivalence
public import TDCSG.Family.FrameEndpoints
public import TDCSG.Family.SpinReturn
import TDCSG.CriticalRadius.RestrictedOrbit
import TDCSG.Family.FrameReturn
import TDCSG.Family.RepeatWord
import TDCSG.Family.ShiftWord

/-!
# Approximate spin returns

A prescribed frame factor accumulating at an active seed gives arbitrarily close returns
with either of its spin phases. At a larger radius there is room to compose near-returns,
so the same holds for all powers of the frame factor.
-/

@[expose] public section

open Equiv Metric Set TDCSG.CriticalRadius

namespace TDCSG.Family

variable {n : ℕ} {R r : ℝ} {p α s : ℂ}

/-- The lifts with phase `s` at `p` send `p` arbitrarily close to itself. -/
def HasApproximateSpinReturn (n : ℕ) (r : ℝ) (p s : ℂ) : Prop :=
  ∀ ε > 0, ∃ G ∈ spinLiftGroup n r, dist (G.1 p) p < ε ∧ spinLiftPhase G p = s

/-- At an active seed there is a lift fixing the plane with phase `-1` at the seed. -/
theorem exists_fixed_spinLiftPhase_eq_neg_one (hn : n ≠ 0) (hr : 0 < r)
    (hp : p ∈ diskUnion r r) :
    ∃ G ∈ spinLiftGroup n r, G.1 = 1 ∧ spinLiftPhase G p = -1 := by
  obtain ⟨c, hc, hpc⟩ : ∃ c ∈ ({leftCenter, rightCenter} : Set ℂ), p ∈ closedBall c r := by
    rcases hp with hp | hp
    · exact ⟨leftCenter, by simp, hp⟩
    · exact ⟨rightCenter, by simp, hp⟩
  refine ⟨(1, signPerm (closedBall c r)), ?_, rfl, ?_⟩
  · have hgen : spinLiftGenerator n r c ∈ spinLiftGroup n r := by
      apply Subgroup.subset_closure
      rcases hc with rfl | rfl <;> simp
    rw [← spinLiftGenerator_pow hn hr]
    exact (spinLiftGroup n r).pow_mem hgen n
  · classical
    simp [spinLiftPhase, hpc]

/-- If frames of a prescribed factor send an active seed arbitrarily close to itself,
then each square root of that factor is an approximate return phase. -/
theorem hasApproximateSpinReturn_of_mem_closure_frameEndpoints (hn : n ≠ 0)
    (hR : 0 < R) (hp : p ∈ diskUnion R R) (h : p ∈ closure (frameEndpoints n R p α))
    (hs : s ^ 2 = α) : HasApproximateSpinReturn n R p s := by
  intro ε hε
  obtain ⟨y, hy, hnear⟩ := Metric.mem_closure_iff.1 h ε hε
  obtain ⟨G, hG, hbase, hphase⟩ :=
    ((mem_frameEndpoints_iff_reachableFrame hn).1 hy).exists_spinLift hn hR
  have hGy : G.1 p = y := by simpa only [add_sub_cancel] using hbase
  have hdist : dist (G.1 p) p < ε := by
    rwa [hGy, dist_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hphase.trans hs.symm) with hpos | hneg
  · exact ⟨G, hG, hdist, hpos⟩
  · obtain ⟨H, hH, hfix, hsign⟩ := exists_fixed_spinLiftPhase_eq_neg_one hn hR hp
    refine ⟨G * H, (spinLiftGroup n R).mul_mem hG hH, ?_, ?_⟩
    · simpa only [Prod.fst_mul, Perm.mul_apply, hfix, Perm.one_apply] using hdist
    · rw [spinLiftPhase_mul hn hR hG hH, hfix, Perm.one_apply, hneg, hsign, mul_neg_one,
        neg_neg]

/-- An approximate spin return gives nearby reachable endpoints with the squared phase
as their frame factor. -/
theorem HasApproximateSpinReturn.mem_closure_frameEndpoints (h : HasApproximateSpinReturn n r p s)
    (hn : n ≠ 0) (hr : 0 < r) : p ∈ closure (frameEndpoints n r p (s ^ 2)) := by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨G, hG, hnear, hphase⟩ := h ε hε
  refine ⟨G.1 p, (mem_frameEndpoints_iff_reachableFrame hn).2 ?_, by rwa [dist_comm]⟩
  simpa only [hphase] using reachableFrame_spinLift (p := p) hn hr hG

/-- An infinite critical seed has approximate returns with a given spin phase at
every larger radius exactly when it admits arbitrarily fine chains from itself to
itself with the squared phase as linear factor. -/
theorem forall_gt_hasApproximateSpinReturn_iff_forall_pos_frameChain
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) :
    (∀ r > criticalRadius n, HasApproximateSpinReturn n r p s) ↔
      ∀ ε > 0, FrameChain n (criticalRadius n) ε p p (s ^ 2) := by
  have hinf : (infiniteRadii n).Nonempty := ⟨_, infinite_GG_of_infinite_orbit hp⟩
  have hn := order_ne_zero_of_nonempty hinf
  have hR := zero_lt_one.trans (one_lt_criticalRadius hinf)
  refine Iff.trans ?_ (forall_gt_mem_closure_frameEndpoints_iff_forall_pos_frameChain hp hp)
  constructor
  · intro h r hr
    exact (h r hr).mem_closure_frameEndpoints hn (hR.trans hr)
  · intro h r hr
    have hpr := hp.mono (orbit_mono n n hr.le hr.le p)
    exact hasApproximateSpinReturn_of_mem_closure_frameEndpoints hn (hR.trans hr)
      (setOf_infinite_orbit_subset_diskUnion n r hpr) (h r hr) rfl

/-- At a larger radius, near-returns with a given frame factor can be concatenated to
obtain near-returns with each natural power of that factor. -/
theorem mem_closure_frameEndpoints_pow_of_lt (hn : n ≠ 0)
    (h : p ∈ closure (frameEndpoints n R p α)) (hr : R < r) (k : ℕ) :
    p ∈ closure (frameEndpoints n r p (α ^ k)) := by
  obtain ⟨y, hy, -⟩ := Metric.mem_closure_iff.1 h 1 one_pos
  have hnorm : ‖α‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one
      (((mem_frameEndpoints_iff_reachableFrame hn).1 hy).pow_fst_eq_one hn) hn
  induction k with
  | zero =>
    exact subset_closure ⟨[], trivial, fun z ↦ by simp [globalWord]⟩
  | succ k ih =>
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    let δ := min (ε / 2) (r - R)
    have hδ : 0 < δ := lt_min (half_pos hε) (sub_pos.2 hr)
    obtain ⟨x, ⟨u, hu, hgu⟩, hx⟩ := Metric.mem_closure_iff.1 ih δ hδ
    obtain ⟨y, ⟨v, hv, hgv⟩, hy⟩ := Metric.mem_closure_iff.1 h (ε / 2) (half_pos hε)
    have hxp : ‖x - p‖ < δ := by rwa [dist_comm, dist_eq_norm] at hx
    have hv' : WordValid n r v x x := by
      have ht := wordValid_add (v := x - p) hv
      rw [add_sub_cancel] at ht
      exact ht.mono (by linarith [hxp.trans_le (min_le_right (ε / 2) (r - R))])
    refine ⟨α * (x - p) + y, ⟨u ++ v, ?_, ?_⟩, ?_⟩
    · refine (wordValid_append_iff _ _ _).2 ⟨hu, ?_⟩
      simpa only [hgu, sub_self, mul_zero, zero_add] using hv'
    · intro z
      rw [globalWord_append, hgv, hgu, pow_succ]
      ring
    · rw [dist_comm, dist_eq_norm] at hy ⊢
      rw [show α * (x - p) + y - p = α * (x - p) + (y - p) by ring]
      have hle := norm_add_le (α * (x - p)) (y - p)
      rw [norm_mul, hnorm, one_mul] at hle
      linarith [hxp.trans_le (min_le_left (ε / 2) (r - R))]

/-- At a larger radius, each square root of a power of an approximate return factor is
an approximate return phase. -/
theorem hasApproximateSpinReturn_pow_of_mem_closure_frameEndpoints (hn : n ≠ 0)
    (hR : 0 < R) (hp : p ∈ diskUnion R R) (h : p ∈ closure (frameEndpoints n R p α))
    (hr : R < r) (k : ℕ) (hs : s ^ 2 = α ^ k) : HasApproximateSpinReturn n r p s := by
  have hp' : p ∈ diskUnion r r :=
    union_subset_union (closedBall_subset_closedBall hr.le) (closedBall_subset_closedBall hr.le) hp
  exact hasApproximateSpinReturn_of_mem_closure_frameEndpoints hn (hR.trans hr) hp'
    (mem_closure_frameEndpoints_pow_of_lt hn h hr k) hs

end TDCSG.Family

end
