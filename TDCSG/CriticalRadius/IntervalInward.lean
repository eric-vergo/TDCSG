/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalCutoff
public import TDCSG.ForMathlib.MovingIntervals
import Mathlib.Tactic.Linarith

/-!
# Inward deformations of interval systems

A single rational-linear map prescribes the velocities of the endpoints. Weakly inward
velocities give nested windows. With strictly inward velocities and finitely many windows,
every positive deformation lies inside a positive uniform erosion.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Filter Set Topology

variable {ι κ : Type*} (G : IntervalSystem ι κ) (D : ℝ →ₗ[ℚ] ℝ)

/-- Move each window endpoint by its prescribed velocity, keeping all edge types fixed. -/
noncomputable def deform (t : ℝ) : IntervalSystem ι κ where
  lo i := G.lo i + t * D (G.lo i)
  hi i := G.hi i + t * D (G.hi i)
  src := G.src
  dst := G.dst
  shift := G.shift

/-- A weakly inward velocity fixes algebraic offsets and may leave endpoints stationary. -/
structure WeakInward : Prop where
  /-- Algebraic offsets are fixed. -/
  alg : ∀ a, IsAlgebraic ℚ a → D a = 0
  /-- Lower endpoints do not move to the left. -/
  lo : ∀ i, 0 ≤ D (G.lo i)
  /-- Upper endpoints do not move to the right. -/
  hi : ∀ i, D (G.hi i) ≤ 0

/-- The velocity map vanishes on algebraic offsets and moves all endpoints inward. -/
structure Inward : Prop where
  /-- Algebraic offsets are fixed. -/
  alg : ∀ a, IsAlgebraic ℚ a → D a = 0
  /-- Lower endpoints move to the right. -/
  lo : ∀ i, 0 < D (G.lo i)
  /-- Upper endpoints move to the left. -/
  hi : ∀ i, D (G.hi i) < 0

@[simp] theorem deform_zero : G.deform D 0 = G := by
  simp [deform]

variable {D}

/-- A strictly inward velocity is weakly inward. -/
theorem Inward.weak {G : IntervalSystem ι κ} (hD : G.Inward D) : G.WeakInward D :=
  ⟨hD.alg, fun i ↦ (hD.lo i).le, fun i ↦ (hD.hi i).le⟩

/-- At an algebraic offset, activity is a moving interval test on the root coordinate. -/
theorem WeakInward.active_deform_move_iff_mem_movingIcc {G : IntervalSystem ι κ}
    (hD : G.WeakInward D) (t x : ℝ) (p : ι × ℝ) (hp : IsAlgebraic ℚ p.2) :
    (G.deform D t).Active 0 (move x p) ↔
      x ∈ movingIcc D t (G.lo p.1 - p.2) (G.hi p.1 - p.2) := by
  simp only [Active, deform, move, movingIcc, map_sub, hD.alg _ hp, sub_zero, add_zero, mem_Icc]
  refine and_congr ?_ ?_ <;> constructor <;> intro h <;> linarith

/-- The moving interval test for strictly inward velocities. -/
theorem active_deform_move_iff_mem_movingIcc (hD : G.Inward D) (t x : ℝ) (p : ι × ℝ)
    (hp : IsAlgebraic ℚ p.2) :
    (G.deform D t).Active 0 (move x p) ↔
      x ∈ movingIcc D t (G.lo p.1 - p.2) (G.hi p.1 - p.2) :=
  hD.weak.active_deform_move_iff_mem_movingIcc t x p hp

variable {G}

/-- Weakly inward deformations can only remove occurrences as the parameter increases. -/
theorem WeakInward.edges_deform_antitone (hD : G.WeakInward D) :
    Antitone (fun t ↦ (G.deform D t).edges 0) := by
  intro s t hst
  have hactive (v : ι × ℝ) (hv : (G.deform D t).Active 0 v) : (G.deform D s).Active 0 v := by
    simp only [Active, deform, add_zero, sub_zero] at hv ⊢
    exact ⟨(add_le_add_right (mul_le_mul_of_nonneg_right hst (hD.lo v.1)) _).trans hv.1,
      hv.2.trans (add_le_add_right (mul_le_mul_of_nonpos_right hst (hD.hi v.1)) _)⟩
  exact fun p hp ↦ ⟨hactive (G.left p) hp.1, hactive (G.right p) hp.2⟩

/-- Every nonnegative weakly inward deformation lies inside the original windows. -/
theorem WeakInward.edges_deform_subset (hD : G.WeakInward D) {t : ℝ} (ht : 0 ≤ t) :
    (G.deform D t).edges 0 ⊆ G.edges 0 := by
  simpa only [deform_zero] using hD.edges_deform_antitone ht

variable [Finite ι]

/-- A fixed positive uniform erosion lies inside every sufficiently small deformation. -/
theorem eventually_edges_subset_deform (G : IntervalSystem ι κ) (D : ℝ →ₗ[ℚ] ℝ)
    {s : ℝ} (hs : 0 < s) : ∀ᶠ t in 𝓝 (0 : ℝ), G.edges s ⊆ (G.deform D t).edges 0 := by
  have hsmall (v : ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), t * v < s :=
    (continuousAt_id.mul continuousAt_const).eventually (gt_mem_nhds (by simpa using hs))
  filter_upwards [eventually_all.2 fun i ↦ (hsmall (D (G.lo i))).and
    (hsmall (-D (G.hi i)))] with t ht
  have hactive (v : ι × ℝ) (hv : G.Active s v) : (G.deform D t).Active 0 v := by
    simp only [Active, deform, add_zero, sub_zero]
    exact ⟨(add_le_add_right (ht v.1).1.le _).trans hv.1, hv.2.trans (by linarith [(ht v.1).2])⟩
  exact fun p hp ↦ ⟨hactive (G.left p) hp.1, hactive (G.right p) hp.2⟩

/-- A positive deformation is contained in a positive uniform erosion. -/
theorem Inward.exists_edges_deform_subset (hD : G.Inward D) {t : ℝ} (ht : 0 < t) :
    ∃ s > 0, (G.deform D t).edges 0 ⊆ G.edges s := by
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, s < t * D (G.lo i) ∧ s < -(t * D (G.hi i)) :=
    eventually_all.2 fun i ↦
      (eventually_lt_nhds (mul_pos ht (hD.lo i))).filter_mono nhdsWithin_le_nhds |>.and
        ((eventually_lt_nhds (neg_pos.2 (mul_neg_of_pos_of_neg ht (hD.hi i)))).filter_mono
          nhdsWithin_le_nhds)
  obtain ⟨s, hs, hs'⟩ := (hsmall.and eventually_mem_nhdsWithin).exists
  have hactive (v : ι × ℝ) (hv : (G.deform D t).Active 0 v) : G.Active s v := by
    simp only [Active, deform, add_zero, sub_zero] at hv
    exact ⟨(add_le_add_right (hs v.1).1.le _).trans hv.1, hv.2.trans (by linarith [(hs v.1).2])⟩
  exact ⟨s, hs', fun p hp ↦ ⟨hactive (G.left p) hp.1, hactive (G.right p) hp.2⟩⟩

/-- Finiteness under every positive uniform erosion implies finiteness after deformation. -/
theorem Inward.finite_comp_deform (hD : G.Inward D)
    (hfin : ∀ s > 0, ∀ v, (G.comp (G.edges s) v).Finite) {t : ℝ} (ht : 0 < t) (v : ι × ℝ) :
    (G.comp ((G.deform D t).edges 0) v).Finite := by
  obtain ⟨s, hs, hsub⟩ := hD.exists_edges_deform_subset ht
  exact (hfin s hs v).subset fun _ hv ↦ Reach.mono hv hsub

end TDCSG.CriticalRadius.IntervalSystem
