/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.ApproximateSpinReturn
public import TDCSG.Family.ChainChord
import TDCSG.CriticalRadius.MinimalStrict
import TDCSG.CriticalRadius.OrbitQuotient
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Persistent spin returns and labels on chains

A phase is persistent at a critical seed if it is an approximate return at every
larger radius. The `k`th powers of the squared persistent phases are all trivial
exactly when the `k`th powers of the frame factors transport consistent labels at
one positive jump bound common to all critical seeds.
-/

public section

open Filter Metric Set TDCSG.CriticalRadius
open scoped Topology

namespace TDCSG.Family

variable {n : ℕ} {R : ℝ}

/-- If a factor cannot occur on arbitrarily fine closed chains at any one seed, then
one positive jump bound rules out that factor at every seed. -/
private theorem eventually_no_closed_frameChain {α : ℂ}
    (h : ∀ x, ¬ ∀ δ > 0, FrameChain n R δ x x α) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, ¬ FrameChain n R δ x x α := by
  let U (δ : Ioi (0 : ℝ)) := interior {x | ¬ FrameChain n R δ x x α}
  have hanti : Antitone U :=
    fun _ _ hle ↦ interior_mono fun _ hx hc ↦ hx (hc.mono hle)
  have hcover : {x : ℂ | (orbit n n R R x).Infinite} ⊆ ⋃ δ, U δ := by
    intro x hx
    push Not at h
    obtain ⟨δ, hδ, hbad⟩ := h x
    refine mem_iUnion.mpr ⟨⟨δ, hδ⟩, mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨δ, hδ, ?_⟩)⟩
    intro y hy hc
    have hj := FrameChain.jump hc.infinite_left hx (mem_ball.mp hy)
    exact hbad (by simpa only [inv_one, mul_one, one_mul] using (hj.symm.trans hc).trans hj)
  have : Nonempty (Ioi (0 : ℝ)) := nonempty_Ioi.to_subtype
  obtain ⟨δ, hδ⟩ := (isCompact_setOf_infinite_orbit n R).elim_directed_cover U
    (fun _ ↦ isOpen_interior) hcover fun a b ↦
      ⟨min a b, hanti (min_le_left _ _), hanti (min_le_right _ _)⟩
  filter_upwards [(nhdsGT_basis (0 : ℝ)).mem_of_mem δ.2] with ε hε x hc
  exact (show ¬ FrameChain n R δ x x α from interior_subset (hδ hc.infinite_left))
    (hc.mono hε.2.le)

/-- A condition on the factors of all arbitrarily fine closed chains already holds for
every closed chain at one common positive jump bound. -/
theorem forall_pos_closed_frameChain_iff_exists_pos {P : ℂ → Prop} :
    (∀ x α, (∀ δ > 0, FrameChain n R δ x x α) → P α) ↔
      ∃ δ > 0, ∀ x α, FrameChain n R δ x x α → P α := by
  refine ⟨fun h ↦ ?_, fun ⟨δ, hδ, h⟩ x α hc ↦ h x α (hc δ hδ)⟩
  by_cases hn : n = 0
  · exact ⟨1, one_pos, fun _ _ hc ↦
      (order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hc.infinite_left⟩ hn).elim⟩
  have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ α ∈ {a : ℂ | a ^ n = 1}, ∀ x,
      FrameChain n R δ x x α → P α := by
    apply (eventually_all_finite (finite_setOf_pow_eq_one hn)).mpr
    intro α _
    by_cases hp : P α
    · exact Eventually.of_forall fun _ _ _ ↦ hp
    filter_upwards [eventually_no_closed_frameChain (fun x hc ↦ hp (h x α hc))] with δ hδ x hc
    exact (hδ x hc).elim
  obtain ⟨δ, hδ, hd⟩ := (eventually_mem_nhdsWithin.and hall).exists
  exact ⟨δ, hδ, fun x α hc ↦ hd α hc.pow_eq_one x hc⟩

/-- At the critical radius the squared persistent spin phases have trivial `k`th power
if and only if the `k`th powers of the frame factors give a consistent labelling at
some positive jump bound. -/
theorem forall_persistent_spinReturn_pow_eq_one_iff_exists_label (k : ℕ) :
    (∀ x s, (orbit n n (criticalRadius n) (criticalRadius n) x).Infinite →
      (∀ t > criticalRadius n, HasApproximateSpinReturn n t x s) → (s ^ 2) ^ k = 1) ↔
      ∃ δ > 0, ∃ f : ℂ → ℂ, (∀ x, f x ^ n = 1) ∧
        ∀ x y α, FrameChain n (criticalRadius n) δ x y α → f y = α ^ k * f x := by
  simp_rw [← forall_frameChain_pow_eq_one_iff_exists_label]
  rw [← forall_pos_closed_frameChain_iff_exists_pos (P := fun a ↦ a ^ k = 1)]
  constructor
  · intro h x α hc
    obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq α (show 0 < 2 from two_pos)
    have hx := (hc 1 one_pos).infinite_left
    exact h x s hx ((forall_gt_hasApproximateSpinReturn_iff_forall_pos_frameChain hx).mpr hc)
  · intro h x s hx hs
    exact h x _ ((forall_gt_hasApproximateSpinReturn_iff_forall_pos_frameChain hx).mp hs)

end TDCSG.Family

end
