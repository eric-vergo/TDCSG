/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.AnalyticInvariant
public import TDCSG.Continuation.Five
import TDCSG.CriticalRadius.MinimalStrict

/-!
# Path independence without an invariant extension

At a transcendental seed the stabilizer is trivial. At the outer fivefold necklace
radius, one dense strict orbit already forces every continuous invariant to be constant
throughout the open union.
-/

@[expose] public section

open Filter Metric Set Topology TDCSG.CriticalRadius TDCSG.Supercritical

namespace TDCSG.Continuation

variable {n : ℕ} {r : ℝ} {x : ℂ} {f : ℂ → ℂ}

theorem Motion.eq_refl_of_transcendental (hn : n ≠ 0) (hx : Transcendental ℚ x)
    (a : Motion n r x x) : a = .refl n r x := by
  apply Motion.ext
  change a.slope = 1
  by_contra h
  obtain ⟨s, _, ha⟩ := a.legal
  have hu := isAlgebraic_of_pow_eq_one hn (a.slope_pow hn)
  have hb : IsAlgebraic ℚ (x - a.slope * x) := ha.isAlgebraic_snd hn
  have he : (x - a.slope * x) / (1 - a.slope) = x :=
    (div_eq_iff (sub_ne_zero.mpr (Ne.symm h))).mpr (by ring)
  apply hx
  rw [← he, div_eq_mul_inv]
  exact hb.mul (isAlgebraic_one.sub hu).inv

theorem pathIndependent_of_transcendental (hn : n ≠ 0) (hx : Transcendental ℚ x)
    (p : HolGerm x) : PathIndependent n r p := by
  rw [pathIndependent_iff hn]
  intro a
  rw [a.eq_refl_of_transcendental hn hx, Motion.transport_refl]

local notation "S" => necklaceRadius 5

theorem Invariant.five_eq_of_continuousAt (hf : Invariant 5 S f) (hx : x ∈ closedUnion S)
    (hc : ContinuousAt f x) : f x = f 0 := by
  have hs : strictOrbit 5 S 0 ⊆ {z | f z = f 0} :=
    strictOrbit_subset_of_rotation (by decide)
      (fun z hz c h hmem ↦ (hf c h z hmem).trans hz) rfl
  have hi : f '' strictOrbit 5 S 0 ⊆ {f 0} := image_subset_iff.mpr hs
  exact (closure_minimal hi isClosed_singleton)
    (mem_closure_image hc (five_strict_core (by simp) hx))

/-- Nonconstant germs can pass every strict loop test and still fail to extend as
analytic invariants on the union of the disks. -/
theorem five_extension_obstruction (hx : x ∈ openUnion S) (ht : Transcendental ℚ x)
    (p : HolGerm x) (hp : ¬p.val.IsConstant) :
    PathIndependent 5 S p ∧ ¬∃ f : ℂ → ℂ, Invariant 5 S f ∧ AnalyticOnNhd ℂ f (openUnion S) ∧
      (f : Germ (𝓝 x) ℂ) = p.val := by
  refine ⟨pathIndependent_of_transcendental (by decide) ht p, ?_⟩
  rintro ⟨f, hf, ha, he⟩
  apply hp
  rw [← he]
  have ho : IsOpen (openUnion S) := isOpen_ball.union isOpen_ball
  exact ⟨f 0, (ho.eventually_mem hx).mono fun z hz ↦
    hf.five_eq_of_continuousAt (openUnion_subset_closedUnion _ hz) (ha z hz).continuousAt⟩

end TDCSG.Continuation
