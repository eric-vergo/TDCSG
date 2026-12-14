/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.ThermalCoverPole

/-!
# Minimal branch lists by pole detection
-/

@[expose] public section

open Filter Topology Finset ZMod Metric
open scoped Real

namespace TDCSG.Continuation.ThermalCover

noncomputable section

variable {N : ℕ} [NeZero N] {x : ℂ}

/-- A constant-coefficient polynomial in Bose functions with multipliers from `S`.
The germ comparison is made at the marked point `x`. -/
def Reads (c : ZMod N → ℂ) (x : ℂ) (S : Set ℂ) : Prop :=
  ∃ f ∈ Algebra.adjoin ℂ (bose '' S), f =ᶠ[𝓝 x] kernel c

private theorem adjoin_analytic {S : Set ℂ} {f : ℂ → ℂ}
    (hf : f ∈ Algebra.adjoin ℂ (bose '' S)) (h : ∀ a ∈ S, a * x ≠ 1) :
    AnalyticAt ℂ f x := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨a, ha, rfl⟩ := hf
    exact bose_analytic (h _ ha)
  | algebraMap => exact analyticAt_const
  | add _ _ _ _ ha hb => exact ha.add hb
  | mul _ _ _ _ ha hb => exact ha.mul hb

theorem residue_eq_of_continuous {c : ZMod N → ℂ} {f : ℂ → ℂ} (j : ZMod N)
    (h : Set.EqOn f (kernel c) (ball 0 1))
    (hc : ContinuousAt f (stdAddChar j)) : residue c j = 0 := by
  have : (𝓝[ball (0 : ℂ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]
    simp [mem_closedBall]
  have ht : Tendsto (fun z ↦ (1 - z) * f (stdAddChar j * z)) (𝓝[ball 0 1] 1) (𝓝 0) := by
    have hh : ContinuousAt (fun z ↦ (1 - z) * f (stdAddChar j * z)) 1 := by
      refine ContinuousAt.mul (by fun_prop)
        (ContinuousAt.comp (f := fun z ↦ stdAddChar j * z) (g := f) ?_ (by fun_prop))
      simpa using hc
    simpa using (hh.continuousWithinAt (s := ball 0 1)).tendsto
  have hs : ball (0 : ℂ) 1 ⊆ ({1} : Set ℂ)ᶜ := by
    rintro z hz rfl
    simp [mem_ball] at hz
  refine tendsto_nhds_unique ((radial c j).mono_left (nhdsWithin_mono _ hs)) (ht.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [h (show stdAddChar j * z ∈ ball 0 1 by
    simpa [mem_ball, norm_mul, norm_phase] using hz)]

theorem required {c : ZMod N → ℂ} {S : Set ℂ} (hx : ‖x‖ < 1) (hs : ∀ a ∈ S, ‖a‖ = 1)
    (h : Reads c x S) (j : ZMod N) (hj : residue c j ≠ 0) :
    stdAddChar (-j) ∈ S := by
  obtain ⟨f, hf, he⟩ := h
  have ha : AnalyticOnNhd ℂ f (ball 0 1) :=
    fun _ hz ↦ adjoin_analytic hf fun a h ↦ regular (hs a h) (by simpa [mem_ball] using hz)
  have hb : AnalyticOnNhd ℂ (kernel c) (ball 0 1) :=
    fun _ hz ↦ kernel_analytic c (by simpa [mem_ball] using hz)
  have heq := ha.eqOn_of_preconnected_of_eventuallyEq hb
    (convex_ball 0 1).isPreconnected (by simpa [mem_ball]) he
  by_contra hm
  apply hj (residue_eq_of_continuous j heq (adjoin_analytic hf ?_).continuousAt)
  intro a ha h
  have he : a = stdAddChar (-j) := mul_right_cancel₀
    (norm_ne_zero_iff.mp ((norm_phase j).symm ▸ one_ne_zero))
    (h.trans ((phase_pair j j).mpr rfl).symm)
  exact hm (he ▸ ha)

/-- A minimal list for the linear synthesis. -/
def support (c : ZMod N → ℂ) : Finset (ZMod N) :=
  univ.filter fun j ↦ residue c j ≠ 0

theorem mem_support (c : ZMod N → ℂ) (j : ZMod N) :
    j ∈ support c ↔ residue c j ≠ 0 := by simp [support]

theorem linear (c : ZMod N → ℂ) :
    kernel c = ∑ j ∈ support c, residue c j • bose (stdAddChar (-j)) := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  unfold kernel
  symm
  apply sum_subset (subset_univ _)
  exact fun j _ hj ↦ by
    rw [not_not.mp (mt (mem_support c j).mpr hj), zero_mul]

theorem sufficient {c : ZMod N → ℂ} {S : Set ℂ}
    (h : ∀ j ∈ support c, stdAddChar (-j) ∈ S) : Reads c x S := by
  refine ⟨kernel c, ?_, .rfl⟩
  rw [linear]
  exact Subalgebra.sum_mem _ fun j hj ↦ Subalgebra.smul_mem _
    (Algebra.subset_adjoin (s := bose '' S) ⟨_, h j hj, rfl⟩) _

/-- Sharp for polynomial and linear readouts, even with unrelated extra frequencies. -/
theorem reads_iff (c : ZMod N → ℂ) (hx : ‖x‖ < 1) {S : Set ℂ}
    (hs : ∀ a ∈ S, ‖a‖ = 1) :
    Reads c x S ↔ ∀ j ∈ support c, stdAddChar (-j) ∈ S :=
  ⟨fun h j hj ↦ required hx hs h j ((mem_support c j).mp hj), sufficient⟩

theorem count_le {c : ZMod N → ℂ} (hx : ‖x‖ < 1) {s : Finset ℂ}
    (hs : ∀ a ∈ s, ‖a‖ = 1) (h : Reads c x s) : (support c).card ≤ s.card :=
  card_le_card_of_injOn (fun j ↦ stdAddChar (-j))
    (fun j hj ↦ (reads_iff c hx hs).mp h j hj)
    (injective_stdAddChar.comp neg_injective).injOn

end

end TDCSG.Continuation.ThermalCover
