/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskSpectrumBasic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Compactness.Compact

/-!
# Uniform stability for bounded total mass

A fixed lower bound on a single coefficient cuts out a compact set in
the product topology on a ball for the sum of absolute values. Nonzero
convolution readings give an open cover, hence finitely many tests suffice.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace TDCSG.Walls.MaskSpectrum

private theorem compact_mass (M : ℝ) :
    IsCompact {c : ℂ → ℂ | ∀ S : Finset ℂ, ∑ z ∈ S, ‖c z‖ ≤ M} := by
  have h := isCompact_univ_pi (X := fun _ : ℂ ↦ ℂ)
    (s := fun _ ↦ closedBall 0 M) (fun _ ↦ isCompact_closedBall _ _)
  refine h.of_isClosed_subset ?_ ?_
  · rw [ofPred_forall]
    refine isClosed_iInter fun S ↦ isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun z _ ↦ (continuous_apply z).norm
  · intro c hc z _
    simpa only [mem_closedBall, dist_zero_right, Finset.sum_singleton] using hc {z}

/-- Uniform recovery at any point from readings at a fixed finite set of
displacements. The total mass bound is independent of the number of atoms. -/
theorem finite_tests (A : Finset ℂ) (ha : A.Nonempty) (M : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ F : Finset ℂ, ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℂ → ℂ, Summable c →
      (∑' z, ‖c z‖) ≤ M → ∀ x : ℂ,
        (∀ z ∈ F, ‖∑ a ∈ A, c (z + x - a)‖ ≤ ε) → ‖c x‖ < d := by
  classical
  let K := {c : ℂ → ℂ | ∀ S : Finset ℂ, ∑ z ∈ S, ‖c z‖ ≤ M} ∩ {c | d ≤ ‖c 0‖}
  have hk : IsCompact K :=
    (compact_mass M).inter_right (isClosed_le continuous_const (continuous_apply 0).norm)
  let U (p : ℂ × Ioi (0 : ℝ)) := {c : ℂ → ℂ | p.2.val < ‖∑ a ∈ A, c (p.1 - a)‖}
  have ho (p) : IsOpen (U p) := isOpen_lt continuous_const
    (continuous_finsetSum _ (fun a _ ↦ continuous_apply (p.1 - a))).norm
  have hcov : K ⊆ ⋃ p, U p := by
    intro c hc
    have hs : Summable c := .of_norm <| summable_of_sum_le (fun _ ↦ norm_nonneg _) hc.1
    have hn : ¬ ∀ z, ∑ a ∈ A, c (z - a) = 0 := by
      intro hz
      have h0 := hd.trans_le hc.2
      rw [cancel A ha c hs hz, norm_zero] at h0
      exact h0.false
    obtain ⟨z, hz⟩ := not_forall.mp hn
    obtain ⟨e, he, he'⟩ := exists_between (norm_pos_iff.mpr hz)
    exact mem_iUnion.mpr ⟨(z, ⟨e, he⟩), he'⟩
  obtain ⟨S, hS⟩ := hk.elim_finite_subcover U ho hcov
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p ∈ S, ε ∈ Ioo 0 p.2.val :=
    (eventually_all_finset S).mpr fun p _ ↦ Ioo_mem_nhdsGT p.2.property
  obtain ⟨ε, hε, hp⟩ := (Eventually.and eventually_mem_nhdsWithin he).exists
  refine ⟨S.image Prod.fst, ε, hε, ?_⟩
  intro c hc hm x hx
  by_contra! h
  have hK : (fun z ↦ c (z + x)) ∈ K := by
    refine ⟨fun T ↦ ?_, by simpa using h⟩
    have ht := ((Equiv.addRight x).summable_iff.mpr hc.norm).sum_le_tsum T
      (fun _ _ ↦ norm_nonneg _)
    exact ht.trans (((Equiv.addRight x).tsum_eq _).trans_le hm)
  obtain ⟨p, hps, hpu⟩ := mem_iUnion₂.mp (hS hK)
  have hle := hx _ (Finset.mem_image_of_mem Prod.fst hps)
  simp only [U, mem_ofPred, sub_add_eq_add_sub] at hpu
  exact hpu.not_ge (hle.trans (hp p hps).2.le)

/-- For every submask of a fixed finite menu, the same tolerance suffices
to control all coefficients at once. -/
theorem uniform_menu (U : Finset ℂ) (M : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Finset ℂ, A.Nonempty → A ⊆ U →
      ∀ c : ℂ → ℂ, Summable c → (∑' z, ‖c z‖) ≤ M →
        (∀ z, ‖∑ a ∈ A, c (z - a)‖ ≤ ε) → ∀ x, ‖c x‖ < d := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ A ∈ U.powerset, A.Nonempty →
      ∀ c : ℂ → ℂ, Summable c → (∑' z, ‖c z‖) ≤ M →
        (∀ z, ‖∑ a ∈ A, c (z - a)‖ ≤ ε) → ∀ x, ‖c x‖ < d := by
    refine (eventually_all_finset _).mpr fun A _ ↦ ?_
    by_cases ha : A.Nonempty
    · obtain ⟨F, ε, hε, h⟩ := finite_tests A ha M hd
      filter_upwards [Ioo_mem_nhdsGT hε] with e he
      exact fun _ c hc hm hz x ↦ h c hc hm x fun z _ ↦ (hz _).trans he.2.le
    exact Eventually.of_forall fun _ h ↦ (ha h).elim
  obtain ⟨ε, hε, h⟩ := (Eventually.and eventually_mem_nhdsWithin he).exists
  exact ⟨ε, hε, fun A ha hu ↦ h A (Finset.mem_powerset.mpr hu) ha⟩

end TDCSG.Walls.MaskSpectrum
