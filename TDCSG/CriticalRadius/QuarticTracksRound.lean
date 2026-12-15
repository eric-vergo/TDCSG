/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.UnitInterval

/-!
# Bounded paths for a finite set of displacements

Round the coefficients along a straight segment. At any fixed parameter
the permitted roundings are connected by changing one coordinate by one
at a time. The total excursion is bounded independently of the counts.
-/

@[expose] public section

open Submodule Set
open scoped unitInterval

namespace TDCSG.CriticalRadius.Sturmian.QuarticTracks

variable {E : Type*} [NormedAddCommGroup E] {P : Set E} {S : Finset E} {R : ℝ}

private def Close (S : Finset E) (θ : E → ℝ) (i : E → ℤ) : Prop :=
  ∀ u ∈ S, |(i u : ℝ) - θ u| < 1

private def total (S : Finset E) (i : E → ℤ) : E := ∑ u ∈ S, i u • u

private theorem close_iff {θ : E → ℝ} {i j : E → ℤ}
    (hi : Close S θ i) (hj : Close S θ j)
    (hb : ∀ k, Close S θ k → ‖total S k‖ ≤ R)
    (hs : ∀ u ∈ S, ∀ z : E, ‖z‖ ≤ R → ‖z + u‖ ≤ R → (z ∈ P ↔ z + u ∈ P)) :
    total S i ∈ P ↔ total S j ∈ P := by
  classical
  suffices ∀ T : Finset E, T ⊆ S → (∀ u ∈ S, u ∉ T → i u = j u) →
      (total S i ∈ P ↔ total S j ∈ P) from
    this S Subset.rfl (fun _ hu hn ↦ (hn hu).elim)
  intro T
  induction T using Finset.induction_on generalizing i with
  | empty =>
    intro _ h
    have he : total S i = total S j :=
      Finset.sum_congr rfl fun u hu ↦ by rw [h u hu (by simp)]
    rw [he]
  | @insert u T hu ih =>
    intro hsub h
    have huS := hsub (Finset.mem_insert_self u T)
    let k := Function.update i u (j u)
    have hk : Close S θ k := by
      intro v hv
      by_cases he : v = u
      · subst v
        simpa [k] using hj _ huS
      · simpa [k, he] using hi _ hv
    refine Iff.trans ?_ (ih hk (Finset.Subset.trans (Finset.subset_insert _ _) hsub) ?_)
    · let z := ∑ v ∈ S.erase u, i v • v
      have ei : total S i = z + i u • u := (S.sum_erase_add (fun v ↦ i v • v) huS).symm
      have ek : total S k = z + j u • u := by
        rw [total, ← S.sum_erase_add _ huS, show k u = j u by simp [k]]
        exact congrArg (· + j u • u) (Finset.sum_congr rfl fun v hv ↦ by
          rw [show k v = i v from Function.update_of_ne (Finset.mem_erase.mp hv).1 ..])
      have step {l : ℤ} : z + (l + 1) • u = z + l • u + u := by
        rw [add_smul, one_smul, add_assoc]
      have h₁ := hb i hi
      have h₂ := hb k hk
      rw [ei] at h₁ ⊢
      rw [ek] at h₂ ⊢
      have hij : (i u : ℝ) < (j u : ℝ) + 2 := by
        linarith [(abs_lt.mp (hi u huS)).2, (abs_lt.mp (hj u huS)).1]
      have hji : (j u : ℝ) < (i u : ℝ) + 2 := by
        linarith [(abs_lt.mp (hj u huS)).2, (abs_lt.mp (hi u huS)).1]
      have hij' : i u < j u + 2 := by exact_mod_cast hij
      have hji' : j u < i u + 2 := by exact_mod_cast hji
      rcases (show i u = j u ∨ i u = j u + 1 ∨ j u = i u + 1 by omega) with e | e | e
      · rw [e]
      · rw [e, step] at h₁ ⊢
        exact (hs u huS _ h₂ h₁).symm
      · rw [e, step] at h₂ ⊢
        exact hs u huS _ h₁ h₂
    · intro v hv hn
      by_cases he : v = u
      · simp [k, he]
      · rw [show k v = i v from Function.update_of_ne he ..]
        exact h v hv (by simp [he, hn])

variable [NormedSpace ℝ E]

/-- The integer combination is reachable if moves preserve membership
whenever both endpoints lie in the specified ball. -/
theorem mem_of_bounded_steps {x : E} (hx : x ∈ span ℤ (S : Set E))
    (hzero : 0 ∈ P)
    (hstep : ∀ u ∈ S, ∀ z : E, ‖z‖ ≤ ‖x‖ + ∑ v ∈ S, ‖v‖ →
      ‖z + u‖ ≤ ‖x‖ + ∑ v ∈ S, ‖v‖ → (z ∈ P ↔ z + u ∈ P)) :
    x ∈ P := by
  obtain ⟨c, _, hc⟩ := mem_span_finset.mp hx
  let θ (t : I) (u : E) := (t : ℝ) * (c u : ℝ)
  have bound (t : I) (k : E → ℤ) (hk : Close S (θ t) k) :
      ‖total S k‖ ≤ ‖x‖ + ∑ v ∈ S, ‖v‖ := by
    have he : total S k = (t : ℝ) • x + ∑ v ∈ S, ((k v : ℝ) - θ t v) • v := by
      simp only [total, θ, ← hc, sub_smul, mul_smul, Int.cast_smul_eq_zsmul,
        Finset.sum_sub_distrib, Finset.smul_sum]
      abel
    rw [he]
    refine (norm_add_le ..).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
    · rw [norm_smul, Real.norm_of_nonneg t.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    · apply Finset.sum_le_sum
      intro v hv
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hk _ hv).le
  have hopen (k : E → ℤ) : IsOpen {t : I | Close S (θ t) k} := by
    simp only [Close, ofPred_forall]
    exact isOpen_biInter_finset fun u _ ↦ isOpen_lt
      (continuous_const.sub (continuous_subtype_val.mul continuous_const)).abs continuous_const
  let U : Set I := {t | ∃ k, Close S (θ t) k ∧ total S k ∈ P}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨k, hk, hm⟩
    exact Filter.mem_of_superset ((hopen k).mem_nhds hk) fun _ h ↦ ⟨k, h, hm⟩
  have hcU : IsOpen Uᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    let k (u : E) := ⌊θ t u⌋
    have hk : Close S (θ t) k := by
      intro u _
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact Int.fract_lt_one _
    apply Filter.mem_of_superset ((hopen k).mem_nhds hk)
    rintro s hs ⟨l, hl, hm⟩
    exact ht ⟨k, hk, (close_iff hl hs (bound s) hstep).mp hm⟩
  have hzero' : (0 : I) ∈ U := ⟨0, by simp [Close, θ], by simpa [total] using hzero⟩
  have hone : (1 : I) ∈ U := by
    rw [IsClopen.eq_univ ⟨isOpen_compl_iff.mp hcU, hU⟩ ⟨0, hzero'⟩]
    exact mem_univ _
  obtain ⟨k, hk, hm⟩ := hone
  have hc' : Close S (θ 1) c := by simp [Close, θ]
  rw [← hc]
  exact (close_iff hk hc' (bound 1) hstep).mp hm

end TDCSG.CriticalRadius.Sturmian.QuarticTracks
