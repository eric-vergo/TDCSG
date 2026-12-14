/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.StripRecoveryLocation
public import TDCSG.Walls.GoldenIsotropyBasic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Switching configurations for the order-ten translation module

Prescribed directions admit disjoint finite clouds with pairwise matched projections.
Their sites can simultaneously avoid all translated and rotated cyclotomic coincidences.
-/

@[expose] public section

open TDCSG.Supercritical TDCSG.Supercritical.GoldenIsotropy TDCSG.CriticalRadius

namespace TDCSG.Tensor.StripRecovery

noncomputable section

open GoldenBridge Set Metric

local notation "G" => AddSubgroup.closure (Set.range fun j : ℕ ↦ 2 * η ^ j)

private theorem kernel_shift {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) {A : Set ℂ} (ha : A.Countable) :
    ∃ d : ℂ, d ∉ A ∧ ‖d‖ < ρ ∧ proj t d = 0 := by
  let v : ℂ := ⟨Real.sin t, -Real.cos t⟩
  have hv : v ≠ 0 := by
    intro h
    have hs := congrArg Complex.re h
    have hc := congrArg Complex.im h
    simp [v] at hs hc
    simpa [hs, hc] using Real.sin_sq_add_cos_sq t
  let f := fun s : ℝ ↦ (s : ℂ) * v
  have hf : Function.Injective f :=
    fun _ _ he ↦ Complex.ofReal_injective (mul_right_cancel₀ hv he)
  have ho : IsOpen (f ⁻¹' ball 0 ρ) := isOpen_ball.preimage (by unfold f; fun_prop)
  obtain ⟨s, hs, h⟩ := ((ha.preimage hf).dense_compl ℝ).inter_open_nonempty _ ho
    ⟨0, by simp [f, hρ]⟩
  refine ⟨f s, h, mem_ball_zero_iff.mp hs, ?_⟩
  simp [proj, f, v]
  ring

private theorem proj_add (t : ℝ) (p q : ℂ) : proj t (p + q) = proj t p + proj t q := by
  simp [proj]
  ring

private theorem switch_cloud (L : List ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (u : Bool × I → ℂ),
      Fintype.card I = 2 ^ L.length ∧
      (∀ i, ‖u i‖ < ρ) ∧ (∀ i j, u i - u j ∈ G → i = j) ∧
      ∀ t ∈ L, ∃ e : I ≃ I, ∀ i, proj t (u (false, i)) = proj t (u (true, e i)) := by
  induction L generalizing ρ with
  | nil =>
    have hg : (G : Set ℂ).Countable := by
      refine (countable_range fun a : Five.Label ↦ 2 * Five.Label.proj a).mono ?_
      intro x hx
      obtain ⟨a, ha⟩ := mem_iff_twice_proj.mp hx
      exact ⟨a, ha.symm⟩
    obtain ⟨d, hd, hb, -⟩ := kernel_shift hρ 0 hg
    refine ⟨Unit, inferInstance, inferInstance, fun i ↦ if i.1 then d else 0,
      by simp, ?_, ?_, by simp⟩
    · rintro ⟨b, i⟩
      cases b <;> simp [hb, hρ]
    · change d ∉ G at hd
      rintro ⟨b, i⟩ ⟨c, j⟩
      cases b <;> cases c <;> simp [hd]
  | cons t L ih =>
    obtain ⟨I, hI, hn, u, hcard, hu, hs, hm⟩ := ih (half_pos hρ)
    let A := range fun p : (Bool × I) × (Bool × I) × Five.Label ↦
      2 * Five.Label.proj p.2.2 + u p.2.1 - u p.1
    obtain ⟨d, hd, hb, hp⟩ := kernel_shift (half_pos hρ) t (show A.Countable from countable_range _)
    have avoid (i j) : u i + d - u j ∉ G := by
      intro h
      obtain ⟨a, ha⟩ := mem_iff_twice_proj.mp h
      exact hd ⟨(i, j, a), by dsimp; linear_combination -ha⟩
    let v := fun p : Bool × Bool × I ↦
      if p.2.1 then u (!p.1, p.2.2) + d else u (p.1, p.2.2)
    refine ⟨Bool × I, inferInstance, inferInstance, v, ?_, ?_, ?_, ?_⟩
    · simp [hcard, pow_succ, mul_comm]
    · rintro ⟨b, c, i⟩
      cases c
      · exact (hu _).trans (half_lt_self hρ)
      · exact (norm_add_le _ _).trans_lt (by linarith [hu (!b, i)])
    · rintro ⟨b, c, i⟩ ⟨b', c', j⟩
      cases c <;> cases c' <;> simp only [v, Bool.false_eq_true, ite_false, ite_true,
        add_sub_add_right_eq_sub]
      · intro h
        simpa using hs _ _ h
      · intro h
        exact (avoid (!b', j) (b, i) (by simpa using neg_mem h)).elim
      · exact fun h ↦ (avoid _ _ h).elim
      · intro h
        simpa using hs _ _ h
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · refine ⟨Equiv.prodCongr (show Bool ≃ Bool from
          ⟨not, not, Bool.not_not, Bool.not_not⟩) (Equiv.refl I), ?_⟩
        rintro ⟨b, i⟩
        cases b <;> simp [v, proj_add, hp]
      · obtain ⟨e, he⟩ := hm s hs
        let f : Bool × I ≃ Bool × I :=
          ⟨fun p ↦ (p.1, if p.1 then e.symm p.2 else e p.2),
            fun p ↦ (p.1, if p.1 then e p.2 else e.symm p.2),
            by rintro ⟨b, i⟩; cases b <;> simp, by rintro ⟨b, i⟩; cases b <;> simp⟩
        refine ⟨f, ?_⟩
        rintro ⟨b, i⟩
        cases b <;> simp [v, f, proj_add, he]

/-- Shift a switching cloud away from every nontrivial rotation congruence.
The identity congruences were excluded when choosing the displacements. -/
theorem regular_cloud (L : List ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (u : Bool × I → ℂ),
      Fintype.card I = 2 ^ L.length ∧
      (∀ i, ‖u i‖ < ρ) ∧ (∀ i j k, u i - η ^ (k : ℕ) * u j ∈ G → i = j ∧ η ^ k = 1) ∧
      ∀ t ∈ L, ∃ e : I ≃ I, ∀ i, proj t (u (false, i)) = proj t (u (true, e i)) := by
  obtain ⟨I, hI, hn, u, hcard, hu, hs, hm⟩ := switch_cloud L (half_pos hρ)
  let bad := fun (p : (Bool × I) × (Bool × I) × ℕ × Five.Label) ↦
    (2 * Five.Label.proj p.2.2.2 - u p.1 + η ^ p.2.2.1 * u p.2.1) / (1 - η ^ p.2.2.1)
  obtain ⟨d, hd, hb⟩ := ((countable_range bad).dense_compl ℝ).inter_open_nonempty
    (ball 0 (ρ / 2)) isOpen_ball ⟨0, mem_ball_self (half_pos hρ)⟩
  refine ⟨I, hI, hn, fun i ↦ u i + d, hcard, ?_, ?_, ?_⟩
  · intro i
    exact (norm_add_le _ _).trans_lt (by linarith [hu i, mem_ball_zero_iff.mp hd])
  · intro i j k h
    dsimp only at h
    by_cases he : η ^ k = 1
    · rw [he, one_mul, add_sub_add_right_eq_sub] at h
      exact ⟨hs i j h, he⟩
    obtain ⟨a, ha⟩ := mem_iff_twice_proj.mp h
    apply False.elim
    apply hb
    refine ⟨(i, j, k, a), (div_eq_iff (sub_ne_zero.mpr (Ne.symm he))).mpr ?_⟩
    dsimp only
    linear_combination -ha
  · intro t ht
    obtain ⟨e, he⟩ := hm t ht
    exact ⟨e, fun i ↦ by simp [proj_add, he]⟩

end

end TDCSG.Tensor.StripRecovery
