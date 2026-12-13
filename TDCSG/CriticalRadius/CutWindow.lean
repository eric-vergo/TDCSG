/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RayFork
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two-sided limits at subcritical cuts

For each direction, centre the windows of a strict critical ray at exits from perturbed
subcritical orbits. A subsequence of windows converges to a walk with an outward boundary
contact at its centre. Beyond any prescribed distance on either side, a fixed pair of
offsets repeatedly witnesses membership on the left and nonmembership on the right.
-/

@[expose] public section

open Complex Filter Set
open scoped Topology

namespace TDCSG.CriticalRadius

open Classical in
private theorem frequently_opposite_cut_signs {P : ℕ → ℕ → Prop} {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (hcard : ∀ l m, m ≤ k l →
      m ≤ 2 * ((Finset.Ico (k l - m) (k l)).filter (P l)).card ∧
      m ≤ 2 * ((Finset.Ico (k l) (k l + m)).filter fun i ↦ ¬ P l i).card)
    (m : ℕ) : ∃ i j : ℤ, i < -(m : ℤ) ∧ (m : ℤ) < j ∧ ∃ᶠ l in atTop,
      P l ((k l : ℤ) + i).toNat ∧ ¬ P l ((k l : ℤ) + j).toNat := by
  let M := 2 * (m + 1) + 1
  -- The majority on each side cannot fit into the central block of offsets from -m to m.
  have hf : ∃ᶠ l in atTop, ∃ i : Ico (-(M : ℤ)) (-(m : ℤ)), ∃ j : Ioo (m : ℤ) (M : ℤ),
      P l ((k l : ℤ) + i).toNat ∧ ¬ P l ((k l : ℤ) + j).toNat := by
    apply Eventually.frequently
    filter_upwards [hk.eventually_ge_atTop M] with l hl
    obtain ⟨hleft, hright⟩ := hcard l M hl
    have h₁ : (Finset.Ico (k l - m) (k l)).card <
        ((Finset.Ico (k l - M) (k l)).filter (P l)).card := by
      rw [Nat.card_Ico]
      omega
    have h₂ : (Finset.Ico (k l) (k l + m + 1)).card <
        ((Finset.Ico (k l) (k l + M)).filter fun i ↦ ¬ P l i).card := by
      rw [Nat.card_Ico]
      omega
    obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_notMem_of_card_lt_card h₁
    obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card h₂
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi hi' hj hj'
    refine ⟨⟨(i : ℤ) - k l, ?_⟩, ⟨(j : ℤ) - k l, ?_⟩, ?_⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · simpa only [add_sub_cancel, Int.toNat_natCast] using And.intro hi.2 hj.2
  obtain ⟨i, hi⟩ := frequently_exists.1 hf
  obtain ⟨j, hj⟩ := frequently_exists.1 hi
  exact ⟨i, j, i.property.2, j.property.1, hj⟩

/-- Squaring the exit estimate bounds the inward component by a term vanishing with
the perturbation. The radius drops only quadratically. -/
private theorem nonneg_of_cut_exit {r t : ℝ} {z v : ℂ} (ht : 0 < t) (hz : ‖z‖ ≤ r)
    (hout : r - t ^ 2 < ‖z + t • v‖) :
    0 ≤ 2 * (star z * v).re + t * (2 * r + ‖v‖ ^ 2) := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hz
  have hsq : r ^ 2 - 2 * r * t ^ 2 ≤ ‖z + t • v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖z + t • v‖ - r), mul_le_mul_of_nonneg_left hout.le hr]
  have he : ‖z + t • v‖ ^ 2 = ‖z‖ ^ 2 + t ^ 2 * ‖v‖ ^ 2 + 2 * t * (star z * v).re := by
    rw [add_comm z, Complex.sq_norm, normSq_add, normSq_eq_norm_sq, normSq_eq_norm_sq,
      norm_smul, Real.norm_of_nonneg ht.le, real_smul, mul_assoc, re_ofReal_mul, star_def,
      mul_comm v]
    ring
  rw [he] at hsq
  apply nonneg_of_mul_nonneg_right _ ht
  linarith only [hsq, pow_le_pow_left₀ (norm_nonneg _) hz 2]

/-- In each prescribed direction a strict critical ray has a two-sided limit centred
at an outward contact. For each central block there are two fixed offsets on opposite
sides whose states repeatedly differ in membership in the perturbed initial orbit. -/
theorem IsSwitchRay.exists_cut_window {n : ℕ} {p : ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n (criticalRadius n) p a c)
    (hstrict : ∀ i, dist p (a i) < criticalRadius n) (v : ℂ) :
    ∃ (x : ℤ → ℂ × ℂ) (k : ℕ → ℕ) (q : ℕ → ℂ) (s : ℕ → ℝ),
      Tendsto k atTop atTop ∧ Tendsto q atTop (𝓝 p) ∧
      Tendsto s atTop (𝓝 (criticalRadius n)) ∧ Tendsto (window a c ∘ k) atTop (𝓝 x) ∧
      (∀ j : ℤ, IsSwitchRayLimit a c (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2)) ∧
      dist p (x 0).1 = criticalRadius n ∧ 0 ≤ (star (p - (x 0).1) * v).re ∧
      ∀ m : ℕ, ∃ i j : ℤ, i < -(m : ℤ) ∧ (m : ℤ) < j ∧ ∃ᶠ l in atTop,
        cutMember n (s l) (q l) a c ((k l : ℤ) + i).toNat ∧
        ¬ cutMember n (s l) (q l) a c ((k l : ℤ) + j).toNat := by
  let r := criticalRadius n
  choose t ht htlt u hu hout hcard using h.exists_balanced_cut hstrict v
  have htlim : Tendsto t atTop (𝓝 0) := squeeze_zero (fun j ↦ (ht j).le)
    (fun j ↦ (htlt j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x, -, φ, hφ, hx, -⟩ := h.exists_window_limits u u
  let k := u ∘ φ
  let T := t ∘ φ
  have hk : Tendsto k atTop atTop :=
    (tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans (hu j)) tendsto_id).comp hφ.tendsto_atTop
  have hT : Tendsto T atTop (𝓝 0) := htlim.comp hφ.tendsto_atTop
  have hv : Tendsto (fun l ↦ T l • v) atTop (𝓝 (0 : ℂ)) := by
    simpa using hT.smul (tendsto_const_nhds (x := v))
  have hq : Tendsto (fun l ↦ p + T l • v) atTop (𝓝 p) := by simpa using hv.const_add p
  have hs : Tendsto (fun l ↦ r - T l ^ 2) atTop (𝓝 r) := by simpa using (hT.pow 2).const_sub r
  have ha : Tendsto (fun l ↦ a (k l)) atTop (𝓝 (x 0).1) := by
    simpa only [k, Function.comp_apply, window, add_zero, Int.toNat_natCast] using
      (tendsto_pi_nhds.mp hx 0).fst_nhds
  have hz := ha.const_sub p
  have hactive (l : ℕ) : ‖p - a (k l)‖ ≤ r := by
    rw [← dist_eq_norm]
    exact h.active _
  refine ⟨x, k, _, _, hk, hq, hs, hx, limit_of_tendsto_window hk hx, ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    have hlim : Tendsto (fun l ↦ ‖p - a (k l) + T l • v‖) atTop (𝓝 ‖p - (x 0).1‖) := by
      simpa only [add_zero] using (hz.add hv).norm
    exact le_antisymm (le_of_tendsto hz.norm (Eventually.of_forall hactive))
      (le_of_tendsto_of_tendsto hs hlim (Eventually.of_forall fun l ↦ (hout (φ l)).le))
  · have hdot := (continuous_re.tendsto _).comp (hz.star.mul_const v)
    have hlim := (hdot.const_mul 2).add (hT.mul_const (2 * r + ‖v‖ ^ 2))
    have hle := ge_of_tendsto hlim (Eventually.of_forall fun l ↦
      nonneg_of_cut_exit (ht (φ l)) (hactive l) (hout (φ l)))
    linarith only [hle]
  · exact frequently_opposite_cut_signs hk (fun l ↦ hcard (φ l))

end TDCSG.CriticalRadius

end
