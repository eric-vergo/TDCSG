/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SwitchWalk

import Mathlib.Algebra.Category.Grp.Injective
import TDCSG.CriticalRadius.SupercriticalCosets

/-!
# Average drift from proper integer heights

A bounded injective walk covered by finitely many cosets of a subgroup with a proper
integer height has boundedly many states at each height. An additive extension of the
height therefore measures displacement whose average per step does not tend to zero.
-/

@[expose] public section

open Complex Filter Set
open scoped Real Topology

namespace TDCSG.CriticalRadius

/-- An integer sequence with uniformly bounded multiplicities cannot be sublinear. -/
private theorem not_tendsto_intCast_div_of_injective {α : Type*} [Finite α] {u : ℕ → ℤ}
    {v : ℕ → α} (hinj : Function.Injective (fun i ↦ (u i, v i))) :
    ¬ Tendsto (fun i : ℕ ↦ (u i : ℝ) / (i : ℝ)) atTop (𝓝 0) := by
  classical
  intro hlim
  let : Fintype α := Fintype.ofFinite α
  let C := Fintype.card α
  let D := 4 * (C + 1)
  have hD : 0 < (D : ℝ) := by dsimp [D]; positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hlim (1 / (D : ℝ)) (by positivity)
  let B := (Finset.range (M + 1)).sup fun i ↦ (u i).natAbs
  let N := D * (B + 1)
  -- Both the exceptional prefix and the subsequent values through `N` fit in this interval.
  have hN (i : ℕ) (hi : i ≤ N) : |u i| ≤ ((B : ℤ) + 1) := by
    by_cases hiM : i < M + 1
    · have hb : (u i).natAbs ≤ B :=
        Finset.le_sup (f := fun n ↦ (u n).natAbs) (Finset.mem_range.2 hiM)
      simpa only [Int.natCast_natAbs, Nat.cast_succ] using Int.ofNat_le.2 (hb.trans (Nat.le_succ B))
    · have h := (hM i (by omega)).le
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (Nat.cast_nonneg i : 0 ≤ (i : ℝ))] at h
      have hi' : (i : ℝ) ≤ (D : ℝ) * ((B : ℝ) + 1) := by exact_mod_cast hi
      have hbound : |(u i : ℝ)| ≤ (B : ℝ) + 1 := by
        calc
          |(u i : ℝ)| ≤ (1 / (D : ℝ)) * i := (div_le_iff₀ (Nat.cast_pos.2 (by omega))).1 h
          _ ≤ (1 / (D : ℝ)) * ((D : ℝ) * ((B : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hi' (by positivity)
          _ = (B : ℝ) + 1 := by rw [← mul_assoc, one_div_mul_cancel hD.ne', one_mul]
      exact_mod_cast hbound
  let I := Finset.Icc (-((B : ℤ) + 1)) ((B : ℤ) + 1)
  have hcard : (N + 1) ≤ I.card * C := by
    simpa only [Finset.card_range, Finset.card_product, Finset.card_univ] using
      (Finset.card_le_card_of_injOn (s := Finset.range (N + 1)) (t := I ×ˢ Finset.univ)
        (fun i ↦ (u i, v i)) (fun i hi ↦ Finset.mem_product.2
          ⟨Finset.mem_Icc.2 (abs_le.1 (hN i (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))),
            Finset.mem_univ _⟩) hinj.injOn)
  have hI : I.card ≤ 4 * (B + 1) := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  have hcount : I.card * C ≤ N := calc
    _ ≤ (4 * (B + 1)) * C := Nat.mul_le_mul_right C hI
    _ ≤ (4 * (B + 1)) * (C + 1) := Nat.mul_le_mul_left _ (Nat.le_succ C)
    _ = N := by dsimp [N, D]; ring
  exact Nat.not_succ_le_self N (hcard.trans hcount)

/-- An injective sequence of states in a bounded disk with a finite coset cover admits
an additive functional whose average displacement from the initial state does not
tend to zero. -/
theorem exists_not_tendsto_average_displacement_of_finite_coset_cover
    {p : ℂ} {r : ℝ} {a c : ℕ → ℂ} {A : Finset ℂ} {H : AddSubgroup ℂ} {h : H →+ ℤ}
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hinj : Function.Injective (fun i ↦ (a i, c i)))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r) (hcover : ∀ i, ∃ b ∈ A, a i - b ∈ H) :
    ∃ f : ℂ →+ ℝ, ¬ Tendsto (fun m : ℕ ↦ f (a m - a 0) / (m : ℝ)) atTop (𝓝 0) := by
  classical
  choose b hb hbH using hcover
  let z (i : ℕ) : H := ⟨a i - b i, hbH i⟩
  let u (i : ℕ) := h (z i)
  let label (i : ℕ) : ↥A × CosetWalk.DiskCenter := (⟨b i, hb i⟩, ⟨c i, hcenter i⟩)
  -- Compare with a fixed vertex of the same height and labels to get a bounded kernel offset.
  let state (i : ℕ) := (u i, label i)
  choose first hfirst using fun t : range state ↦ t.2
  let j (i : ℕ) := first ⟨state i, mem_range_self i⟩
  have hj (i : ℕ) : state (j i) = state i := hfirst _
  let δ (i : ℕ) := z i - z (j i)
  have hδ (i : ℕ) : (δ i : ℂ) = a i - a (j i) := by
    have hb' : b (j i) = b i := congrArg (fun t ↦ (t.2.1 : ℂ)) (hj i)
    simp only [δ, AddSubgroup.coe_sub, z, hb']
    abel
  let K : Set H := {z | |h z| ≤ 0 ∧ ‖(z : ℂ)‖ ≤ 2 * r}
  let : Finite K := (hproper 0 (2 * r)).to_subtype
  have hK (i : ℕ) : δ i ∈ K := by
    have hu : u (j i) = u i := congrArg Prod.fst (hj i)
    refine ⟨by simp [δ, show h (z (j i)) = h (z i) from hu], ?_⟩
    rw [hδ, ← dist_eq_norm]
    exact (dist_triangle_left _ _ p).trans (by linarith only [hactive i, hactive (j i)])
  let v (i : ℕ) : (↥A × CosetWalk.DiskCenter) × K := (label i, ⟨δ i, hK i⟩)
  have hv : Function.Injective (fun i ↦ (u i, v i)) := by
    intro i m he
    have hu : u i = u m := congrArg Prod.fst he
    have hlabel : label i = label m := congrArg (fun t ↦ t.2.1) he
    have hJ : j i = j m := congrArg first (Subtype.ext (Prod.ext hu hlabel))
    have hd : (δ i : ℂ) = δ m := congrArg (fun t ↦ ((t.2.2 : H) : ℂ)) he
    rw [hδ, hδ, hJ, sub_left_inj] at hd
    exact hinj (Prod.ext hd (congrArg (fun t ↦ (t.2 : ℂ)) hlabel))
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    H.subtype Subtype.val_injective ((Int.castAddHom ℝ).comp h)
  refine ⟨f, fun hlim ↦ not_tendsto_intCast_div_of_injective hv ?_⟩
  let g (b : A) := f (a 0) - f b
  obtain ⟨L, hL⟩ := (finite_range g).bddBelow
  obtain ⟨U, hU⟩ := (finite_range g).bddAbove
  have hg : Tendsto (fun i : ℕ ↦ g ⟨b i, hb i⟩ / (i : ℝ)) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall fun i ↦ hL (mem_range_self (f := g) ⟨b i, hb i⟩))
      (Eventually.of_forall fun i ↦ hU (mem_range_self (f := g) ⟨b i, hb i⟩))
      tendsto_natCast_atTop_atTop
  have hu (i : ℕ) : (u i : ℝ) = f (a i - a 0) + g ⟨b i, hb i⟩ := by
    have he : f (a i - b i) = (u i : ℝ) := DFunLike.congr_fun hf (z i)
    rw [← he, map_sub, map_sub]
    dsimp [g]
    abel
  simpa only [hu, add_div, add_zero] using hlim.add hg

/-- Every radius above an attained critical radius admits a normalized injective switch
walk whose average displacement under an additive functional fails to tend to zero. -/
theorem exists_switch_walk_with_height_drift_of_criticalRadius_lt
    {n : ℕ} {r : ℝ} (hn : (infiniteRadii n).Nonempty) (hr : criticalRadius n < r) :
    ∃ (p : ℂ) (a c : ℕ → ℂ) (f : ℂ →+ ℝ),
      a 0 = c 0 ∧ Function.Injective (fun i ↦ (a i, c i)) ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      (∀ i, c (i + 1) ≠ c i) ∧
      ¬ Tendsto (fun m : ℕ ↦ f (a m - a 0) / (m : ℝ)) atTop (𝓝 0) := by
  obtain ⟨p, a, c, _, _, _, hproper, hzero, hinj, _, hcenter, hactive, hstep, hswitch, hcover⟩ :=
    exists_infinite_switch_walk_with_finite_coset_cover_of_criticalRadius_lt hn hr
  obtain ⟨f, hf⟩ := exists_not_tendsto_average_displacement_of_finite_coset_cover
    hproper hinj hcenter hactive hcover
  exact ⟨p, a, c, f, hzero, hinj, hcenter, hactive, hstep, hswitch, hf⟩

end TDCSG.CriticalRadius
