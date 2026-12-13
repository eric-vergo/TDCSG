/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.BridgeAlgebra
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Finite holonomy and integral dependence

For a family of loops closed under reversal and concatenation the common
domain of continuation is stable under every return. A germ in this domain
has finite orbit iff it is integral over the fixed subalgebra. Its minimal
polynomial then splits into distinct linear factors indexed by that orbit.
-/

@[expose] public section

open Filter Set Topology Polynomial

namespace TDCSG.Continuation.AnalyticPath

noncomputable section

/-- Based loops with the operations needed to act on a common domain of germs. -/
structure LoopFamily (x : ℂ) where
  loops : Set (Path x x)
  refl : Path.refl x ∈ loops
  symm : ∀ {γ}, γ ∈ loops → γ.symm ∈ loops
  trans : ∀ {γ δ}, γ ∈ loops → δ ∈ loops → γ.trans δ ∈ loops

namespace LoopFamily

variable {x : ℂ} (Γ : LoopFamily x)

/-- All loops based at a point of a prescribed set and staying in that set. -/
def within (U : Set ℂ) (hx : x ∈ U) : LoopFamily x where
  loops := {γ | ∀ t, γ t ∈ U}
  refl _ := hx
  symm hγ _ := hγ _
  trans hγ hδ t := by
    rw [Path.trans_apply]
    split
    · exact hγ _
    · exact hδ _

/-- The intersection of the domains of all the chosen loops. -/
def common : Subalgebra ℂ (Germ (𝓝 x) ℂ) where
  carrier := {a | ∀ γ ∈ Γ.loops, a ∈ domain γ}
  mul_mem' ha hb γ hγ := (domain γ).mul_mem (ha γ hγ) (hb γ hγ)
  add_mem' ha hb γ hγ := (domain γ).add_mem (ha γ hγ) (hb γ hγ)
  algebraMap_mem' r γ _ := (domain γ).algebraMap_mem r
  zero_mem' γ _ := (domain γ).zero_mem
  one_mem' γ _ := (domain γ).one_mem

theorem mem_common {a : Germ (𝓝 x) ℂ} :
    a ∈ Γ.common ↔ ∀ γ ∈ Γ.loops, ∃ b, Lift γ a b := Iff.rfl

theorem exists_rep (a : Γ.common) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ (f : Germ (𝓝 x) ℂ) = a.val := by
  obtain ⟨_, f, _, hf, _, he, _⟩ := (Γ.mem_common.mp a.property) _ Γ.refl
  exact ⟨f, hf, he⟩

/-- The ambient ring of all germs has zero divisors. Analyticity rules them out here. -/
instance : IsDomain Γ.common := by
  have : NoZeroDivisors Γ.common := by
    constructor
    intro a b hab
    obtain ⟨f, hf, he⟩ := Γ.exists_rep a
    obtain ⟨g, hg, he'⟩ := Γ.exists_rep b
    have h : (f * g : ℂ → ℂ) =ᶠ[𝓝 x] 0 := by
      apply Germ.coe_eq.mp
      rw [Germ.coe_mul, Germ.coe_zero, he, he']
      exact congrArg Subtype.val hab
    have hz : ∀ᶠ z in 𝓝[≠] x, f z = 0 ∨ g z = 0 :=
      (h.filter_mono nhdsWithin_le_nhds).mono fun _ e ↦ mul_eq_zero.mp e
    rcases frequently_or_distrib.mp hz.frequently with h₁ | h₂
    · left
      apply Subtype.ext
      rw [← he]
      exact Germ.coe_eq.mpr ((hf.frequently_eq_iff_eventually_eq analyticAt_const).mp h₁)
    · right
      apply Subtype.ext
      rw [← he']
      exact Germ.coe_eq.mpr ((hg.frequently_eq_iff_eventually_eq analyticAt_const).mp h₂)
  exact NoZeroDivisors.to_isDomain _

/-- The endpoint belongs to the common domain by closure under concatenation. -/
def endGerm (γ : Γ.loops) (a : Γ.common) : Γ.common :=
  ⟨(continuation γ.val ⟨a.val, a.property _ γ.property⟩).val, fun δ hδ ↦ by
    obtain ⟨_, h⟩ := mem_domain_trans.mp (a.property _ (Γ.trans γ.property hδ))
    exact h⟩

theorem lift_endGerm (γ : Γ.loops) (a : Γ.common) :
    Lift γ.val a.val (Γ.endGerm γ a).val :=
  lift_endpoint _ ⟨a.val, a.property _ γ.property⟩

/-- A loop acts by a complex algebra automorphism on the common domain. -/
def transport (γ : Γ.loops) : Γ.common ≃ₐ[ℂ] Γ.common where
  toFun := Γ.endGerm γ
  invFun := Γ.endGerm ⟨_, Γ.symm γ.property⟩
  left_inv a := Subtype.ext ((Γ.lift_endGerm _ _).unique (Γ.lift_endGerm γ a).symm)
  right_inv a := Subtype.ext ((Γ.lift_endGerm γ _).unique
    (by simpa using (Γ.lift_endGerm ⟨_, Γ.symm γ.property⟩ a).symm))
  map_add' a b := Subtype.ext ((Γ.lift_endGerm γ _).unique
    ((Γ.lift_endGerm γ a).add (Γ.lift_endGerm γ b)))
  map_mul' a b := Subtype.ext ((Γ.lift_endGerm γ _).unique
    ((Γ.lift_endGerm γ a).mul (Γ.lift_endGerm γ b)))
  commutes' r := Subtype.ext ((Γ.lift_endGerm γ _).unique (constant γ.val r))

theorem lift_transport (γ : Γ.loops) (a : Γ.common) :
    Lift γ.val a.val (Γ.transport γ a).val := Γ.lift_endGerm γ a

/-- Distinct returns are counted as germs, regardless of the paths producing them. -/
def orbit (a : Γ.common) : Set Γ.common := range fun γ ↦ Γ.transport γ a

theorem mem_orbit (a b : Γ.common) :
    b ∈ Γ.orbit a ↔ ∃ γ ∈ Γ.loops, Lift γ a.val b.val := by
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨_, γ.property, Γ.lift_transport γ a⟩
  · rintro ⟨γ, hγ, h⟩
    exact ⟨⟨γ, hγ⟩, Subtype.ext ((Γ.lift_transport _ _).unique h)⟩

theorem self_mem_orbit (a : Γ.common) : a ∈ Γ.orbit a := by
  obtain ⟨f, hf, he⟩ := Γ.exists_rep a
  rw [Γ.mem_orbit, ← he]
  exact ⟨_, Γ.refl, f, f, hf, hf, rfl, rfl, Path.refl _, fun _ ↦ rfl⟩

theorem transport_mem_orbit (γ : Γ.loops) (a b : Γ.common) :
    Γ.transport γ b ∈ Γ.orbit a ↔ b ∈ Γ.orbit a := by
  rw [Γ.mem_orbit, Γ.mem_orbit]
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨_, Γ.trans hδ (Γ.symm γ.property), h.trans (Γ.lift_transport γ b).symm⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨_, Γ.trans hδ γ.property, h.trans (Γ.lift_transport γ b)⟩

/-- Germs fixed by continuation on every loop of the family. -/
def fixed : Subalgebra ℂ Γ.common where
  carrier := {a | ∀ γ, Γ.transport γ a = a}
  mul_mem' ha hb γ := by rw [map_mul, ha γ, hb γ]
  add_mem' ha hb γ := by rw [map_add, ha γ, hb γ]
  algebraMap_mem' r γ := (Γ.transport γ).commutes r
  zero_mem' γ := map_zero _
  one_mem' γ := map_one _

/-- In particular the fixed algebra contains every entire germ, including the coordinate. -/
theorem entire_mem_fixed {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) :
    (⟨f, fun γ _ ↦ ⟨_, entire γ hf⟩⟩ : Γ.common) ∈ Γ.fixed :=
  fun γ ↦ Subtype.ext ((Γ.lift_transport γ _).unique (entire γ.val hf))

variable (a : Γ.common)

/-- A relation with invariant coefficients annihilates every return. -/
theorem orbit_subset_roots {p : Γ.fixed[X]} (hp : p ≠ 0) (ha : aeval a p = 0) :
    Γ.orbit a ⊆ {b | b ∈ (p.map (algebraMap Γ.fixed Γ.common)).roots} := by
  let i := algebraMap Γ.fixed Γ.common
  have hi : Function.Injective i := Subtype.val_injective
  have hne : p.map i ≠ 0 :=
    fun h ↦ hp (Polynomial.map_injective i hi (h.trans (Polynomial.map_zero i).symm))
  rintro _ ⟨γ, rfl⟩
  let T := (Γ.transport γ).toRingEquiv.toRingHom
  have he : T.comp i = i := RingHom.ext fun r ↦ r.property γ
  apply (mem_roots hne).mpr
  change eval (T a) (p.map i) = 0
  rw [eval_map, ← he, ← hom_eval₂]
  exact (congrArg T ha).trans (map_zero T)

/-- This bound applies also to nonmonic relations. -/
theorem finite_and_ncard_le {p : Γ.fixed[X]} (hp : p ≠ 0) (ha : aeval a p = 0) :
    (Γ.orbit a).Finite ∧ (Γ.orbit a).ncard ≤ p.natDegree := by
  classical
  let i := algebraMap Γ.fixed Γ.common
  have hi : Function.Injective i := Subtype.val_injective
  have hs : Γ.orbit a ⊆ ↑(p.map i).roots.toFinset :=
    fun _ hb ↦ Multiset.mem_toFinset.mpr (Γ.orbit_subset_roots a hp ha hb)
  refine ⟨(Finset.finite_toSet _).subset hs, (ncard_le_ncard hs).trans ?_⟩
  rw [ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (natDegree_map_eq_of_injective hi p).le)

private theorem invariant_prod (h : (Γ.orbit a).Finite) (γ : Γ.loops) :
    (∏ b ∈ h.toFinset, (X - C b)).map (Γ.transport γ).toRingEquiv.toRingHom =
      ∏ b ∈ h.toFinset, (X - C b) := by
  rw [Polynomial.map_prod]
  refine Finset.prod_equiv (Γ.transport γ).toEquiv ?_ ?_
  · intro b
    rw [Finite.mem_toFinset, Finite.mem_toFinset]
    exact (Γ.transport_mem_orbit γ a b).symm
  · intro b _
    rw [Polynomial.map_sub, map_X, map_C]
    rfl

private theorem orbit_relation (h : (Γ.orbit a).Finite) :
    ∃ p : Γ.fixed[X], p.Monic ∧ aeval a p = 0 ∧ p.natDegree = (Γ.orbit a).ncard ∧
      p.map (algebraMap Γ.fixed Γ.common) = ∏ b ∈ h.toFinset, (X - C b) := by
  let P := ∏ b ∈ h.toFinset, (X - C b)
  have hm : P.Monic := monic_prod_X_sub_C id _
  have hl : P ∈ lifts (algebraMap Γ.fixed Γ.common) := by
    refine (lifts_iff_coeff_lifts _).mpr fun n ↦ ⟨⟨P.coeff n, fun γ ↦ ?_⟩, rfl⟩
    exact (coeff_map (p := P) (Γ.transport γ).toRingEquiv.toRingHom n).symm.trans
      (congrArg (fun q : Γ.common[X] ↦ q.coeff n) (Γ.invariant_prod a h γ))
  obtain ⟨p, he, hd, hp⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨p, hp, ?_, hd.trans ?_, he⟩
  · rw [aeval_def, ← eval_map, he, ← IsRoot.def, ← mem_roots hm.ne_zero]
    unfold P
    rw [roots_prod_X_sub_C]
    exact h.mem_toFinset.mpr (Γ.self_mem_orbit a)
  · unfold P
    rw [natDegree_prod_of_monic _ _ (fun b _ ↦ monic_X_sub_C b), ncard_eq_toFinset_card _ h]
    simp

theorem finite_iff_relation :
    (Γ.orbit a).Finite ↔ ∃ p : Γ.fixed[X], p ≠ 0 ∧ aeval a p = 0 := by
  constructor
  · intro h
    obtain ⟨p, hp, ha, _⟩ := Γ.orbit_relation a h
    exact ⟨p, hp.ne_zero, ha⟩
  · rintro ⟨p, hp, ha⟩
    exact (Γ.finite_and_ncard_le a hp ha).1

theorem finite_iff_isIntegral :
    (Γ.orbit a).Finite ↔ IsIntegral Γ.fixed a := by
  constructor
  · intro h
    obtain ⟨p, hp, ha, _⟩ := Γ.orbit_relation a h
    exact ⟨p, hp, ha⟩
  · rintro ⟨p, hp, ha⟩
    exact (Γ.finite_and_ncard_le a hp.ne_zero ha).1

/-- The factors correspond to whole germs even when their marked values coincide. -/
theorem map_minpoly (h : (Γ.orbit a).Finite) :
    (minpoly Γ.fixed a).map (algebraMap Γ.fixed Γ.common) =
      ∏ b ∈ h.toFinset, (X - C b) := by
  obtain ⟨p, hp, ha, hd, he⟩ := Γ.orbit_relation a h
  have heq : p = minpoly Γ.fixed a := by
    refine minpoly.unique' Γ.fixed a hp ha ?_
    intro q hq
    refine or_iff_not_imp_left.mpr fun hn hz ↦ ?_
    exact (natDegree_lt_natDegree hn hq).not_ge
      (hd.le.trans (Γ.finite_and_ncard_le a hn hz).2)
  rw [← heq, he]

theorem least_degree (h : (Γ.orbit a).Finite) :
    IsLeast {n | ∃ p : Γ.fixed[X], p ≠ 0 ∧ aeval a p = 0 ∧ p.natDegree = n}
      (Γ.orbit a).ncard := by
  obtain ⟨p, hp, ha, hd, _⟩ := Γ.orbit_relation a h
  refine ⟨⟨p, hp.ne_zero, ha, hd⟩, ?_⟩
  rintro _ ⟨q, hq, hz, rfl⟩
  exact (Γ.finite_and_ncard_le a hq hz).2

/-- The orbit polynomial generates all relations over the fixed algebra.
For infinite orbits the minimal polynomial is zero and the evaluation map is injective. -/
theorem aeval_eq_zero_iff_dvd (p : Γ.fixed[X]) :
    aeval a p = 0 ↔ minpoly Γ.fixed a ∣ p := by
  constructor
  · intro hp
    by_cases h : p = 0
    · rw [h]
      exact dvd_zero _
    have hf := (Γ.finite_and_ncard_le a h hp).1
    let i := algebraMap Γ.fixed Γ.common
    have hi : Function.Injective i := Subtype.val_injective
    have hne : p.map i ≠ 0 :=
      fun he ↦ h (Polynomial.map_injective i hi (he.trans (Polynomial.map_zero i).symm))
    rw [← map_dvd_map i hi (minpoly.monic ((Γ.finite_iff_isIntegral a).mp hf))]
    rw [show i = algebraMap Γ.fixed Γ.common from rfl, Γ.map_minpoly a hf]
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hne hf.toFinset.val).mpr
    apply (Multiset.le_iff_subset hf.toFinset.nodup).mpr
    exact fun _ hb ↦ Γ.orbit_subset_roots a h hp (hf.mem_toFinset.mp hb)
  · rintro ⟨q, rfl⟩
    rw [map_mul, minpoly.aeval Γ.fixed a, zero_mul]

end LoopFamily

end

end TDCSG.Continuation.AnalyticPath
