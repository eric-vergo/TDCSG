/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalShape
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Set.Nat
import TDCSG.CriticalRadius.IntervalAnchors
import TDCSG.CriticalRadius.SwitchWalk

/-!
# Bounded returns in interval graphs

In a system with an infinite component, choose a minimal set of labels supporting an
infinite component. Deleting one of those labels gives a uniform bound on the size of
components, forcing injective walks to return to that label with bounded gaps. Finite
activity tests produce an open interval of starting coordinates with this property.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalSystem

open Filter Relation Set Topology

variable {ι κ : Type*} (G : IntervalSystem ι κ)

/-- Keep the windows at the selected labels and give each other label an empty window at zero. -/
private def restrictLabels [DecidableEq ι] (A : Finset ι) : IntervalSystem ι κ where
  lo i := if i ∈ A then G.lo i else 1
  hi i := if i ∈ A then G.hi i else 0
  src := G.src
  dst := G.dst
  shift := G.shift

private theorem active_restrictLabels_iff [DecidableEq ι] {A : Finset ι} {v : ι × ℝ} :
    (G.restrictLabels A).Active 0 v ↔ v.1 ∈ A ∧ G.Active 0 v := by
  by_cases hv : v.1 ∈ A
  · simp [restrictLabels, Active, hv]
  · simp only [Active, restrictLabels, hv, ite_false, add_zero, sub_zero, false_and, iff_false]
    exact fun h ↦ (not_le_of_gt zero_lt_one) (h.1.trans h.2)

/-- The restricted graph keeps precisely the steps between retained labels. -/
private theorem step_restrictLabels_iff [DecidableEq ι] (A : Finset ι) {u v : ι × ℝ} :
    (G.restrictLabels A).Step ((G.restrictLabels A).edges 0) u v ↔
      G.Step (G.edges 0) u v ∧ u.1 ∈ A ∧ v.1 ∈ A := by
  let H := G.restrictLabels A
  constructor
  · intro h
    obtain ⟨hu, hv⟩ := h.mem_of_edgesOn
    have hu' := (G.active_restrictLabels_iff).1 hu
    have hv' := (G.active_restrictLabels_iff).1 hv
    obtain ⟨p, _, hp⟩ := h
    have hstep : G.Step univ u v := ⟨p, mem_univ _, hp⟩
    exact ⟨hstep.to_edgesOn hu'.2 hv'.2, hu'.1, hv'.1⟩
  · rintro ⟨h, hu, hv⟩
    obtain ⟨hu', hv'⟩ := h.mem_of_edgesOn
    obtain ⟨p, _, hp⟩ := h
    have hstep : H.Step univ u v := ⟨p, mem_univ _, hp⟩
    exact hstep.to_edgesOn ((G.active_restrictLabels_iff).2 ⟨hu, hu'⟩)
      ((G.active_restrictLabels_iff).2 ⟨hv, hv'⟩)

/-- Away from both endpoint tests, moving the root a little preserves activity at a fixed
label and offset. -/
private theorem eventually_active_iff (p : ι × ℝ) {x : ℝ}
    (hlo : x ≠ G.lo p.1 - p.2) (hhi : x ≠ G.hi p.1 - p.2) :
    ∀ᶠ y in 𝓝 x, G.Active 0 (move y p) ↔ G.Active 0 (move x p) := by
  have hlo' : ∀ᶠ y in 𝓝 x, G.lo p.1 - p.2 ≤ y ↔ G.lo p.1 - p.2 ≤ x := by
    rcases lt_or_gt_of_ne hlo with h | h
    · exact (eventually_lt_nhds h).mono fun _ hy ↦ iff_of_false hy.not_ge h.not_ge
    · exact (eventually_gt_nhds h).mono fun _ hy ↦ iff_of_true hy.le h.le
  have hhi' : ∀ᶠ y in 𝓝 x, y ≤ G.hi p.1 - p.2 ↔ x ≤ G.hi p.1 - p.2 := by
    rcases lt_or_gt_of_ne hhi with h | h
    · exact (eventually_lt_nhds h).mono fun _ hy ↦ iff_of_true hy.le h.le
    · exact (eventually_gt_nhds h).mono fun _ hy ↦ iff_of_false hy.not_ge h.not_ge
  have hactive (y : ℝ) :
      G.Active 0 (move y p) ↔ G.lo p.1 - p.2 ≤ y ∧ y ≤ G.hi p.1 - p.2 := by
    simp [Active, move, le_sub_iff_add_le, add_comm y p.2]
  exact (hlo'.and hhi').mono fun y hy ↦ by
    simpa only [hactive] using and_congr hy.1 hy.2

/-- If an interval system with algebraic shifts has an infinite component at zero, there is
an open interval of roots on one label, each admitting an infinite injective walk that visits
that label with uniformly bounded gaps. -/
theorem exists_interval_injective_walk_bounded_returns [Finite ι] [Finite κ]
    (ha : ∀ e, IsAlgebraic ℚ (G.shift e)) (hinf : ∃ v, (G.comp (G.edges 0) v).Infinite) :
    ∃ (i : ι) (B : ℕ) (a b : ℝ), a < b ∧
      ∀ x ∈ Ioo a b, ∃ f : ℕ → ι × ℝ, f 0 = (i, x) ∧ Function.Injective f ∧
        (∀ j, G.Step (G.edges 0) (f j) (f (j + 1))) ∧
        ∀ j, ∃ k ≤ B, (f (j + k)).1 = i := by
  classical
  let := Fintype.ofFinite ι
  let supportsInfinite : Set (Finset ι) := {A | ∃ v,
    ((G.restrictLabels A).comp ((G.restrictLabels A).edges 0) v).Infinite}
  have huniv : G.restrictLabels Finset.univ = G := by
    cases G
    simp [restrictLabels]
  have hfull : supportsInfinite.Nonempty :=
    ⟨Finset.univ, by simpa only [supportsInfinite, mem_ofPred_eq, huniv] using hinf⟩
  obtain ⟨A, ⟨u, hu⟩, hmin⟩ := exists_min_image supportsInfinite Finset.card (Set.toFinite _) hfull
  let H := G.restrictLabels A
  obtain ⟨f, hf₀, hfinj, hf⟩ := SwitchWalk.exists_injective_walk (fun _ ↦ finite_neighbors) hu
  let i := (f 0).1
  have hi : i ∈ A := ((G.step_restrictLabels_iff A).1 (hf 0)).2.1
  let J := G.restrictLabels (A.erase i)
  have hJfin (v : ι × ℝ) : (J.comp (J.edges 0) v).Finite := by
    by_contra hv
    exact (Finset.card_erase_lt_of_mem hi).not_ge (hmin _ ⟨v, hv⟩)
  obtain ⟨B, hB⟩ := J.exists_uniform_bound_finite_components 0
  -- A segment avoiding `i` lies in a single component of the system with `i` deleted.
  have hreturn {g : ℕ → ι × ℝ} (hginj : Function.Injective g)
      (hg : ∀ j, H.Step (H.edges 0) (g j) (g (j + 1))) (j : ℕ) :
      ∃ k ≤ B, (g (j + k)).1 = i := by
    by_contra hj
    have hnot (k : ℕ) (hk : k ≤ B) : (g (j + k)).1 ≠ i := fun h ↦ hj ⟨k, hk, h⟩
    have hreach (k : ℕ) (hk : k ≤ B) : g (j + k) ∈ J.comp (J.edges 0) (g j) := by
      induction k with
      | zero => exact mem_comp_self
      | succ k ih =>
        have hk' := (Nat.le_succ k).trans hk
        obtain ⟨hs, hv, hw⟩ := (G.step_restrictLabels_iff A).1 (hg (j + k))
        have hs' : J.Step (J.edges 0) (g (j + k)) (g (j + (k + 1))) :=
          (G.step_restrictLabels_iff _).2 ⟨hs, Finset.mem_erase.2 ⟨hnot k hk', hv⟩,
            Finset.mem_erase.2 ⟨hnot (k + 1) hk, hw⟩⟩
        exact ReflTransGen.tail (ih hk') hs'
    have hcard := ncard_le_ncard_of_injOn (s := Iic B) (fun k ↦ g (j + k))
      (fun k hk ↦ hreach k hk) (fun _ _ _ _ h ↦ Nat.add_left_cancel (hginj h)) (hJfin _)
    rw [ncard_Iic_nat] at hcard
    exact (Nat.not_succ_le_self B) (hcard.trans (hB _ (hJfin _)))
  obtain ⟨M, hM⟩ := H.exists_uniform_bound_finite_components 0
  obtain ⟨F, hF, _, _, _, hshape⟩ := H.exists_finite_shape_test ha i M
  let lower (p : ι × ℝ) := H.lo p.1 - p.2
  let upper (p : ι × ℝ) := H.hi p.1 - p.2
  let D := lower '' F ∪ upper '' F
  have hD : D.Finite := (hF.image lower).union (hF.image upper)
  -- Go beyond all visits to test endpoints at label `i`, then return to that label.
  obtain ⟨N, hN⟩ := ((hD.image (Prod.mk i)).preimage hfinj.injOn).bddAbove
  obtain ⟨k, _, hk⟩ := hreturn hfinj hf (N + 1)
  let x := (f (N + 1 + k)).2
  have hr : f (N + 1 + k) = (i, x) := Prod.ext hk rfl
  have hx : x ∉ D := by
    intro hx
    have hbad : N + 1 + k ∈ f ⁻¹' (Prod.mk i '' D) := ⟨x, hx, hr.symm⟩
    exact (Nat.not_succ_le_self N) ((Nat.le_add_right _ _).trans (hN hbad))
  have hmem (j : ℕ) : f j ∈ H.comp (H.edges 0) u := by
    induction j with
    | zero => simpa only [hf₀] using (mem_comp_self (G := H) (E := H.edges 0) (u := u))
    | succ j ih => exact ReflTransGen.tail ih (hf j)
  have hxinf : (H.comp (H.edges 0) (i, x)).Infinite := by
    rw [← hr, comp_eq_of_mem (hmem _)]
    exact hu
  have htest : ∀ᶠ y in 𝓝 x, ∀ p ∈ F, H.Active 0 (move y p) ↔ H.Active 0 (move x p) :=
    hF.eventually_all.2 fun p hp ↦ H.eventually_active_iff p
      (fun h ↦ hx (Or.inl ⟨p, hp, h.symm⟩)) (fun h ↦ hx (Or.inr ⟨p, hp, h.symm⟩))
  obtain ⟨a, b, hab, htest⟩ := htest.exists_Ioo_subset
  refine ⟨i, B, a, b, hab.1.trans hab.2, fun y hy ↦ ?_⟩
  have hyinf : (H.comp (H.edges 0) (i, y)).Infinite := by
    intro hfin
    have hsmall : H.Small 0 (i, y) M := ⟨hfin, hM _ hfin⟩
    have heq := hshape 0 y 0 x (htest hy) hsmall
    exact hxinf ((H.small_iff_of_shape_eq heq).1 hsmall).1
  obtain ⟨g, hg₀, hginj, hg⟩ := SwitchWalk.exists_injective_walk (fun _ ↦ finite_neighbors) hyinf
  exact ⟨g, hg₀, hginj, fun j ↦ ((G.step_restrictLabels_iff A).1 (hg j)).1, hreturn hginj hg⟩

end TDCSG.CriticalRadius.IntervalSystem
