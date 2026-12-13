/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.PreferredSwitch
public import TDCSG.CriticalRadius.SyncGenerators
public import TDCSG.CriticalRadius.UniformSync
import TDCSG.CriticalRadius.SyncPatch
import TDCSG.ForMathlib.LagDisplacements

/-!
# Paths realizing synchronized translations

A bounded-lag jump near the start of a short block is reached along the ray. Reversing
the translated short block then ends at the translated start. The relative positions of
all vertices lie in a finite set, so these paths persist at limit points of the starts.
-/

public section

open Complex Filter Metric Relation Set
open scoped Pointwise Topology

namespace TDCSG.CriticalRadius

variable {n M N : ℕ} {r ε : ℝ} {p : ℂ} {a c : ℕ → ℂ}

private def shortDisplacements (a : ℕ → ℂ) (L : ℕ) : Set ℂ :=
  ⋃ k ∈ Iic L, lagDisplacements a k

private theorem IsSwitchRay.finite_shortDisplacements (h : IsSwitchRay n r p a c)
    (hn : n ≠ 0) (L : ℕ) : (shortDisplacements a L).Finite :=
  (finite_Iic L).biUnion fun k _ ↦
    finite_lagDisplacements (finite_range_switch_displacement hn h.center h.step) k

private theorem sub_mem_shortDisplacements {i j L : ℕ} (hij : i ≤ j) (hj : j ≤ i + L) :
    a j - a i ∈ shortDisplacements a L := by
  refine mem_iUnion₂.mpr ⟨j - i, by change j - i ≤ L; omega, ?_⟩
  use i
  simp only [Nat.add_sub_of_le hij]

private theorem IsSwitchRay.exists_labelled_activity_patch (h : IsSwitchRay n r p a c)
    (hn : n ≠ 0) (hr : IsRecurrentSwitchRay a c) {U D : Set ℂ} (hU : IsOpen U)
    (hne : (U ∩ closure (a '' {i | c i = c 0})).Nonempty) (hD : D.Finite) :
    ∃ x ∈ U ∩ closure (a '' {i | c i = c 0}), ∃ δ > 0,
      ∀ v w : ℂ, dist v x < δ → dist w x < δ →
        ∀ d ∈ D, dist p (v + d) ≤ r → dist p (w + d) < r := by
  let B := ⋃ d ∈ D, range a ∩ sphere (p - d) r
  have hB : B.Finite := hD.biUnion fun d _ ↦ h.finite_centres_on_sphere hn _
  have hindices : {i | a i ∈ B ∧ c i = c 0}.Finite :=
    Set.Finite.of_injOn (f := a) (fun _ hi ↦ hi.1)
      (fun _ hi _ hj he ↦ h.injective (Prod.ext he (hi.2.trans hj.2.symm))) hB
  obtain ⟨T, hT⟩ := hindices.bddAbove
  obtain ⟨x, hxU, hxK⟩ := hne
  obtain ⟨_, htU, t, ⟨ht, htc⟩, rfl⟩ :=
    mem_closure_iff.mp (h.label_closure_subset_tail hn hr (T + 1) hxK) U hU hxU
  refine ⟨a t, ⟨htU, subset_closure ⟨t, htc, rfl⟩⟩, exists_activity_neighbourhood hD ?_⟩
  intro d hd he
  have htB : a t ∈ B := by
    refine mem_iUnion₂.mpr ⟨d, hd, mem_range_self t, ?_⟩
    rwa [mem_sphere, dist_comm, ← dist_add_right _ _ d, sub_add_cancel]
  exact (Nat.not_succ_le_self T) (ht.trans (hT ⟨htB, htc⟩))

private theorem IsSwitchRay.reaches_of_translated_interval (h : IsSwitchRay n r p a c)
    {S : Set ℂ} {v : ℂ} {i j : ℕ}
    (hallowed : ∀ k ∈ Icc (min i j) (max i j), a k + v ∈ S ∧ dist p (a k + v) ≤ r) :
    ReflTransGen (SwitchWalk.restrictedAdj n r p S) (a i + v, c i) (a j + v, c j) := by
  have forward {i j : ℕ} (hij : i ≤ j)
      (hv : ∀ k ∈ Icc i j, a k + v ∈ S ∧ dist p (a k + v) ≤ r) :
      ReflTransGen (SwitchWalk.restrictedAdj n r p S) (a i + v, c i) (a j + v, c j) := by
    induction j, hij using Nat.le_induction with
    | base => exact .refl
    | succ j hij ih =>
        have h₁ := hv j ⟨hij, j.le_succ⟩
        have h₂ := hv (j + 1) ⟨hij.trans j.le_succ, le_rfl⟩
        refine (ih fun k hk ↦ hv k ⟨hk.1, hk.2.trans j.le_succ⟩).tail
          ⟨⟨h₁.1, h₁.2, h.center _⟩, ⟨h₂.1, h₂.2, h.center _⟩, ?_⟩
        simpa only [Prod.fst, Prod.snd, add_sub_add_right_eq_sub] using h.step j
  rcases le_total i j with hij | hji
  · exact forward hij (by simpa only [min_eq_left hij, max_eq_right hij] using hallowed)
  · let : Std.Symm (SwitchWalk.restrictedAdj n r p S) :=
      ⟨fun u w ⟨hu, hw, k, hk⟩ ↦ ⟨hw, hu, k, by
        simp only [← neg_sub w.1 u.1, ← neg_sub w.2 u.2, mul_neg, hk]⟩⟩
    exact symm (forward hji (by simpa only [min_eq_right hji, max_eq_left hji] using hallowed))

private theorem eventually_active_of_finite {F : Set ℂ} (hF : F.Finite) (y : ℂ) :
    ∀ᶠ v in 𝓝 y, ∀ d ∈ F, dist p (v + d) ≤ r → dist p (y + d) ≤ r := by
  refine hF.eventually_all.mpr fun d _ ↦ ?_
  by_cases hy : dist p (y + d) ≤ r
  · exact Filter.Eventually.of_forall fun _ _ ↦ hy
  · have hc : Continuous (fun v : ℂ ↦ dist p (v + d)) := by fun_prop
    have hev : ∀ᶠ v in 𝓝 y, r < dist p (v + d) :=
      (isOpen_lt continuous_const hc).mem_nhds (lt_of_not_ge hy)
    exact hev.mono fun _ hv hle ↦ (hv.not_ge hle).elim

/-- Every open set meeting the labelled closure contains a point near which sufficiently
small block translations are realized by switch paths. For each translation, a single
finite set of displacements from the starting point suffices in this neighbourhood. -/
theorem IsSwitchRay.exists_sync_lift_patch (hn : n ≠ 0) (h : IsSwitchRay n r p a c)
    (hr : IsRecurrentSwitchRay a c) (hs : UniformRaySyncAt a c ε M N) (hε : 0 < ε)
    {U : Set ℂ} (hU : IsOpen U) (hne : (U ∩ closure (a '' {i | c i = c 0})).Nonempty) :
    ∃ x ∈ U ∩ closure (a '' {i | c i = c 0}), ∃ η > 0,
      ∀ z : ℂ, ‖z‖ < η → IsSwitchBlockTranslation a c (M + 1) z →
        ∃ F : Set ℂ, F.Finite ∧ ∀ y ∈ closure (a '' {i | c i = c 0}), dist y x < η →
          ReflTransGen (SwitchWalk.restrictedAdj n r p ((fun d ↦ y + d) '' F))
            (y, c 0) (y + z, c 0) := by
  have hshort := h.finite_shortDisplacements hn M
  obtain ⟨x, hx, δ, hδ, htest⟩ := h.exists_labelled_activity_patch hn hr hU hne hshort
  refine ⟨x, hx, min ε (δ / 2), lt_min hε (half_pos hδ), fun z hz hzblock ↦ ?_⟩
  obtain ⟨i, j, hblock⟩ := hzblock
  obtain ⟨B, T, hlag⟩ := h.exists_nearby_bounded_sync_lag hn hr hs
    (hz.trans_le (min_le_left _ _)) (fun k hk ↦ hblock k (hk.trans (Nat.le_succ _)))
  let D := shortDisplacements a (B + M)
  let F := (D ∪ -D) ∪ (fun d ↦ d + z) '' shortDisplacements a M
  have hD := h.finite_shortDisplacements hn (B + M)
  have hF : F.Finite := (hD.union hD.neg).union (hshort.image _)
  refine ⟨F, hF, fun y hy hyx ↦ ?_⟩
  obtain ⟨κ, hκ, hactive⟩ := Metric.eventually_nhds_iff.mp
    (eventually_active_of_finite (p := p) (r := r) hF y)
  obtain ⟨_, ⟨htx, hty⟩, t, ⟨ht, hct⟩, rfl⟩ := mem_closure_iff.mp
    (h.label_closure_subset_tail hn hr T hy) (ball x (δ / 2) ∩ ball y κ)
    (isOpen_ball.inter isOpen_ball)
    ⟨hyx.trans_le (min_le_right _ _), mem_ball_self hκ⟩
  obtain ⟨u, ⟨htu, hut⟩, w, hwu, huw, hwc, hwa⟩ := hlag t ht
  have htx' : dist (a t) x < δ := htx.trans (half_lt_self hδ)
  have hshift : dist (a t + z) x < δ := by
    have htri := dist_triangle (a t + z) (a t) x
    rw [show dist (a t + z) (a t) = ‖z‖ by rw [dist_eq_norm, add_sub_cancel_left]] at htri
    linarith only [htri, mem_ball.mp htx, hz.trans_le (min_le_right ε (δ / 2))]
  -- All vertices of the original interval remain active when their start is moved to y.
  let v := y - a t
  have hfirst (k : ℕ) (hk : k ∈ Icc (min t w) (max t w)) :
      a k + v ∈ (fun d ↦ y + d) '' F ∧ dist p (a k + v) ≤ r := by
    have hd : a k - a t ∈ F := by
      apply Or.inl
      rcases le_total t k with htk | hkt
      · exact Or.inl (sub_mem_shortDisplacements htk (by have := hk.2; omega))
      · right
        rw [← neg_sub (a t) (a k)]
        exact Set.neg_mem_neg.mpr (sub_mem_shortDisplacements hkt (by have := hk.1; omega))
    rw [show a k + v = y + (a k - a t) by dsimp [v]; abel]
    refine ⟨mem_image_of_mem _ hd, hactive hty _ hd ?_⟩
    rw [add_sub_cancel]
    exact h.active k
  -- The circle tests first allow the short interval to move by z.
  have hsecond (k : ℕ) (hk : k ∈ Icc (min u t) (max u t)) :
      a k + (v + z) ∈ (fun d ↦ y + d) '' F ∧ dist p (a k + (v + z)) ≤ r := by
    rw [min_eq_right htu, max_eq_left htu] at hk
    have hd := sub_mem_shortDisplacements (a := a) hk.1 (hk.2.trans hut)
    have hdF : a k - a t + z ∈ F := Or.inr (mem_image_of_mem _ hd)
    have ha : dist p (a t + (a k - a t)) ≤ r := by
      rw [add_sub_cancel]
      exact h.active k
    have ha' := htest _ _ htx' hshift _ hd ha
    rw [show a k + (v + z) = y + (a k - a t + z) by dsimp [v]; abel]
    refine ⟨mem_image_of_mem _ hdF, hactive hty _ hdF ?_⟩
    rw [show a t + (a k - a t + z) = a t + z + (a k - a t) by abel]
    exact ha'.le
  have hjoin : a w + v = a u + (v + z) := by linear_combination hwa
  have hpath := h.reaches_of_translated_interval hfirst
  have hreturn := h.reaches_of_translated_interval hsecond
  rw [show a t + v = y by dsimp [v]; abel, hct, hjoin, hwc] at hpath
  rw [show a t + (v + z) = y + z by dsimp [v]; abel, hct] at hreturn
  exact hpath.trans hreturn

end TDCSG.CriticalRadius
