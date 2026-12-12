/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Attainment
public import TDCSG.CriticalRadius.ThreeReflections

/-!
# Finiteness by first returns

A path that visits a gate can be cut at successive visits. If the first-return paths map to
paths at a larger height, and the paths outside the gate have finite reachable sets, finiteness
at a fixed positive cutoff implies finiteness at every positive height. This gives a lower
bound for the critical radius when each smaller three-disk region has positive height.
-/

@[expose] public section

open Metric Relation Set

namespace TDCSG

/-- A nonempty path between gate points with every interior vertex outside the gate. -/
def FirstReturnOn {α : Type*} (P W : Set α) (E : α → α → Prop) (x y : α) : Prop :=
  x ∈ P ∩ W ∧ y ∈ P ∩ W ∧
    (E x y ∨ ∃ u ∈ P \ W, ∃ v ∈ P \ W, E x u ∧ ReachOn (P \ W) E u v ∧ E v y)

/-- Enlarging the allowed set preserves reachability. -/
theorem ReachOn.mono {α : Type*} {S T : Set α} {E : α → α → Prop} {x y : α}
    (h : ReachOn S E x y) (hST : S ⊆ T) : ReachOn T E x y := by
  exact ReflTransGen.mono (fun _ _ hstep ↦ ⟨hST hstep.1, hST hstep.2.1, hstep.2.2⟩) _ _ h

/-- For a symmetric edge relation, vertices joined by a path have infinite reachable sets
simultaneously. -/
theorem ReachOn.infinite_iff {α : Type*} {P : Set α} {E : α → α → Prop} {x y : α}
    (h : ReachOn P E x y) (hE : Std.Symm E) :
    {z | ReachOn P E x z}.Infinite ↔ {z | ReachOn P E y z}.Infinite := by
  have : Std.Symm (fun x y ↦ x ∈ P ∧ y ∈ P ∧ E x y) :=
    ⟨fun _ _ hxy ↦ ⟨hxy.2.1, hxy.1, hE.symm _ _ hxy.2.2⟩⟩
  have hyx : ReachOn P E y x := ReflTransGen.stdSymm.symm _ _ h
  exact ⟨fun hx ↦ hx.mono fun _ hxz ↦ hyx.trans hxz, fun hy ↦ hy.mono fun _ hyz ↦ h.trans hyz⟩

/-- Lifting all first returns in infinite components of `P` lifts the endpoints of every
path in such a component that starts and ends at the gate. -/
theorem ReachOn.map_of_firstReturn {α β : Type*} {E : α → α → Prop} {F : β → β → Prop}
    {P W : Set α} {T : Set β} {f : α → β} {x y : α}
    (hxy : ReachOn P E x y) (hE : Std.Symm E) (hx : x ∈ P ∩ W) (hy : y ∈ W)
    (hinf : {z | ReachOn P E x z}.Infinite)
    (hreturn : ∀ ⦃u v⦄, FirstReturnOn P W E u v →
      {z | ReachOn P E u z}.Infinite → ReachOn T F (f u) (f v)) : ReachOn T F (f x) (f y) := by
  classical
  have hlift {v : α} (hxv : ReachOn P E x v) :
      (v ∈ W ∧ ReachOn T F (f x) (f v)) ∨
        ∃ g ∈ P ∩ W, {z | ReachOn P E g z}.Infinite ∧ ReachOn T F (f x) (f g) ∧
          ∃ u ∈ P \ W, E g u ∧ ReachOn (P \ W) E u v := by
    induction hxv with
    | refl => exact .inl ⟨hx.2, .refl⟩
    | @tail v w hxv hstep ih =>
      obtain ⟨hv, hw, hvw⟩ := hstep
      by_cases hwW : w ∈ W
      · refine .inl ⟨hwW, ?_⟩
        rcases ih with ⟨hvW, hmap⟩ | ⟨g, hg, hgi, hmap, u, hu, hgu, huv⟩
        · exact hmap.trans (hreturn ⟨⟨hv, hvW⟩, ⟨hw, hwW⟩, .inl hvw⟩
            ((ReachOn.infinite_iff hxv hE).mp hinf))
        · exact hmap.trans
            (hreturn ⟨hg, ⟨hw, hwW⟩, .inr ⟨u, hu, v, huv.mem hu, hgu, huv, hvw⟩⟩ hgi)
      · have hw' : w ∈ P \ W := ⟨hw, hwW⟩
        rcases ih with ⟨hvW, hmap⟩ | ⟨g, hg, hgi, hmap, u, hu, hgu, huv⟩
        · exact .inr ⟨v, ⟨hv, hvW⟩, (ReachOn.infinite_iff hxv hE).mp hinf, hmap,
            w, hw', hvw, .refl⟩
        · exact .inr ⟨g, hg, hgi, hmap, u, hu, hgu, huv.tail ⟨huv.mem hu, hw', hvw⟩⟩
  rcases hlift hxy with ⟨_, hmap⟩ | ⟨_, _, _, _, u, hu, _, huy⟩
  · exact hmap
  · exact ((huy.mem hu).2 hy).elim

/-- If gate hits map to finite reachable sets and every path outside the gate has finite
reachable set, paths in the restricted set have finite reachable sets. -/
theorem ReachOn.finite_of_firstReturn {α : Type*} {E : α → α → Prop} {P W S T : Set α}
    {f : α → α} (hSP : S ⊆ P) (hneighbors : ∀ x, {y | E x y}.Finite)
    (hfibers : ∀ y, (W ∩ f ⁻¹' {y}).Finite)
    (houtside : ∀ x ∈ P \ W, {y | ReachOn (P \ W) E x y}.Finite)
    (hcoarse : ∀ x ∈ T, {y | ReachOn T E x y}.Finite)
    (hgate : ∀ x ∈ S ∩ W, f x ∈ T)
    (hreturn : ∀ ⦃x y⦄, x ∈ S → y ∈ S → FirstReturnOn P W E x y → ReachOn T E (f x) (f y)) :
    ∀ x ∈ S, {y | ReachOn S E x y}.Finite := by
  classical
  intro x hx
  -- Before its first gate hit, a path stays in the outside reachable set of its root.
  let O := {y | x ∉ W ∧ ReachOn (P \ W) E x y}
  let A := (S ∩ W) ∩ ({x} ∪ ⋃ z ∈ O, {w | E z w})
  let B := ⋃ a ∈ A, {w | ReachOn T E (f a) w}
  let G := (S ∩ W) ∩ f ⁻¹' B
  let U := ⋃ g ∈ G, {u | E g u} ∩ (P \ W)
  have hO : O.Finite := by
    by_cases hxW : x ∈ W
    · exact finite_empty.subset fun _ hy ↦ (hy.1 hxW).elim
    · exact (houtside x ⟨hSP hx, hxW⟩).subset fun _ hy ↦ hy.2
  have hA : A.Finite :=
    ((finite_singleton x).union (hO.biUnion fun z _ ↦ hneighbors z)).inter_of_right _
  have hB : B.Finite := hA.biUnion fun a ha ↦ hcoarse (f a) (hgate a ha.1)
  have hG : G.Finite :=
    (hB.biUnion fun y _ ↦ hfibers y).subset fun g hg ↦
      mem_iUnion₂.2 ⟨f g, hg.2, hg.1.2, rfl⟩
  have hU : U.Finite := hG.biUnion fun g _ ↦ (hneighbors g).inter_of_left _
  have hAG : A ⊆ G := fun a ha ↦ ⟨ha.1, mem_iUnion₂.2 ⟨a, ha, .refl⟩⟩
  have hreturnG {g y : α} (hg : g ∈ G) (hy : y ∈ S) (h : FirstReturnOn P W E g y) :
      y ∈ G := by
    obtain ⟨a, ha, hag⟩ := mem_iUnion₂.1 hg.2
    change ReachOn T E (f a) (f g) at hag
    exact ⟨⟨hy, h.2.1.2⟩, mem_iUnion₂.2 ⟨a, ha, hag.trans (hreturn hg.1.1 hy h)⟩⟩
  -- Every later vertex is either a lifted gate hit or reached by an excursion from one.
  have hdecompose {y : α} (hxy : ReachOn S E x y) :
      y ∈ O ∨ y ∈ G ∨ ∃ g ∈ G, ∃ u ∈ P \ W, E g u ∧ ReachOn (P \ W) E u y := by
    induction hxy with
    | refl =>
      by_cases hxW : x ∈ W
      · exact .inr (.inl (hAG ⟨⟨hx, hxW⟩, .inl rfl⟩))
      · exact .inl ⟨hxW, .refl⟩
    | @tail v y _ hstep ih =>
      obtain ⟨hv, hy, hvy⟩ := hstep
      by_cases hyW : y ∈ W
      · apply Or.inr ∘ Or.inl
        rcases ih with hvO | hvG | ⟨g, hg, u, hu, hgu, huv⟩
        · exact hAG ⟨⟨hy, hyW⟩, .inr (mem_iUnion₂.2 ⟨v, hvO, hvy⟩)⟩
        · exact hreturnG hvG hy ⟨⟨hSP hv, hvG.1.2⟩, ⟨hSP hy, hyW⟩, .inl hvy⟩
        · exact hreturnG hg hy ⟨⟨hSP hg.1.1, hg.1.2⟩, ⟨hSP hy, hyW⟩,
            .inr ⟨u, hu, v, ReachOn.mem huv hu, hgu, huv, hvy⟩⟩
      · have hy' : y ∈ P \ W := ⟨hSP hy, hyW⟩
        rcases ih with hvO | hvG | ⟨g, hg, u, hu, hgu, huv⟩
        · exact .inl ⟨hvO.1, hvO.2.tail ⟨ReachOn.mem hvO.2 ⟨hSP hx, hvO.1⟩, hy', hvy⟩⟩
        · exact .inr (.inr ⟨v, hvG, y, hy', hvy, .refl⟩)
        · exact .inr (.inr ⟨g, hg, u, hu, hgu, huv.tail ⟨ReachOn.mem huv hu, hy', hvy⟩⟩)
  refine ((hO.union hG).union (hU.biUnion fun u hu ↦ houtside u ?_)).subset ?_
  · obtain ⟨_, _, hu⟩ := mem_iUnion₂.1 hu
    exact hu.2
  · intro y hy
    rcases hdecompose hy with hyO | hyG | ⟨g, hg, u, hu, hgu, huy⟩
    · exact .inl (.inl hyO)
    · exact .inl (.inr hyG)
    · exact .inr (mem_iUnion₂.2 ⟨u, mem_iUnion₂.2 ⟨g, hg, hgu, hu⟩, huy⟩)

/-- The part of `P` whose height under `d` is at least `t`. -/
def heightAbove {α : Type*} (P : Set α) (d : α → ℝ) (t : ℝ) : Set α :=
  {x ∈ P | t ≤ d x}

/-- Data for increasing the minimum height of a path by lifting its first returns. -/
structure FirstReturnDescent {α : Type*} (E : α → α → Prop) (P : Set α) (d : α → ℝ) where
  /-- The set of vertices at which to cut paths. -/
  gate : Set α
  /-- The map that sends gate hits to the lifted path. -/
  rescale : α → α
  /-- The height at which finiteness is already known. -/
  cutoff : ℝ
  /-- The factor by which the lift raises the minimum height below the cutoff. -/
  expansion : ℝ
  cutoff_pos : 0 < cutoff
  one_lt_expansion : 1 < expansion
  finite_fibers : ∀ y, (gate ∩ rescale ⁻¹' {y}).Finite
  finite_outside : ∀ x ∈ P \ gate, {y | ReachOn (P \ gate) E x y}.Finite
  finite_cutoff : ∀ x ∈ heightAbove P d cutoff, {y | ReachOn (heightAbove P d cutoff) E x y}.Finite
  rescale_mem : ∀ x ∈ P ∩ gate, rescale x ∈ heightAbove P d (min cutoff (expansion * d x))
  reachOn_rescale : ∀ ⦃x y⦄, FirstReturnOn P gate E x y →
    ReachOn (heightAbove P d (min cutoff (expansion * min (d x) (d y)))) E (rescale x) (rescale y)

/-- For symmetric edges, pruning gate points in finite components of `P` preserves the
first-return descent criterion. Only first returns in infinite components need to lift. -/
def FirstReturnDescent.of_pruned {α : Type*} {E : α → α → Prop} {P W : Set α} {d : α → ℝ}
    {f : α → α} {μ κ : ℝ} (hE : Std.Symm E) (hμ : 0 < μ) (hκ : 1 < κ)
    (hfibers : ∀ y, (W ∩ f ⁻¹' {y}).Finite)
    (houtside : ∀ x ∈ P \ W, {y | ReachOn (P \ W) E x y}.Finite)
    (hcutoff : ∀ x ∈ heightAbove P d μ, {y | ReachOn (heightAbove P d μ) E x y}.Finite)
    (hgate : ∀ x ∈ P ∩ W, f x ∈ heightAbove P d (min μ (κ * d x)))
    (hreturn : ∀ ⦃x y⦄, FirstReturnOn P W E x y → {z | ReachOn P E x z}.Infinite →
      ReachOn (heightAbove P d (min μ (κ * min (d x) (d y)))) E (f x) (f y)) :
    FirstReturnDescent E P d := by
  classical
  let G := W ∩ {x | {z | ReachOn P E x z}.Infinite}
  have houtsideW {x : α} (hx : x ∈ P \ G) (hxi : {z | ReachOn P E x z}.Infinite) :
      x ∈ P \ W :=
    ⟨hx.1, fun hxW ↦ hx.2 ⟨hxW, hxi⟩⟩
  have hrestrict {x y : α} (hxi : {z | ReachOn P E x z}.Infinite)
      (hxy : ReachOn (P \ G) E x y) : ReachOn (P \ W) E x y := by
    induction hxy with
    | refl => exact .refl
    | @tail v y hxv hstep ih =>
      obtain ⟨hv, hy, hvy⟩ := hstep
      have hxv' : ReachOn P E x v := ReachOn.mono hxv sdiff_subset
      have hvi := (hxv'.infinite_iff hE).mp hxi
      have hyi := (ReachOn.infinite_iff (hxv'.tail ⟨hv.1, hy.1, hvy⟩) hE).mp hxi
      exact ih.tail ⟨houtsideW hv hvi, houtsideW hy hyi, hvy⟩
  refine ⟨G, f, μ, κ, hμ, hκ, ?_, ?_, hcutoff, ?_, ?_⟩
  · exact fun y ↦ (hfibers y).subset fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  · intro x hx
    by_cases hxi : {z | ReachOn P E x z}.Infinite
    · exact (houtside x (houtsideW hx hxi)).subset fun _ hxy ↦ hrestrict hxi hxy
    · exact (not_not.mp hxi).subset fun _ hxy ↦ ReachOn.mono hxy sdiff_subset
  · exact fun x hx ↦ hgate x ⟨hx.1, hx.2.1⟩
  · intro x y hxy
    obtain ⟨hx, hy, hxy⟩ := hxy
    apply hreturn _ hx.2.2
    refine ⟨⟨hx.1, hx.2.1⟩, ⟨hy.1, hy.2.1⟩, ?_⟩
    rcases hxy with hxy | ⟨u, hu, v, _, hxu, huv, hvy⟩
    · exact .inl hxy
    · have hxu' : ReachOn P E x u := .single ⟨hx.1, hu.1, hxu⟩
      have hui := (hxu'.infinite_iff hE).mp hx.2.2
      have hu' := houtsideW hu hui
      have huv' := hrestrict hui huv
      exact .inr ⟨u, hu', v, huv'.mem hu', hxu, huv', hvy⟩

/-- First-return descent gives finite reachable sets at every positive height. -/
theorem FirstReturnDescent.finite_reachOn {α : Type*} {E : α → α → Prop} {P : Set α} {d : α → ℝ}
    (D : FirstReturnDescent E P d) (hneighbors : ∀ x, {y | E x y}.Finite) {t : ℝ} (ht : 0 < t) :
    ∀ x ∈ heightAbove P d t, {y | ReachOn (heightAbove P d t) E x y}.Finite := by
  have hexp : 0 < D.expansion := zero_lt_one.trans D.one_lt_expansion
  have hstep (s : ℝ) :
      (∀ x ∈ heightAbove P d (min D.cutoff (D.expansion * s)),
        {y | ReachOn (heightAbove P d (min D.cutoff (D.expansion * s))) E x y}.Finite) →
      ∀ x ∈ heightAbove P d s, {y | ReachOn (heightAbove P d s) E x y}.Finite := by
    intro hcoarse
    refine ReachOn.finite_of_firstReturn (fun _ hx ↦ hx.1) hneighbors D.finite_fibers
      D.finite_outside hcoarse ?_ ?_
    · intro x hx
      have h := D.rescale_mem x ⟨hx.1.1, hx.2⟩
      exact ⟨h.1, (min_le_min le_rfl (mul_le_mul_of_nonneg_left hx.1.2 hexp.le)).trans h.2⟩
    · intro x y hx hy hret
      apply (D.reachOn_rescale hret).mono
      intro z hz
      exact ⟨hz.1, (min_le_min le_rfl
        (mul_le_mul_of_nonneg_left (le_min hx.2 hy.2) hexp.le)).trans hz.2⟩
  -- After enough lifts, the height reaches the cutoff.
  have hfinite (k : ℕ) (s : ℝ) (hs : D.cutoff ≤ D.expansion ^ k * s) :
      ∀ x ∈ heightAbove P d s, {y | ReachOn (heightAbove P d s) E x y}.Finite := by
    induction k generalizing s with
    | zero =>
      have hs' : D.cutoff ≤ s := by simpa only [pow_zero, one_mul] using hs
      have hsub : heightAbove P d s ⊆ heightAbove P d D.cutoff :=
        fun _ hx ↦ ⟨hx.1, hs'.trans hx.2⟩
      exact fun x hx ↦ (D.finite_cutoff x (hsub hx)).subset fun _ hy ↦ ReachOn.mono hy hsub
    | succ k ih =>
      apply hstep
      apply ih
      rw [mul_min_of_nonneg _ _ (pow_nonneg hexp.le _)]
      exact le_min (le_mul_of_one_le_left D.cutoff_pos.le (one_le_pow₀ D.one_lt_expansion.le))
        (by simpa only [pow_succ, mul_assoc] using hs)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (D.cutoff / t) D.one_lt_expansion
  exact hfinite k t ((div_lt_iff₀ ht).1 hk).le

namespace CriticalRadius.ThreeReflections

/-- If each smaller region fits into a positive height set with first-return descent, then
the proposed radius is a lower bound for the critical radius. -/
theorem le_criticalRadius_of_firstReturn {n : ℕ} (hn : n ≠ 0) (hne : (infiniteRadii n).Nonempty)
    {r : ℝ} {P : Set ℂ} {d : ℂ → ℝ} (D : FirstReturnDescent (FourStep n) P d)
    (hregion : ∀ s < r, ∃ t > 0, region n s ⊆ heightAbove P d t) :
    r ≤ criticalRadius n := by
  by_contra! h
  obtain ⟨t, ht, hsub⟩ := hregion _ h
  obtain ⟨x, hx, hinf⟩ :=
    (infinite_GG_iff_fourStep hn _).1 (criticalRadius_mem_infiniteRadii hne)
  exact hinf ((D.finite_reachOn (finite_fourStep_neighbors n) ht x (hsub hx)).subset
    fun _ hy ↦ ReachOn.mono hy hsub)

/-- A smaller three-disk region stays a positive distance from two points on the outer
circle centered at zero. -/
theorem region_subset_heightAbove_dist {n : ℕ} {r s : ℝ} (hs : s ≤ r) {a b : ℂ}
    (ha : ‖a‖ = r / 2) (hb : ‖b‖ = r / 2) :
    region n s ⊆ heightAbove (region n r) (fun z ↦ min (dist z a) (dist z b)) ((r - s) / 2) := by
  intro z hz
  have hnorm := hz.1.1
  have hdist (c : ℂ) (hc : ‖c‖ = r / 2) : (r - s) / 2 ≤ dist z c := by
    have h := norm_sub_norm_le c z
    rw [hc, ← dist_eq_norm, dist_comm c z] at h
    linarith only [h, hnorm]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, le_min (hdist a ha) (hdist b hb)⟩
  · exact hz.1.1.trans (by linarith only [hs])
  · exact hz.1.2.trans (by linarith only [hs])
  · have hzeta : ‖FoldedWalk.zeta n - z‖ ≤ s / 2 := hz.2
    exact hzeta.trans (by linarith only [hs])

/-- With height measured from two contacts on the circle centered at zero, first-return
descent in the proposed region bounds the critical radius from below. -/
theorem le_criticalRadius_of_firstReturn_dist {n : ℕ} (hn : n ≠ 0)
    (hne : (infiniteRadii n).Nonempty) {r : ℝ} {a b : ℂ}
    (ha : ‖a‖ = r / 2) (hb : ‖b‖ = r / 2)
    (D : FirstReturnDescent (FourStep n) (region n r) (fun z ↦ min (dist z a) (dist z b))) :
    r ≤ criticalRadius n := by
  exact le_criticalRadius_of_firstReturn hn hne D fun s hs ↦
    ⟨(r - s) / 2, by linarith only [hs], region_subset_heightAbove_dist hs.le ha hb⟩

end CriticalRadius.ThreeReflections

end TDCSG
