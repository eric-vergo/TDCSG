/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.IntervalTrap
import TDCSG.CriticalRadius.AlgebraicContacts
import TDCSG.CriticalRadius.OrbitSphere
import TDCSG.Family.FrameReturn

/-!
# Directed interval translations

The successor graph covers each translated cell. A zero sum is forbidden
only when the steps form a closed directed walk. At every point of a seam
one allowed successor suffices.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalTrap

open Set Filter Family Supercritical Physics.SpinMask Walls.MixedSpelling
open scoped Topology

variable {ι : Type*} {m n : ℕ} {r L x : ℝ} {c v : ℂ} {a b d : ι → ℝ} {w : ι → Word}
  {E : ι → ι → Prop}

/-- Every point of each image belongs to at least one allowed successor. -/
def Routes (E : ι → ι → Prop) (a b d : ι → ℝ) : Prop :=
  ∀ i x, x ∈ Icc (a i + d i) (b i + d i) → ∃ j, E i j ∧ x ∈ Icc (a j) (b j)

/-- One formal edge, carrying its initial vertex's displacement. No cut tests here. -/
def Step (E : ι → ι → Prop) (d : ι → ℝ) (p q : ι × ℝ) : Prop :=
  E p.1 q.1 ∧ q.2 = p.2 + d p.1

/-- No nonempty closed walk has zero displacement. The graph itself may have cycles. -/
def Acyclic (E : ι → ι → Prop) (d : ι → ℝ) : Prop :=
  ∀ p, ¬ Relation.TransGen (Step E d) p p

/-- Forgetting transitions recovers the original zero-sum test. -/
theorem Escapes.acyclic (he : Escapes d) (E : ι → ι → Prop) : Acyclic E d := by
  have path {p q} (h : Relation.TransGen (Step E d) p q) :
      ∃ l : List ι, l ≠ [] ∧ q.2 = p.2 + (l.map d).sum := by
    induction h with
    | single h => exact ⟨[_], by simp, by simpa using h.2⟩
    | @tail q r _ h ih =>
      obtain ⟨l, _, hl⟩ := ih
      refine ⟨q.1 :: l, by simp, ?_⟩
      rw [h.2, hl, List.map_cons, List.sum_cons]
      abel
  intro p h
  obtain ⟨l, hl, ht⟩ := path h
  exact he l hl (by linarith)

/-- A strict increase after adding a vertex potential certifies all walks at once. -/
theorem acyclic_of_potential (P : ℝ →+ ℝ) (u : ι → ℝ)
    (h : ∀ i j, E i j → u i < P (d i) + u j) : Acyclic E d := by
  let f (p : ι × ℝ) := P p.2 + u p.1
  have edge {p q} (hs : Step E d p q) : f p < f q := by
    unfold f
    rw [hs.2, map_add, add_assoc]
    exact add_lt_add_right (h _ _ hs.1) _
  have path {p q} (hs : Relation.TransGen (Step E d) p q) : f p < f q := by
    induction hs with
    | single h => exact edge h
    | tail _ h ih => exact ih.trans (edge h)
  exact fun p hp ↦ lt_irrefl _ (path hp)

/-- Even at ties, the pair of the selected cell and the return site cannot repeat. -/
theorem Acyclic.injective (he : Acyclic E d) {z : ℕ → ι × ℝ}
    (h : ∀ j, Step E d (z j) (z (j + 1))) : Function.Injective z := by
  have distinct {j k : ℕ} (hjk : j < k) : z j ≠ z k := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    have path : Relation.TransGen (Step E d) (z j) (z (j + u + 1)) := by
      clear hjk
      induction u with
      | zero => exact .single (h j)
      | succ u ih => exact ih.tail (h _)
    intro eq
    rw [← eq] at path
    exact he _ path
  intro j k eq
  exact le_antisymm (le_of_not_gt fun hk ↦ distinct hk eq.symm)
    (le_of_not_gt fun hj ↦ distinct hj eq)

/-- The actual translations lie in the common rotation field, in any chart. -/
theorem Certificate.displacement_mem (H : Certificate m n r c v L a b d w)
    (hN : m.lcm n ≠ 0) (i : ι) : d i • v ∈ cyclotomicField (m.lcm n) := by
  obtain ⟨u, he, hv⟩ := Sturmian.expand_mixed hN (w i)
  obtain ⟨g, t, hf, ht⟩ := exists_reachableFrame_of_wordValid hN ((hv _ _).mpr (H.left i))
  have h := ht 0
  rw [he, H.shift, zero_add, mul_zero, zero_add] at h
  rw [h]
  exact hf.mem_cyclotomicField_snd

variable [Finite ι]

/-- Every point of the carrier has infinite full orbit, including all cut points. -/
theorem Certificate.infinite_orbit_of_routes (H : Certificate m n r c v L a b d w)
    (hN : m.lcm n ≠ 0) (hr : Routes E a b d) (he : Acyclic E d) (hx : x ∈ Icc 0 L) :
    (orbit m n r r (c + x • v)).Infinite := by
  obtain ⟨i, hi⟩ := H.cover x hx
  let S := {p : ι × ℝ | p.2 ∈ Icc (a p.1) (b p.1)}
  have next (p : S) : ∃ q : S, Step E d p q := by
    obtain ⟨j, hj, hj'⟩ := hr p.val.1 (p.val.2 + d p.val.1)
      ⟨add_le_add_left p.property.1 _, add_le_add_left p.property.2 _⟩
    exact ⟨⟨(j, _), hj'⟩, hj, rfl⟩
  choose f hf using next
  let z (k : ℕ) : S := f^[k] ⟨(i, x), hi⟩
  have step (k) : Step E d (z k) (z (k + 1)) := by
    unfold z
    rw [Function.iterate_succ_apply']
    exact hf _
  have inj := he.injective step
  have hpair : Function.Injective (fun k ↦ ((z k).val.1, c + (z k).val.2 • v)) := by
    intro j k h
    obtain ⟨hl, hu⟩ := Prod.mk.inj h
    exact inj (Prod.ext hl (smul_left_injective ℝ H.ne (add_left_cancel hu)))
  intro hfin
  apply (infinite_range_of_injective hpair) ((finite_univ.prod hfin).subset ?_)
  apply range_subset_iff.mpr
  intro k
  refine ⟨mem_univ _, ?_⟩
  induction k with
  | zero => exact mem_orbit_self _ _ _ _ _
  | succ k ih =>
    have hm := mem_orbit_of_active hN (H.active hN _ (z k).property)
    rw [H.shift, add_assoc, ← add_smul] at hm
    rw [← orbit_eq_of_mem ih, (step k).2]
    exact hm

omit [Finite ι] in
/-- To transfer a closed cover, it suffices to preserve order on a finite set
of endpoints. A new point in a gap between consecutive images can be tested
at any point strictly between the corresponding original cuts. -/
private theorem transfer {l u : ℝ} {f : ℝ → ℝ} {S : Finset ℝ} {P : ι → Prop}
    (hlu : l ≤ u) (hl : l ∈ S) (hu : u ∈ S) (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i ∈ S)
    (ho : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → f x ≤ f y)
    (hc : ∀ x ∈ Icc l u, ∃ i, P i ∧ x ∈ Icc (a i) (b i))
    {z : ℝ} (hz : z ∈ Icc (f l) (f u)) : ∃ i, P i ∧ z ∈ Icc (f (a i)) (f (b i)) := by
  by_cases he : ∃ x ∈ Icc l u, x ∈ S ∧ f x = z
  · obtain ⟨x, hx, hs, rfl⟩ := he
    obtain ⟨i, hi, h⟩ := hc x hx
    exact ⟨i, hi, ho _ (ha i) _ hs h.1, ho _ hs _ (hb i) h.2⟩
  let A := S.filter fun x ↦ f x < z
  let B := S.filter fun x ↦ z < f x
  have hlA : l ∈ A := Finset.mem_filter.mpr
    ⟨hl, hz.1.lt_of_ne fun h ↦ he ⟨l, ⟨le_rfl, hlu⟩, hl, h⟩⟩
  have huB : u ∈ B := Finset.mem_filter.mpr
    ⟨hu, hz.2.lt_of_ne fun h ↦ he ⟨u, ⟨hlu, le_rfl⟩, hu, h.symm⟩⟩
  obtain ⟨p, hp, hmax⟩ := A.exists_max_image id ⟨l, hlA⟩
  obtain ⟨q, hq, hmin⟩ := B.exists_min_image id ⟨u, huB⟩
  obtain ⟨hpS, hpz⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqS, hzq⟩ := Finset.mem_filter.mp hq
  have hpq : p < q := lt_of_not_ge fun h ↦ (hpz.trans hzq).not_ge (ho _ hqS _ hpS h)
  obtain ⟨t, hpt, htq⟩ := exists_between hpq
  have hlp : l ≤ p := hmax l hlA
  have hqu : q ≤ u := hmin u huB
  obtain ⟨i, hi, ht⟩ := hc t ⟨hlp.trans hpt.le, htq.le.trans hqu⟩
  exact ⟨i, hi, le_of_not_gt fun h ↦ htq.not_ge
    ((hmin _ (Finset.mem_filter.mpr ⟨ha i, h⟩)).trans ht.1),
    le_of_not_gt fun h ↦ hpt.not_ge
    (ht.2.trans (hmax _ (Finset.mem_filter.mpr ⟨hb i, h⟩)))⟩

/-- Directed coverage persists through the same variation of all cuts. -/
theorem Certificate.eventually_routes (H : Certificate m n r c v L a b d w)
    (hN : m.lcm n ≠ 0) (hr : Routes E a b d) (D : Derivation ℚ ℝ ℝ)
    (j : ι) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Routes E (adjust D (d j) t ∘ a) (adjust D (d j) t ∘ b) d := by
  classical
  let f := adjust D (d j)
  have fix (t x : ℝ) (i : ι) : f t (x + d i) = f t x + d i := by
    have hq := (H.isAlgebraic_displacement hN i).mul (H.isAlgebraic_displacement hN j).inv
    have he : d i • v * (d j • v)⁻¹ = ((d i / d j : ℝ) : ℂ) := by
      rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_div, ← div_eq_mul_inv,
        mul_div_mul_right _ _ H.ne]
    rw [he] at hq
    have hz := real_derivation_eq_zero_of_isAlgebraic D (isAlgebraic_re hq)
    rw [Complex.ofReal_re] at hz
    simp only [f, adjust, add_div, map_add, hz, add_zero]
    ring
  let S := ((finite_range a).union (finite_range b)).toFinset
  have ha (k) : a k ∈ S := by simp [S]
  have hb (k) : b k ∈ S := by simp [S]
  have order (T : Finset ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ x ∈ T, ∀ y ∈ T, x ≤ y → f t x ≤ f t y := by
    refine (T.eventually_all).mpr fun x _ ↦ T.eventually_all.mpr fun y _ ↦ ?_
    by_cases h : x < y
    · have lim (u : ℝ) : Tendsto (fun t ↦ f t u) (𝓝[>] 0) (𝓝 (f 0 u)) :=
        (show Continuous (fun t ↦ f t u) by unfold f adjust; fun_prop).continuousWithinAt
      have h' : f 0 x < f 0 y := by simpa [f, adjust] using h
      exact ((lim x).eventually_lt (lim y) h').mono fun _ ht _ ↦ ht.le
    · exact Eventually.of_forall fun _ hxy ↦ (congrArg _ (hxy.antisymm (le_of_not_gt h))).le
  unfold Routes
  refine eventually_all.mpr fun i ↦ ?_
  let T := insert (a i + d i) (insert (b i + d i) S)
  filter_upwards [order T] with t ht
  intro z hz
  change z ∈ Icc (f t (a i) + d i) (f t (b i) + d i) at hz
  rw [← fix, ← fix] at hz
  exact transfer (add_le_add_left (H.inside i).2.1 _) (by simp [T]) (by simp [T])
    (fun k ↦ by simp [T, ha k]) (fun k ↦ by simp [T, hb k]) ht (hr i) hz

/-- If every step vanished, any choice of successor would give a cycle. -/
theorem Certificate.exists_ne_zero_of_routes (H : Certificate m n r c v L a b d w)
    (hr : Routes E a b d) (he : Acyclic E d) : ∃ j, d j ≠ 0 := by
  by_contra! hz
  obtain ⟨i, _⟩ := H.cover 0 ⟨le_rfl, H.pos.le⟩
  choose f hf _ using fun k ↦ hr k _ ⟨le_rfl, add_le_add_left (H.inside k).2.1 _⟩
  let z (k : ℕ) := f^[k] i
  have inj : Function.Injective z := by
    have h : Function.Injective (fun k ↦ (z k, (0 : ℝ))) := by
      apply he.injective
      intro k
      refine ⟨?_, by simp [hz]⟩
      unfold z
      rw [Function.iterate_succ_apply']
      exact hf _
    exact fun j k hjk ↦ h (Prod.ext hjk rfl)
  exact infinite_range_of_injective inj (toFinite _)

/-- A finite directed interval translation at mixed onset forces algebraicity. -/
theorem Certificate.isAlgebraic_firstRadius_of_routes
    (H : Certificate m n (firstRadius m n) c v L a b d w)
    (had : Admissible m n) (hr : Routes E a b d) (he : Acyclic E d) :
    IsAlgebraic ℚ (firstRadius m n) := by
  have hN : m.lcm n ≠ 0 := by have := had.lcm; omega
  obtain ⟨j, hj⟩ := H.exists_ne_zero_of_routes hr he
  by_contra ht
  obtain ⟨D, hD⟩ := exists_real_derivation ht
  have hd := H.eventually_descent hN (zero_lt_one.trans (one_lt_firstRadius had)) D hD j hj
  obtain ⟨t, ht, hc, hroute⟩ :=
    (eventually_mem_nhdsWithin.and (hd.and (H.eventually_routes hN hr D j))).exists
  have hs := (hasInfinite_iff_firstRadius_le had).mp
    (hasInfinite_closedUnion_iff.mpr (infinite_GG_of_infinite_orbit
      (hc.infinite_orbit_of_routes hN hroute he ⟨le_rfl, hc.pos.le⟩)))
  exact (sub_lt_self _ (half_pos (show 0 < t from ht))).not_ge hs

/-- At transcendental sevenfold onset every covering graph admits a nonempty
zero-displacement closed walk. Its intermediate coordinates need not lie in the cells. -/
theorem Certificate.directed_cancellation_seven
    (H : Certificate 7 7 (criticalRadius 7) c v L a b d w)
    (hr : Routes E a b d) (ht : ¬ IsAlgebraic ℚ (criticalRadius 7)) :
    ∃ p, Relation.TransGen (Step E d) p p := by
  rw [← firstRadius_eq_criticalRadius] at ht H
  by_contra! he
  exact ht (H.isAlgebraic_firstRadius_of_routes (admissible_of_seven_le le_rfl le_rfl) hr he)

end TDCSG.CriticalRadius.IntervalTrap
