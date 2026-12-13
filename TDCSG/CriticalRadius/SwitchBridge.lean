/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.BridgeOrbit
public import TDCSG.CriticalRadius.PreferredTripod
public import TDCSG.CriticalRadius.PreferredSwitch
import TDCSG.CriticalRadius.AlgebraicContacts
import TDCSG.CriticalRadius.CutPath
import TDCSG.CriticalRadius.CutWindow
import TDCSG.CriticalRadius.CyclotomicSize
import TDCSG.CriticalRadius.OrbitSphere
import TDCSG.CriticalRadius.SyncReach

/-!
# Two-sided bridges of critical switch rays

Every critical switch ray has a two-sided limit with a boundary contact facing a given
direction and tails in different strict components. Deleting the boundary centres in
the closed component of the contact still separates the tails. There are finitely many
such centres, and at most two when the radius is transcendental.
-/

@[expose] public section

open Metric Relation Set

namespace TDCSG.CriticalRadius

/-- A two-sided injective switch walk rooted on the boundary, with its tails in distinct
components of the strict graph. -/
structure IsSwitchBridge (n : ℕ) (r : ℝ) (p : ℂ) (x : ℤ → ℂ × ℂ) : Prop where
  /-- Starting anywhere and moving forward gives a switch ray. -/
  ray (j : ℤ) : IsSwitchRay n r p (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2)
  /-- The root is a boundary contact. -/
  boundary : dist p (x 0).1 = r
  /-- Beyond a finite interval, no strict path joins opposite tails. -/
  separated : ∃ M : ℕ, ∀ i j : ℤ, i < -(M : ℤ) → (M : ℤ) < j →
    dist p (x i).1 < r ∧ dist p (x j).1 < r ∧
      ¬ ReflTransGen (SwitchWalk.restrictedAdj n r p (ball p r)) (x i) (x j)

/-- The boundary centres in the closed switch component of a labelled state. -/
def SwitchWalk.componentBoundary (n : ℕ) (r : ℝ) (p : ℂ) (u : ℂ × ℂ) : Set ℂ :=
  {z | z ∈ sphere p r ∧ ∃ d : ℂ, ReflTransGen (restrictedAdj n r p univ) u (z, d)}

variable {n : ℕ} {r : ℝ} {p : ℂ} {a c : ℕ → ℂ} {x : ℤ → ℂ × ℂ}

private theorem SwitchWalk.sub_of_mem_componentBoundary (hn : n ≠ 0) {u : ℂ × ℂ} {z : ℂ}
    (hz : z ∈ componentBoundary n r p u) :
    z - u.1 ∈ {w | w ∈ cyclotomicField n ∧ IsIntegral ℤ w} ∩ sphere (p - u.1) r := by
  have hsize {v : ℂ × ℂ} (h : ReflTransGen (restrictedAdj n r p univ) u v) :
      ∃ H, CyclotomicSize n H (v.1 - u.1) := by
    induction h with
    | refl => exact ⟨0, by rw [sub_self]; exact CyclotomicSize.zero n⟩
    | @tail v w _ he ih =>
      obtain ⟨H, hv⟩ := ih
      have hw := cyclotomicSize_switch_step hn he.2.1.2.2 he.1.2.2 he.2.2
      exact ⟨2 + H, by simpa only [sub_add_sub_cancel] using hw.add hv⟩
  obtain ⟨hz, d, hd⟩ := hz
  obtain ⟨-, w, hw, hi, -⟩ := hsize hd
  change (w : ℂ) = z - u.1 at hw
  refine ⟨⟨hw ▸ w.property, hw ▸ hi.map ((cyclotomicField n).val.restrictScalars ℤ)⟩, ?_⟩
  rwa [mem_sphere, dist_sub_right]

/-- The component of a state meets the boundary at only finitely many centres. -/
theorem SwitchWalk.finite_componentBoundary (hn : n ≠ 0) (u : ℂ × ℂ) :
    (componentBoundary n r p u).Finite := by
  exact Set.Finite.of_injOn (f := fun z ↦ z - u.1)
    (fun _ hz ↦ sub_of_mem_componentBoundary hn hz)
    (fun _ _ _ _ he ↦ sub_left_inj.mp he)
    (finite_cyclotomicIntegers_inter_sphere n (p - u.1) r)

/-- At a transcendental radius a component has at most two boundary centres. -/
theorem SwitchWalk.ncard_componentBoundary_le_two (hn : n ≠ 0) (htr : Transcendental ℚ r)
    (u : ℂ × ℂ) : (componentBoundary n r p u).ncard ≤ 2 := by
  by_contra! hcard
  obtain ⟨z, w, y, hz, hw, hy, hzw, hzy, hwy⟩ :=
    (two_lt_ncard_iff (finite_componentBoundary hn u)).mp hcard
  have a := sub_of_mem_componentBoundary hn hz
  have b := sub_of_mem_componentBoundary hn hw
  have c := sub_of_mem_componentBoundary hn hy
  exact htr (isAlgebraic_radius_of_three_points
    (isAlgebraic_of_mem_cyclotomicField a.1.1) (isAlgebraic_of_mem_cyclotomicField b.1.1)
    (isAlgebraic_of_mem_cyclotomicField c.1.1)
    (mt sub_left_inj.mp hzw) (mt sub_left_inj.mp hzy) (mt sub_left_inj.mp hwy) a.2 b.2 c.2)

private theorem SwitchWalk.reachable_strict_of_avoids_boundary {u v w : ℂ × ℂ}
    (hv : ReflTransGen (restrictedAdj n r p univ) u v)
    (h : ReflTransGen (restrictedAdj n r p (componentBoundary n r p u)ᶜ) v w) :
    ReflTransGen (restrictedAdj n r p (ball p r)) v w := by
  have strict {y : ℂ × ℂ} (hy : ReflTransGen (restrictedAdj n r p univ) u y)
      (havoid : y.1 ∉ componentBoundary n r p u) (hle : dist p y.1 ≤ r) : y.1 ∈ ball p r :=
    mem_ball'.mpr (hle.lt_of_ne fun he ↦ havoid ⟨mem_sphere'.mpr he, y.2, hy⟩)
  induction h with
  | refl => exact .refl
  | @tail y z hpath he ih =>
    have hy := hv.trans (ReflTransGen.mono (fun _ _ e ↦
      ⟨⟨mem_univ _, e.1.2⟩, ⟨mem_univ _, e.2.1.2⟩, e.2.2⟩) _ _ hpath)
    have hz := hy.tail ⟨⟨mem_univ _, he.1.2⟩, ⟨mem_univ _, he.2.1.2⟩, he.2.2⟩
    exact ih.tail ⟨⟨strict hy he.1.1 he.1.2.1, he.1.2⟩,
      ⟨strict hz he.2.1.1 he.2.1.2.1, he.2.1.2⟩, he.2.2⟩

section TwoSided

variable (hx : ∀ j : ℤ, IsSwitchRay n r p (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2))

include hx

private theorem reachable_interval {i j : ℤ} {S : Set ℂ} (hij : i ≤ j)
    (hs : ∀ t ∈ Icc i j, (x t).1 ∈ S) :
    ReflTransGen (SwitchWalk.restrictedAdj n r p S) (x i) (x j) := by
  obtain ⟨k, rfl⟩ := Int.le.dest hij
  clear hij
  induction k with
  | zero => rw [Int.natCast_zero, add_zero]
  | succ k ih =>
    have h₁ := hs (i + k) ⟨by omega, by omega⟩
    have h₂ := hs (i + ↑(k + 1)) ⟨by omega, le_rfl⟩
    exact (ih fun t ht ↦ hs t ⟨ht.1, ht.2.trans (by omega)⟩).tail
      ⟨⟨h₁, (hx i).active k, (hx i).center k⟩,
        ⟨h₂, (hx i).active _, (hx i).center _⟩, (hx i).step k⟩

private theorem reachable_from_root (j : ℤ) :
    ReflTransGen (SwitchWalk.restrictedAdj n r p univ) (x 0) (x j) := by
  rcases le_total 0 j with hj | hj
  · exact reachable_interval hx hj (fun _ _ ↦ mem_univ _)
  let : Std.Symm (SwitchWalk.restrictedAdj n r p univ) :=
    ⟨fun u v ⟨hu, hv, k, hk⟩ ↦ ⟨hv, hu, k, by
      simp only [← neg_sub v.1 u.1, ← neg_sub v.2 u.2, mul_neg, hk]⟩⟩
  exact symm (reachable_interval hx hj (fun _ _ ↦ mem_univ _))

private theorem injective_two_sided : Function.Injective x := by
  intro i j he
  obtain ⟨k, hk⟩ := Int.le.dest (min_le_left i j)
  obtain ⟨l, hl⟩ := Int.le.dest (min_le_right i j)
  have : k = l := (hx (min i j)).injective (by simpa only [hk, hl] using he)
  omega

private theorem exists_strict_tails :
    ∃ M : ℕ, ∀ i : ℤ, i < -(M : ℤ) ∨ (M : ℤ) < i → dist p (x i).1 < r := by
  have hF := SwitchWalk.finite_componentBoundary (p := p) (r := r) (hx 0).order_ne_zero (x 0)
  have hbad : {i | dist p (x i).1 = r}.Finite := by
    refine Set.Finite.of_injOn (f := x) ?_ (injective_two_sided hx).injOn
      (hF.prod ((finite_singleton rightCenter).insert leftCenter))
    exact fun i hi ↦ ⟨⟨mem_sphere'.mpr hi, (x i).2, reachable_from_root hx i⟩,
      by simpa only [Int.natCast_zero, add_zero] using (hx i).center 0⟩
  obtain ⟨M, hM⟩ := (hbad.image Int.natAbs).bddAbove
  refine ⟨M, fun i hi ↦ lt_of_le_of_ne ?_ fun he ↦ ?_⟩
  · simpa only [Int.natCast_zero, add_zero] using (hx i).active 0
  · have := hM ⟨i, he, rfl⟩
    omega

private theorem separated_of_far_pairs
    (hfar : ∀ m : ℕ, ∃ i j : ℤ, i < -(m : ℤ) ∧ (m : ℤ) < j ∧
      ¬ ReflTransGen (SwitchWalk.restrictedAdj n r p (ball p r)) (x i) (x j)) :
    ∃ M : ℕ, ∀ i j : ℤ, i < -(M : ℤ) → (M : ℤ) < j →
      dist p (x i).1 < r ∧ dist p (x j).1 < r ∧
        ¬ ReflTransGen (SwitchWalk.restrictedAdj n r p (ball p r)) (x i) (x j) := by
  obtain ⟨M, hM⟩ := exists_strict_tails hx
  refine ⟨M, fun i j hi hj ↦ ⟨hM i (.inl hi), hM j (.inr hj), fun hpath ↦ ?_⟩⟩
  obtain ⟨u, v, hu, hv, hno⟩ := hfar (i.natAbs + j.natAbs)
  exact hno ((reachable_interval hx (show u ≤ i by omega)
    (fun k hk ↦ mem_ball'.mpr (hM k (.inl (hk.2.trans_lt hi))))).trans
      (hpath.trans (reachable_interval hx (show j ≤ v by omega)
        (fun k hk ↦ mem_ball'.mpr (hM k (.inr (hj.trans_le hk.1)))))))

end TwoSided

/-- Every critical ray admits a two-sided limiting bridge facing any prescribed direction. -/
theorem IsSwitchRay.exists_switch_bridge (h : IsSwitchRay n (criticalRadius n) p a c) (v : ℂ) :
    ∃ x : ℤ → ℂ × ℂ,
      (∀ j : ℤ, IsSwitchRayLimit a c (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2)) ∧
      IsSwitchBridge n (criticalRadius n) p x ∧ 0 ≤ (star (p - (x 0).1) * v).re := by
  obtain ⟨l, hl⟩ := h.exists_strict_tail
  let b (i : ℕ) := a (l + i)
  let d (i : ℕ) := c (l + i)
  have hb : IsSwitchRay n (criticalRadius n) p b d :=
    ⟨fun _ _ he ↦ Nat.add_left_cancel (h.injective he), fun i ↦ h.center (l + i),
      fun i ↦ h.active (l + i), fun i ↦ h.step (l + i)⟩
  obtain ⟨x, k, q, s, hk, hq, hs, hx, hlim, hroot, hout, hcuts⟩ :=
    hb.exists_cut_window (fun i ↦ hl (l + i) (Nat.le_add_right _ _)) v
  have hray := fun j ↦ (hlim j).isSwitchRay h.order_ne_zero hb
  refine ⟨x, ?_, ⟨hray, hroot, separated_of_far_pairs hray ?_⟩, hout⟩
  · intro j N
    refine closure_mono ?_ (hlim j N)
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨l + i, (show N ≤ i from hi).trans (Nat.le_add_left _ _), ?_⟩
    funext m
    simp only [switchRayShift, b, d, Nat.add_assoc]
  · intro m
    obtain ⟨i, j, hi, hj, hcut⟩ := hcuts m
    exact ⟨i, j, hi, hj, hb.not_reachable_of_cut_window hk hq hs hx hcut⟩

/-- A finite deletion in the closed graph separates the two strict tails. At a
transcendental radius at most two centres need to be removed. -/
theorem IsSwitchBridge.exists_boundary_cut (h : IsSwitchBridge n r p x) :
    ∃ F : Set ℂ, F.Finite ∧ F ⊆ sphere p r ∧ (x 0).1 ∈ F ∧
      (Transcendental ℚ r → F.ncard ≤ 2) ∧
      ∃ M : ℕ, ∀ i j : ℤ, i < -(M : ℤ) → (M : ℤ) < j →
        dist p (x i).1 < r ∧ dist p (x j).1 < r ∧ (x i).1 ∉ F ∧ (x j).1 ∉ F ∧
          ¬ ReflTransGen (SwitchWalk.restrictedAdj n r p Fᶜ) (x i) (x j) := by
  have hn := (h.ray 0).order_ne_zero
  refine ⟨SwitchWalk.componentBoundary n r p (x 0),
    SwitchWalk.finite_componentBoundary hn _, fun _ hz ↦ hz.1,
    ⟨mem_sphere'.mpr h.boundary, (x 0).2, .refl⟩,
    fun htr ↦ SwitchWalk.ncard_componentBoundary_le_two hn htr _, ?_⟩
  obtain ⟨M, hM⟩ := h.separated
  refine ⟨M, fun i j hi hj ↦ ?_⟩
  obtain ⟨hi', hj', hno⟩ := hM i j hi hj
  exact ⟨hi', hj', fun he ↦ hi'.ne (mem_sphere'.mp he.1), fun he ↦ hj'.ne (mem_sphere'.mp he.1),
    fun hpath ↦ hno (SwitchWalk.reachable_strict_of_avoids_boundary
      (reachable_from_root h.ray i) hpath)⟩

/-- If the critical radius is transcendental, one recurrent ray supplies bridges facing
every direction. The labelled states of both tails are dense in the same closure, yet
deleting at most two boundary centres separates them in the closed graph. -/
theorem exists_dense_switch_bridge (htr : Transcendental ℚ (criticalRadius n)) :
    let r := criticalRadius n
    ∃ (p : ℂ) (a c : ℕ → ℂ), IsSwitchRay n r p a c ∧ IsRecurrentSwitchRay a c ∧
      ∀ v : ℂ, ∃ (x : ℤ → ℂ × ℂ) (F : Set ℂ), IsSwitchBridge n r p x ∧
        0 ≤ (star (p - (x 0).1) * v).re ∧
        (∀ j : ℤ, IsSwitchRayLimit a c (fun i ↦ (x (j + i)).1) (fun i ↦ (x (j + i)).2)) ∧
        (∀ m : ℤ, closure (range fun i : ℕ ↦ x (m - i)) = closure (range fun i ↦ (a i, c i)) ∧
          closure (range fun i : ℕ ↦ x (m + i)) = closure (range fun i ↦ (a i, c i))) ∧
        F.Finite ∧ F ⊆ sphere p r ∧ (x 0).1 ∈ F ∧ F.ncard ≤ 2 ∧
        ∃ M : ℕ, ∀ i j : ℤ, i < -(M : ℤ) → (M : ℤ) < j →
          dist p (x i).1 < r ∧ dist p (x j).1 < r ∧ (x i).1 ∉ F ∧ (x j).1 ∉ F ∧
            ¬ ReflTransGen (SwitchWalk.restrictedAdj n r p Fᶜ) (x i) (x j) := by
  classical
  obtain ⟨p, b, d, hp, -⟩ := exists_preferred_tripod htr (linearOrderOfSTO WellOrderingRel)
  obtain ⟨a, c, h, -, hr⟩ := hp.toIsSwitchRay.exists_recurrent hp.toIsSwitchRay.order_ne_zero
  refine ⟨p, a, c, h, hr, fun v ↦ ?_⟩
  obtain ⟨x, hlim, hx, hout⟩ := h.exists_switch_bridge v
  obtain ⟨F, hfin, hF, hroot, hcard, hsep⟩ := hx.exists_boundary_cut
  exact ⟨x, F, hx, hout, hlim,
    fun m ↦ ⟨hr.closure_past_eq hlim m, (hlim m).closure_labelled_centres_eq hr⟩,
    hfin, hF, hroot, hcard htr, hsep⟩

/-- At a transcendental radius, sufficiently distant opposite states of a bridge also
evaluate into disjoint strict physical orbits. -/
theorem IsSwitchBridge.exists_disjoint_strict_orbits (h : IsSwitchBridge n r p x)
    (htr : Transcendental ℚ r) :
    ∃ M : ℕ, ∀ i j : ℤ, i < -(M : ℤ) → (M : ℤ) < j →
      dist p (x i).1 < r ∧ dist p (x j).1 < r ∧
        Disjoint (strictOrbit n r ((x i).2 + (p - (x i).1)))
          (strictOrbit n r ((x j).2 + (p - (x j).1))) := by
  obtain ⟨M, hM⟩ := h.separated
  refine ⟨M, fun i j hi hj ↦ ?_⟩
  obtain ⟨hi', hj', hno⟩ := hM i j hi hj
  exact ⟨hi', hj', disjoint_strict_orbits_of_separated_switch_tails htr h.ray h.boundary
    (by omega) (by omega) hi' hj' hno⟩

end TDCSG.CriticalRadius
