/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.DirectionLimits
import TDCSG.CriticalRadius.DirectionOverlap
import TDCSG.CriticalRadius.MandatoryPoints
import TDCSG.CriticalRadius.SegmentDecomposition
import TDCSG.CriticalRadius.StrictThickening
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Nine critical orbit limits suffice

Consider a shortest chain of orbit limits reaching independent short shifts,
or reaching a prescribed point when independent short shifts are absent.
Before the last step, each step lands in a minimal strict set meeting one of
four common orbits. If two nonconsecutive steps use the same orbit then two
steps through a contact replace at least three steps of the chain. Thus at
most four even indices occur before the last step.
-/

public section

open Relation Set TDCSG.Family

namespace TDCSG.CriticalRadius

section Paths

variable {α : Type*} {r : α → α → Prop} {x y z : α} {m : ℕ}

private def Joins (r : α → α → Prop) (x y : α) (m : ℕ) : Prop :=
  ∃ f : ℕ → α, f 0 = x ∧ (∀ i < m, r (f i) (f (i + 1))) ∧ f m = y

private theorem Joins.tail (h : Joins r x y m) (hy : r y z) : Joins r x z (m + 1) := by
  obtain ⟨f, h0, hstep, rfl⟩ := h
  refine ⟨fun i ↦ if i ≤ m then f i else z, by simpa, fun i hi ↦ ?_, by simp⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
  · simpa [hlt.le, show i + 1 ≤ m from hlt] using hstep i hlt
  · simpa using hy

private theorem Joins.reachable (h : Joins r x y m) : ReflTransGen r x y := by
  obtain ⟨f, h0, hstep, rfl⟩ := h
  induction m with
  | zero => rw [h0]
  | succ m ih =>
    exact (ih (fun i hi ↦ hstep i (by omega))).tail (hstep m (Nat.lt_succ_self _))

private theorem exists_joins_of_reachable (h : ReflTransGen r x y) : ∃ m, Joins r x y m := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ x, rfl, by simp, rfl⟩
  | tail _ hy ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, hm.tail hy⟩

/-- Every initial segment of a shortest path is shortest to its endpoint. -/
private theorem exists_shortest_path {P : α → Prop} (h : ∃ y, ReflTransGen r x y ∧ P y) :
    ∃ m, ∃ f : ℕ → α, f 0 = x ∧ (∀ i < m, r (f i) (f (i + 1))) ∧ P (f m) ∧
      (∀ y k, Joins r x y k → P y → m ≤ k) ∧
      ∀ j ≤ m, ∀ k, Joins r x (f j) k → j ≤ k := by
  classical
  have hex : ∃ k, ∃ y, Joins r x y k ∧ P y := by
    obtain ⟨y, hy, hP⟩ := h
    obtain ⟨k, hk⟩ := exists_joins_of_reachable hy
    exact ⟨k, y, hk, hP⟩
  let m := Nat.find hex
  obtain ⟨y, ⟨f, h0, hstep, rfl⟩, hP⟩ := Nat.find_spec hex
  have hmin : ∀ y k, Joins r x y k → P y → m ≤ k :=
    fun y _ hy hp ↦ Nat.find_min' hex ⟨y, hy, hp⟩
  refine ⟨m, f, h0, hstep, hP, hmin, fun j hj ↦ ?_⟩
  induction hj using Nat.decreasingInduction with
  | self => exact fun k hk ↦ hmin _ k hk hP
  | of_succ j hj ih =>
    exact fun k hk ↦ Nat.le_of_succ_le_succ (ih (k + 1) (hk.tail (hstep j hj)))

end Paths

variable {n : ℕ} {p z : ℂ}
local notation "R" => criticalRadius n
local notation "D" => (⋂ t > R, closure (orbit n n t t p))
local notation "L" => (fun x y ↦ y ∈ closure (orbit n n R R x))

/-- Each new limit in the class can also be reached in two steps through
a point on one of four orbits. -/
private theorem exists_four_orbits_for_new_limits {V : ℂ} (htr : Transcendental ℚ R)
    (hV : ‖V‖ = 1) (hVa : IsAlgebraic ℚ V) (h : ℝ) :
    ∃ c : Bool × Bool → ℂ, ∀ x ∈ directionClass n V h,
      (∀ y ∈ closure (orbit n n R R x), ¬ HasSmallFrameBasis n R y) →
      ∀ y ∈ closure (orbit n n R R x), y ∉ orbit n n R R x →
      ∃ i b, L x b ∧ orbit n n R R b = orbit n n R R (c i) ∧ L b y := by
  obtain ⟨B, -, c, hhit⟩ := exists_four_orbits_of_shiftDirection htr hV hVa h
  refine ⟨c, fun x hx hlocal y hy hny ↦ ?_⟩
  have hclass := closure_orbit_subset_directionClass hlocal hx
  obtain ⟨α, hα⟩ := hx
  obtain ⟨K, hsub, hK, hyK⟩ := exists_minimalStrictSet_of_mem_closure_orbit_of_notMem_orbit
    hα.infinite hα.dir.not_hasSmallFrameBasis hy hny
  obtain ⟨w, hw, -, hfree⟩ := hK.exists_boundary_free (S := ∅) countable_empty
  obtain ⟨β, hβ⟩ := hclass (hsub hw)
  have he := strictOrbit_eq_orbit_of_disjoint_diskBoundary hK.order_ne_zero hfree
  have hdense : closure (orbit n n R R w) = K :=
    he ▸ hK.dense w hw (he.symm ▸ hβ.infinite)
  obtain ⟨b, ⟨-, hb⟩, i, hi⟩ := hhit w β hβ.pow hβ.infinite hβ.dir hβ.height
  have hbK : b ∈ K := hdense ▸ hb
  exact ⟨i, b, hsub hbK, hi, hK.subset_closure_orbit hbK hyK⟩

variable (htr : Transcendental ℚ (criticalRadius n))
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
include htr hp

private theorem exists_short_chain {P : ℂ → Prop}
    (hgoal : ∀ y, ReflTransGen L p y → HasSmallFrameBasis n R y → P y)
    (h : ∃ y, ReflTransGen L p y ∧ P y) :
    ∃ k ≤ 9, ∃ f : ℕ → ℂ, f 0 = p ∧ (∀ i < k, L (f i) (f (i + 1))) ∧ P (f k) := by
  obtain ⟨m, f, h0, hstep, hP, hmin, hshort⟩ := exists_shortest_path h
  refine ⟨m, ?_, f, h0, hstep, hP⟩
  by_contra! hm
  have hpre (i : ℕ) (hi : i ≤ m) : Joins L p (f i) i :=
    ⟨f, h0, fun j hj ↦ hstep j (hj.trans_le hi), rfl⟩
  -- A basis at any one-step limit before the last step gives an earlier goal.
  have hlocal (i : ℕ) (hi : i + 1 < m) : ∀ y ∈ closure (orbit n n R R (f i)),
      ¬ HasSmallFrameBasis n R y := by
    intro y hy hb
    have ht := (hpre i (by omega)).tail hy
    exact hi.not_ge (hmin y _ ht (hgoal y ht.reachable hb))
  have hb : ¬ HasSmallFrameBasis n R p := by
    rw [← h0]
    exact hlocal 0 (by omega) _ (subset_closure (mem_orbit_self _ _ _ _ _))
  obtain ⟨V, hV⟩ := exists_inDirectionClass_of_not_hasSmallFrameBasis hp hb
  have hclass (i : ℕ) (hi : i < m) : f i ∈ directionClass n V (p / V).im := by
    induction i with
    | zero => rw [h0]; exact ⟨1, hV⟩
    | succ i ih =>
      exact closure_orbit_subset_directionClass (hlocal i hi) (ih (by omega)) (hstep i (by omega))
  obtain ⟨c, hc⟩ := exists_four_orbits_for_new_limits htr hV.norm hV.algebraic (p / V).im
  have hcontact (i : ℕ) (hi : i + 1 < m) :
      ∃ a b, L (f i) b ∧ orbit n n R R b = orbit n n R R (c a) ∧ L b (f (i + 1)) := by
    refine hc _ (hclass i (by omega)) (hlocal i hi) _ (hstep i (by omega)) ?_
    -- An actual orbit step can be absorbed into the next step.
    intro ho
    have hnext : f (i + 2) ∈ closure (orbit n n R R (f i)) := by
      rw [← orbit_eq_of_mem ho]
      exact hstep (i + 1) hi
    exact (Nat.not_succ_le_self _) (hshort (i + 2) hi _ ((hpre i (by omega)).tail hnext))
  choose a b hin he hout using fun i : Fin 5 ↦ hcontact (2 * i.val) (by omega)
  have hlt : ∀ i j : Fin 5, i < j → a i ≠ a j := by
    intro i j hij heq
    have hbj : L (b i) (f (2 * j.val + 1)) := by
      change f _ ∈ closure (orbit n n R R (b i))
      rw [he i, heq, ← he j]
      exact hout j
    have ht := ((hpre (2 * i.val) (by omega)).tail (hin i)).tail hbj
    have := hshort (2 * j.val + 1) (by omega) _ ht
    omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simp)
  exact (lt_or_gt_of_ne hne).elim (fun hij ↦ hlt i j hij heq) (fun hji ↦ hlt j i hji heq.symm)

/-- Independent small shifts at every larger radius can be witnessed after at
most nine steps of taking critical orbit limits. -/
theorem exists_short_chain_hasSmallFrameBasis (hall : ∀ s > R, HasSmallFrameBasis n s p) :
    ∃ k ≤ 9, ∃ f : ℕ → ℂ, f 0 = p ∧ (∀ i < k, L (f i) (f (i + 1))) ∧
      HasSmallFrameBasis n R (f k) :=
  exists_short_chain htr hp (fun _ _ hb ↦ hb)
    ((forall_gt_hasSmallFrameBasis_iff_exists_reflTransGen_closure_orbit htr hp).mp hall)

/-- In the absence of independent small shifts in the intersection of the
larger orbit closures, every point there is reached in at most nine steps. -/
theorem exists_short_chain_of_mem_iInter_closure_orbit
    (hbase : ∀ x ∈ D, ¬ HasSmallFrameBasis n R x) (hz : z ∈ D) :
    ∃ k ≤ 9, ∃ f : ℕ → ℂ, f 0 = p ∧ (∀ i < k, L (f i) (f (i + 1))) ∧ f k = z := by
  have hn := order_ne_zero_of_nonempty ⟨_, infinite_GG_of_infinite_orbit hp⟩
  have hb : ∀ y, ReflTransGen L p y → ¬ HasSmallFrameBasis n R y :=
    fun y hy ↦ hbase y (mem_iInter_closure_orbit_of_reflTransGen hn hy)
  rw [iInter_closure_orbit_eq_reflTransGen_of_not_hasSmallFrameBasis htr hp hb] at hz
  exact exists_short_chain htr hp (P := fun y ↦ y = z) (fun y hy h ↦ (hb y hy h).elim)
    ⟨z, hz, rfl⟩

end TDCSG.CriticalRadius

end
