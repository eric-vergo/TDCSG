/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TDCSG.CriticalRadius.CosetWalk
public import TDCSG.CriticalRadius.RestrictedOrbit
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.CriticalRadius.FrameThreshold
import TDCSG.CriticalRadius.LineWalk
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Infinite normalized switch walks

An infinite matching two-disk group admits a walk of pulled-back disk centres in a single
closed disk. Each edge carries the physical disk labels, so the change of normalized centre
records a valid switch between the two physical disks.
-/

@[expose] public section

open Complex Metric Polynomial Relation Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- A point that reaches infinitely many vertices in a finitely branching relation starts
an infinite injective walk. -/
theorem SwitchWalk.exists_injective_walk {α : Type*} {R : α → α → Prop} {x : α}
    (hfinite : ∀ x, {y | R x y}.Finite) (hinfinite : {y | ReflTransGen R x y}.Infinite) :
    ∃ f : ℕ → α, f 0 = x ∧ Function.Injective f ∧ ∀ i, R (f i) (f (i + 1)) := by
  classical
  let reach (S : Set α) (x : α) : Set α := {y | ReflTransGen (fun v w ↦ R v w ∧ w ∈ S) x y}
  have hnext (S : Set α) (x : α) (hx : (reach S x).Infinite) :
      ∃ y ∈ S \ {x}, R x y ∧ (reach (S \ {x}) y).Infinite := by
    let N := {y | R x y ∧ y ∈ S \ {x}}
    have hN : N.Finite := (hfinite x).subset fun _ hy ↦ hy.1
    -- A path to a point other than x can be followed from its last exit from x.
    have hsub : reach S x ⊆ insert x (⋃ y ∈ N, reach (S \ {x}) y) := by
      intro z hz
      change ReflTransGen (fun v w ↦ R v w ∧ w ∈ S) x z at hz
      induction hz with
      | refl => exact mem_insert _ _
      | @tail v w _ hvw ih =>
        by_cases hw : w = x
        · exact mem_insert_iff.2 (.inl hw)
        have hw' : w ∈ S \ {x} := ⟨hvw.2, hw⟩
        apply mem_insert_of_mem
        rcases mem_insert_iff.1 ih with rfl | hv
        · exact mem_iUnion₂.2 ⟨w, ⟨hvw.1, hw'⟩, ReflTransGen.refl⟩
        · obtain ⟨y, hy, hyv⟩ := mem_iUnion₂.1 hv
          exact mem_iUnion₂.2 ⟨y, hy, ReflTransGen.tail hyv ⟨hvw.1, hw'⟩⟩
    by_contra h
    refine hx (((hN.biUnion fun y hy ↦ ?_).insert x).subset hsub)
    exact not_infinite.1 fun hinf ↦ h ⟨y, hy.2, hy.1, hinf⟩
  let State := {v : α × Set α // v.1 ∈ v.2 ∧ (reach v.2 v.1).Infinite}
  have hstep (v : State) : ∃ w : State, R v.1.1 w.1.1 ∧ w.1.2 = v.1.2 \ {v.1.1} := by
    obtain ⟨y, hy, hxy, hinf⟩ := hnext v.1.2 v.1.1 v.2.2
    exact ⟨⟨(y, v.1.2 \ {v.1.1}), hy, hinf⟩, hxy, rfl⟩
  choose next hR hset using hstep
  have hstart : (reach univ x).Infinite :=
    hinfinite.mono fun y hy ↦ ReflTransGen.mono (fun _ _ hr ↦ ⟨hr, mem_univ _⟩) x y hy
  let v : ℕ → State := Nat.rec ⟨(x, univ), mem_univ _, hstart⟩ (fun _ w ↦ next w)
  let S (i : ℕ) : Set α := (v i).1.2
  have hS (i : ℕ) : S (i + 1) = S i \ {(v i).1.1} := hset (v i)
  have hmono : Antitone S := antitone_nat_of_succ_le fun i ↦ by
    rw [hS]
    exact sdiff_subset
  have hne {i j : ℕ} (hij : i < j) : (v i).1.1 ≠ (v j).1.1 := by
    intro he
    have hm := hmono hij (v j).2.1
    rw [hS, ← he] at hm
    exact hm.2 rfl
  refine ⟨fun i ↦ (v i).1.1, rfl, ?_, fun i ↦ hR (v i)⟩
  intro i j he
  exact le_antisymm (le_of_not_gt fun h ↦ hne h he.symm) (le_of_not_gt fun h ↦ hne h he)

open CosetWalk (DiskCenter switch_eval_mem_orbit)

/-- An active pair of pulled-back and physical disk centres within the given coset cover. -/
def SwitchWalk.CosetVertex (p : ℂ) (r : ℝ) (A : Finset ℂ) (H : AddSubgroup ℂ)
    (v : ℂ × ℂ) : Prop :=
  dist p v.1 ≤ r ∧ v.2 ∈ DiskCenter ∧ ∃ b ∈ A, v.1 - b ∈ H

/-- The switch relation on active pairs within the given coset cover. -/
def SwitchWalk.cosetAdj (n : ℕ) (p : ℂ) (r : ℝ) (A : Finset ℂ) (H : AddSubgroup ℂ)
    (v w : ℂ × ℂ) : Prop :=
  CosetVertex p r A H v ∧ CosetVertex p r A H w ∧
    ∃ k : ℕ, Letter.factor n .a ^ k * (w.1 - v.1) = w.2 - v.2

private abbrev SwitchVertex (p : ℂ) (r : ℝ) :=
  {a : ℂ // dist p a ≤ r} × DiskCenter

private def switchAdj (n : ℕ) {p : ℂ} {r : ℝ} (u v : SwitchVertex p r) : Prop :=
  ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * ((v.1 : ℂ) - (u.1 : ℂ)) =
    (v.2 : ℂ) - (u.2 : ℂ)

private theorem factor_pow_mem_nthRootsFinset {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    Letter.factor n .a ^ k ∈ nthRootsFinset n (1 : ℂ) := by
  have hq : Letter.factor n .a ^ n = 1 := exp_rotationAngle_pow_self hn
  exact (mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2
    (by rw [pow_right_comm, hq, one_pow])

/-- At a nonzero order, a switch from a fixed pair of centres has finitely many targets. -/
theorem SwitchWalk.finite_targets {n : ℕ} (hn : n ≠ 0) (u : ℂ × ℂ) :
    {v : ℂ × ℂ | v.2 ∈ DiskCenter ∧
      ∃ k : ℕ, Letter.factor n .a ^ k * (v.1 - u.1) = v.2 - u.2}.Finite := by
  let q := Letter.factor n .a
  let g (t : DiskCenter × ↥(nthRootsFinset n (1 : ℂ))) : ℂ × ℂ :=
    (u.1 + ((t.1 : ℂ) - u.2) / (t.2 : ℂ), t.1)
  refine (finite_range g).subset ?_
  rintro v ⟨hc, k, hk⟩
  have hroot := factor_pow_mem_nthRootsFinset hn k
  refine ⟨(⟨v.2, hc⟩, ⟨q ^ k, hroot⟩), Prod.ext ?_ rfl⟩
  have hq : q ^ k ≠ 0 := ne_zero_of_mem_nthRootsFinset one_ne_zero hroot
  change u.1 + (v.2 - u.2) / q ^ k = v.1
  rw [← hk, mul_div_cancel_left₀ _ hq, add_sub_cancel]

private theorem finite_switchAdj {n : ℕ} {p : ℂ} {r : ℝ} (hn : n ≠ 0)
    (u : SwitchVertex p r) : {v | switchAdj n u v}.Finite := by
  let f (v : SwitchVertex p r) : ℂ × ℂ := (v.1, v.2)
  refine Finite.of_finite_image (f := f)
    ((SwitchWalk.finite_targets hn (f u)).subset ?_) (fun v _ w _ h ↦ ?_)
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨v.2.2, hv⟩
  · exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- At a nonzero order, the switch equation allows only finitely many displacements. -/
theorem finite_range_switch_displacement {n : ℕ} {a c : ℕ → ℂ} (hn : n ≠ 0)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    (range fun i ↦ a (i + 1) - a i).Finite := by
  let Q := ↥(nthRootsFinset n (1 : ℂ))
  let f (v : DiskCenter × DiskCenter × Q) : ℂ := ((v.1 : ℂ) - (v.2.1 : ℂ)) / v.2.2
  refine (finite_range f).subset ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨k, hk⟩ := hstep i
  let q := Letter.factor n .a ^ k
  have hq := factor_pow_mem_nthRootsFinset hn k
  refine ⟨(⟨c (i + 1), hcenter (i + 1)⟩, ⟨c i, hcenter i⟩, ⟨q, hq⟩), ?_⟩
  change (c (i + 1) - c i) / q = a (i + 1) - a i
  change q * (a (i + 1) - a i) = c (i + 1) - c i at hk
  rw [← hk, mul_div_cancel_left₀ _ (ne_zero_of_mem_nthRootsFinset one_ne_zero hq)]

/-- An infinite-range switch walk admits an injective walk on its visited pairs of
pulled-back and physical disk centres. -/
theorem exists_injective_switch_walk_in_range {n : ℕ} {p : ℂ} {r : ℝ} {a c : ℕ → ℂ}
    (hn : n ≠ 0) (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    ∃ a' c' : ℕ → ℂ, Function.Injective (fun i ↦ (a' i, c' i)) ∧
      range (fun i ↦ (a' i, c' i)) ⊆ range (fun i ↦ (a i, c i)) ∧
      (∀ i, ∃ k : ℕ,
        exp (-(2 * π * I / n)) ^ k * (a' (i + 1) - a' i) = c' (i + 1) - c' i) := by
  let v (i : ℕ) : SwitchVertex p r := (⟨a i, hactive i⟩, ⟨c i, hcenter i⟩)
  let R (u w : SwitchVertex p r) := switchAdj n u w ∧ u ∈ range v ∧ w ∈ range v
  have hreach (i : ℕ) : ReflTransGen R (v 0) (v i) := by
    induction i with
    | zero => exact ReflTransGen.refl
    | succ i ih => exact ih.tail ⟨hstep i, mem_range_self i, mem_range_self (i + 1)⟩
  have hR : {w | ReflTransGen R (v 0) w}.Infinite := by
    intro hfin
    apply hinf ((hfin.image (fun w ↦ (w.1 : ℂ))).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, hreach i, rfl⟩
  obtain ⟨w, _, hwinj, hw⟩ := SwitchWalk.exists_injective_walk
    (fun x ↦ (finite_switchAdj hn x).subset fun y hy ↦ hy.1) hR
  let a' (i : ℕ) : ℂ := (w i).1
  let c' (i : ℕ) : ℂ := (w i).2
  refine ⟨a', c', ?_, ?_, fun i ↦ (hw i).1⟩
  · intro i j hij
    exact hwinj (Prod.ext (Subtype.ext (congrArg Prod.fst hij))
      (Subtype.ext (congrArg Prod.snd hij)))
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := (hw i).2.1
    exact ⟨j, congrArg (fun t : SwitchVertex p r ↦ ((t.1 : ℂ), (t.2 : ℂ))) hj⟩

private theorem mem_diskUnion_of_infinite_orbit {n : ℕ} {r : ℝ} {p : ℂ}
    (hp : (orbit n n r r p).Infinite) : p ∈ diskUnion r r := by
  by_contra h
  refine hp ((finite_singleton p).subset ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact mem_singleton_iff.2 (apply_eq_of_notMem_diskUnion hg h)

/-- A point with an infinite orbit belongs to at least one of the two disks. -/
theorem SwitchWalk.exists_active_center_of_infinite_orbit {n : ℕ} {r : ℝ} {p : ℂ}
    (hp : (orbit n n r r p).Infinite) :
    ∃ c : DiskCenter, dist p (c : ℂ) ≤ r := by
  rcases mem_diskUnion_of_infinite_orbit hp with h | h
  · exact ⟨⟨leftCenter, by simp⟩, mem_closedBall.1 h⟩
  · exact ⟨⟨rightCenter, by simp⟩, mem_closedBall.1 h⟩

private def switchEvaluatesIn (n : ℕ) {p : ℂ} {r : ℝ} (K : Set ℂ)
    (v : SwitchVertex p r) : Prop :=
  ∃ k : ℕ, (v.2 : ℂ) + Letter.factor n .a ^ k * (p - (v.1 : ℂ)) ∈ K

private theorem exists_infinite_switch_reach {n : ℕ} {r : ℝ} {p : ℂ} {K : Set ℂ}
    (hn : n ≠ 0) (hp : (restrictedOrbit n r K p).Infinite) :
    ∃ u : SwitchVertex p r, (u.1 : ℂ) = (u.2 : ℂ) ∧
      {v | ReflTransGen (fun v w ↦ switchAdj n v w ∧ switchEvaluatesIn n K w) u v}.Infinite := by
  obtain ⟨c, hc⟩ := SwitchWalk.exists_active_center_of_infinite_orbit
    (hp.mono (restrictedOrbit_subset_orbit n r K p))
  let u : SwitchVertex p r := (⟨c, hc⟩, c)
  refine ⟨u, rfl, fun hfin ↦ hp ?_⟩
  let q := Letter.factor n .a
  let f (t : SwitchVertex p r × ℂ) : ℂ := (t.1.2 : ℂ) + t.2 * (p - (t.1.1 : ℂ))
  have hroot : (range fun k : ℕ ↦ q ^ k).Finite := by
    refine (Finset.finite_toSet (nthRootsFinset n (1 : ℂ))).subset ?_
    rintro _ ⟨k, rfl⟩
    exact factor_pow_mem_nthRootsFinset hn k
  refine ((hfin.prod hroot).image f).subset fun x hx ↦ ?_
  change RestrictedReach n r K p x at hx
  induction hx with
  | self =>
    exact ⟨(u, 1), ⟨ReflTransGen.refl, ⟨0, pow_zero q⟩⟩, by simp [f, u]⟩
  | @step x d hx hd hxd _ ih =>
    obtain ⟨⟨v, _⟩, ⟨hv, ⟨k, rfl⟩⟩, rfl⟩ := ih
    let b := (v.1 : ℂ) + (d - (v.2 : ℂ)) / q ^ k
    have hq : q ^ k ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
    have he : q ^ k * (b - (v.1 : ℂ)) = d - (v.2 : ℂ) := by
      dsimp only [b]
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hq]
    have heval : f (v, q ^ k) = d + q ^ k * (p - b) := by
      dsimp only [f]
      linear_combination he
    have hb : dist p b ≤ r := by
      rw [heval, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
        norm_pow, Letter.norm_factor, one_pow, one_mul] at hxd
      exact (dist_eq_norm p b).trans_le hxd
    let w : SwitchVertex p r := (⟨b, hb⟩, ⟨d, hd⟩)
    have hw : switchEvaluatesIn n K w := ⟨k, heval ▸ hx.mem⟩
    refine ⟨(w, q ^ (k + 1)), ⟨ReflTransGen.tail hv ⟨⟨k, he⟩, hw⟩, ⟨k + 1, rfl⟩⟩, ?_⟩
    rw [heval]
    change d + q ^ (k + 1) * (p - b) = d + q * (d + q ^ k * (p - b) - d)
    simp only [pow_succ', add_sub_cancel_left, mul_assoc]

/-- A seed with an infinite restricted orbit admits an infinite-range normalized switch walk.
Every vertex evaluates to a point of the restriction set at some phase of the rotation. -/
theorem SwitchWalk.exists_of_infinite_restrictedOrbit {n : ℕ} {r : ℝ} {p : ℂ} {K : Set ℂ}
    (hn : n ≠ 0) (hp : (restrictedOrbit n r K p).Infinite) :
    ∃ a c : ℕ → ℂ, a 0 = c 0 ∧ (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      (∀ i, c (i + 1) ≠ c i) ∧
      ∀ i, ∃ z ∈ nthRootsFinset n (1 : ℂ), c i + z * (p - a i) ∈ K := by
  obtain ⟨u, hu₀, hu⟩ := exists_infinite_switch_reach hn hp
  obtain ⟨v, hv₀, hvinj, hv⟩ := SwitchWalk.exists_injective_walk
    (fun x ↦ (finite_switchAdj hn x).subset fun _ hy ↦ hy.1) hu
  let a (i : ℕ) : ℂ := (v i).1
  let c (i : ℕ) : ℂ := (v i).2
  refine ⟨a, c, ?_, ?_, fun i ↦ (v i).2.2, fun i ↦ (v i).1.2, fun i ↦ (hv i).1, ?_, ?_⟩
  · change ((v 0).1 : ℂ) = ((v 0).2 : ℂ)
    rwa [hv₀]
  · intro ha
    let f (u : SwitchVertex p r) : ℂ × DiskCenter := (u.1, u.2)
    have hf : (f '' range v).Finite := (ha.prod (Set.toFinite (univ : Set DiskCenter))).subset
      (by
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨mem_range_self i, mem_univ _⟩)
    apply infinite_range_of_injective hvinj (hf.of_finite_image ?_)
    intro u _ w _ h
    change ((u.1 : ℂ), u.2) = ((w.1 : ℂ), w.2) at h
    obtain ⟨ha, hc⟩ := Prod.mk.inj h
    exact Prod.ext (Subtype.ext ha) hc
  · intro i hc
    obtain ⟨k, hk⟩ := (hv i).1
    change exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i at hk
    rw [hc, sub_self] at hk
    have hq : exp (-(2 * π * I / n)) ^ k ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
    have ha : a (i + 1) = a i := sub_eq_zero.1 ((mul_eq_zero.1 hk).resolve_left hq)
    exact Nat.succ_ne_self i (hvinj (Prod.ext (Subtype.ext ha) (Subtype.ext hc)))
  · intro i
    have hi : switchEvaluatesIn n K (v i) := by
      cases i with
      | zero =>
        refine ⟨0, ?_⟩
        rw [hv₀, pow_zero, one_mul, hu₀, add_sub_cancel]
        exact RestrictedReach.seed_mem hp.nonempty.choose_spec
      | succ i => exact (hv i).2
    obtain ⟨k, hk⟩ := hi
    exact ⟨_, factor_pow_mem_nthRootsFinset hn k, hk⟩

/-- A seed with an infinite orbit admits a normalized switch walk starting at an active
physical centre, with infinitely many pulled-back centres and a switch at every step. -/
theorem exists_infinite_switch_walk_of_infinite_orbit {n : ℕ} {r : ℝ} {p : ℂ} (hn : n ≠ 0)
    (hp : (orbit n n r r p).Infinite) :
    ∃ a c : ℕ → ℂ, a 0 = c 0 ∧ (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      ∀ i, c (i + 1) ≠ c i := by
  rw [← restrictedOrbit_diskUnion_eq_orbit hn (mem_diskUnion_of_infinite_orbit hp)] at hp
  obtain ⟨a, c, hzero, ha, hc, hactive, hstep, hswitch, _⟩ :=
    SwitchWalk.exists_of_infinite_restrictedOrbit hn hp
  exact ⟨a, c, hzero, ha, hc, hactive, hstep, hswitch⟩

/-- An infinite matching two-disk group admits a normalized walk with infinitely many
pulled-back centres and a change of physical disk centre at every step. -/
theorem exists_infinite_switch_walk_of_infinite_GG {n : ℕ} {r : ℝ} (hn : n ≠ 0)
    (hinf : Infinite (GG n n r r)) :
    ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ r) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      ∀ i, c (i + 1) ≠ c i := by
  obtain ⟨p, hp⟩ := infinite_GG_iff_exists_infinite_orbit.1 hinf
  obtain ⟨a, c, _, ha, hc, hactive, hstep, hswitch⟩ :=
    exists_infinite_switch_walk_of_infinite_orbit hn hp
  exact ⟨p, a, c, ha, hc, hactive, hstep, hswitch⟩

/-- The matching two-disk group is infinite exactly when a normalized switch walk visits
infinitely many pulled-back disk centres. -/
theorem infinite_GG_iff_exists_infinite_switch_walk {n : ℕ} {r : ℝ} (hn : n ≠ 0) :
    Infinite (GG n n r r) ↔
      ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
        (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
        (∀ i, dist p (a i) ≤ r) ∧
        (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) := by
  constructor
  · intro hinf
    obtain ⟨p, a, c, ha, hc, hactive, hstep, _⟩ :=
      exists_infinite_switch_walk_of_infinite_GG hn hinf
    exact ⟨p, a, c, ha, hc, hactive, hstep⟩
  · rintro ⟨p, a, c, ha, hc, hactive, hstep⟩
    let f (i : ℕ) := c i + (p - a i)
    have hmem (i : ℕ) : f i ∈ orbit n n r r (f 0) := by
      induction i with
      | zero => exact mem_orbit_self _ _ _ _ _
      | succ i ih =>
        obtain ⟨k, hk⟩ := hstep i
        rw [← orbit_eq_of_mem ih]
        exact switch_eval_mem_orbit (hc i) (hc (i + 1)) (hactive i) (hactive (i + 1)) hk
    apply infinite_GG_of_infinite_orbit (p := f 0)
    intro hfin
    let g (t : ℂ × ℂ) := t.1 + p - t.2
    refine ha ((((finite_singleton rightCenter).insert leftCenter).prod hfin).image g |>.subset ?_)
    rintro _ ⟨i, rfl⟩
    refine ⟨(c i, f i), ⟨hc i, hmem i⟩, ?_⟩
    dsimp [f, g]
    ring

/-- Every nonempty set of infinite-group radii admits an infinite-range normalized switch walk
at its critical radius. -/
theorem exists_infinite_switch_walk_criticalRadius {n : ℕ} (hn : (infiniteRadii n).Nonempty) :
    ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ criticalRadius n) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :=
  (infinite_GG_iff_exists_infinite_switch_walk (order_ne_zero_of_nonempty hn)).1
    (mem_infiniteRadii.1 (criticalRadius_mem_infiniteRadii hn))

/-- The centres visit infinitely many cosets exactly when no finite set of representatives
covers them. -/
theorem infinite_coset_range_iff_not_finite_cover (H : AddSubgroup ℂ) (a : ℕ → ℂ) :
    (range fun i ↦ (a i : ℂ ⧸ H)).Infinite ↔
      ¬ ∃ A : Finset ℂ, ∀ i, ∃ b ∈ A, ∃ z : H, a i = b + (z : ℂ) := by
  classical
  constructor
  · rintro hinf ⟨A, hA⟩
    refine hinf ((A.finite_toSet.image fun b : ℂ ↦ (b : ℂ ⧸ H)).subset ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨b, hb, z, he⟩ := hA i
    have hsub : a i - b ∈ H := by simpa only [he, add_sub_cancel_left] using z.2
    exact ⟨b, hb, (QuotientAddGroup.eq_iff_sub_mem.2 hsub).symm⟩
  · intro h hfin
    choose b hb using fun x : ℂ ⧸ H ↦ QuotientAddGroup.mk_surjective x
    apply h
    refine ⟨hfin.toFinset.image b, fun i ↦ ?_⟩
    let q : ℂ ⧸ H := a i
    have hq : q ∈ hfin.toFinset := hfin.mem_toFinset.2 (mem_range_self i)
    have hsub : a i - b q ∈ H := QuotientAddGroup.eq_iff_sub_mem.1 (hb q).symm
    exact ⟨b q, Finset.mem_image.2 ⟨q, hq, rfl⟩, ⟨a i - b q, hsub⟩,
      (add_sub_cancel _ _).symm⟩

/-- If the critical radius is nonalgebraic, every infinite-range switch walk at that
radius visits infinitely many cosets of each dense subgroup with a proper integer height. -/
theorem infinite_coset_range_of_not_isAlgebraic_criticalRadius {n : ℕ}
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (H : AddSubgroup ℂ) (h : H →+ ℤ) (hdense : Dense (H : Set ℂ))
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    (range fun i ↦ (a i : ℂ ⧸ H)).Infinite := by
  have hn : n ≠ 0 := by
    intro hzero
    exact hr (isAlgebraic_criticalRadius_of_mem_small_orders (by simp [hzero]))
  apply (infinite_coset_range_iff_not_finite_cover H a).2
  rintro ⟨A, hA⟩
  exact hr (isAlgebraic_criticalRadius_of_coset_walk hn A H h hdense hproper
    hinf hA hcenter hactive hstep)

/-- Any nonalgebraic critical radius admits a switch walk witnessing infinitely many cosets
simultaneously for every dense subgroup with a proper integer height. -/
theorem exists_infinite_switch_walk_of_not_isAlgebraic_criticalRadius {n : ℕ}
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ criticalRadius n) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      ∀ (H : AddSubgroup ℂ) (h : H →+ ℤ), Dense (H : Set ℂ) →
        (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) →
        (range fun i ↦ (a i : ℂ ⧸ H)).Infinite := by
  have hn : (infiniteRadii n).Nonempty := by
    by_contra h
    exact hr (isAlgebraic_criticalRadius_of_not_nonempty h)
  obtain ⟨p, a, c, hinf, hcenter, hactive, hstep⟩ :=
    exists_infinite_switch_walk_criticalRadius hn
  refine ⟨p, a, c, hinf, hcenter, hactive, hstep, fun H h hdense hproper ↦ ?_⟩
  exact infinite_coset_range_of_not_isAlgebraic_criticalRadius hr H h hdense hproper
    hinf hcenter hactive hstep

/-- At a nonalgebraic critical radius, every infinite-range switch walk visits infinitely
many cosets of every subgroup with a proper integer height. -/
theorem infinite_coset_range_of_not_isAlgebraic_criticalRadius_of_proper_height {n : ℕ}
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n))
    (H : AddSubgroup ℂ) (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    (range fun i ↦ (a i : ℂ ⧸ H)).Infinite := by
  have hn : n ≠ 0 := by
    intro hzero
    exact hr (isAlgebraic_criticalRadius_of_mem_small_orders (by simp [hzero]))
  apply (infinite_coset_range_iff_not_finite_cover H a).2
  rintro ⟨A, hA⟩
  exact hr (isAlgebraic_criticalRadius_of_finite_coset_cover hn A H h hproper
    hinf hA hcenter hactive hstep)

/-- A nonalgebraic critical radius admits one switch walk that visits infinitely many
cosets of every subgroup with a proper integer height. -/
theorem exists_infinite_switch_walk_of_not_isAlgebraic_criticalRadius_with_proper_height {n : ℕ}
    (hr : ¬ IsAlgebraic ℚ (criticalRadius n)) :
    ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist p (a i) ≤ criticalRadius n) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      ∀ (H : AddSubgroup ℂ) (h : H →+ ℤ),
        (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) →
        (range fun i ↦ (a i : ℂ ⧸ H)).Infinite := by
  obtain ⟨p, a, c, hinf, hcenter, hactive, hstep, _⟩ :=
    exists_infinite_switch_walk_of_not_isAlgebraic_criticalRadius hr
  exact ⟨p, a, c, hinf, hcenter, hactive, hstep, fun H h hproper ↦
    infinite_coset_range_of_not_isAlgebraic_criticalRadius_of_proper_height hr H h hproper
      hinf hcenter hactive hstep⟩

end TDCSG.CriticalRadius

end
