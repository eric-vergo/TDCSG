/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CosetThreshold
public import TDCSG.CriticalRadius.OrbitSphere
public import TDCSG.ForMathlib.LagDisplacements
import Mathlib.Tactic.Abel
import TDCSG.CriticalRadius.PrefixThresholdEquivalence
import TDCSG.CriticalRadius.SmallDifferenceWalk
import TDCSG.CriticalRadius.TransverseCompression

/-!
# Switch walks with bounded lag displacements

At nonzero order, bounding the number of displacements on a set of lags of positive upper
density is equivalent to bounding it on every lag. The same criteria work for
the physical evaluation points. Such a walk with infinite range yields a bounded
coset witness at the same radius.
-/

@[expose] public section

open Complex Set
open scoped Finset Pointwise Real

namespace TDCSG

/-- For some `C`, the set of lags with at most `C` displacements has positive upper density.
The integer `K` gives a lower bound `1 / K` for the proportion of such lags in arbitrarily
long initial intervals. -/
def HasBoundedLagDisplacementsOnDenseLags {G : Type*} [AddCommGroup G] (a : ℕ → G) :
    Prop :=
  ∃ C K : ℕ, ∀ m : ℕ, ∃ N ≥ m, ∃ J : Finset ℕ,
    J ⊆ Finset.range (N + 1) ∧
      (∀ j ∈ J, (lagDisplacements a j).Finite ∧ (lagDisplacements a j).ncard ≤ C) ∧
      N + 1 ≤ K * #J

private theorem hasBoundedLagDisplacements_iff_onDenseLags {G : Type*} [AddCommGroup G]
    {a : ℕ → G} (hfinite : (lagDisplacements a 1).Finite) :
    HasBoundedLagDisplacements a ↔ HasBoundedLagDisplacementsOnDenseLags a := by
  rw [hasBoundedLagDisplacements_iff_exists_dense_lags hfinite]
  constructor
  · rintro ⟨C, K, h⟩
    refine ⟨C, K, fun m ↦ ?_⟩
    obtain ⟨N, hN, J, hJ, hcard, hsize⟩ := h m
    exact ⟨N, hN, J, hJ, fun j hj ↦ ⟨finite_lagDisplacements hfinite j, hcard j hj⟩, hsize⟩
  · rintro ⟨C, K, h⟩
    refine ⟨C, K, fun m ↦ ?_⟩
    obtain ⟨N, hN, J, hJ, hcard, hsize⟩ := h m
    exact ⟨N, hN, J, hJ, fun j hj ↦ (hcard j hj).2, hsize⟩

namespace CriticalRadius

/-- A radius admits a switch walk with infinitely many pulled-back centres and uniformly
bounded numbers of displacements at each lag. Consecutive states may coincide. -/
def HasBoundedLagWalk (n : ℕ) (r : ℝ) : Prop :=
  ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
    (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, dist p (a i) ≤ r) ∧
    (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
    HasBoundedLagDisplacements a

/-- At nonzero order, a switch walk needs a uniform bound only on a positive upper density
of lags. -/
theorem SwitchWalk.hasBoundedLagDisplacements_iff_dense_lags {n : ℕ} (hn : n ≠ 0)
    {a c : ℕ → ℂ} (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    HasBoundedLagDisplacements a ↔ HasBoundedLagDisplacementsOnDenseLags a :=
  hasBoundedLagDisplacements_iff_onDenseLags (finite_range_switch_displacement hn hcenter hstep)

private theorem finite_card_lagDisplacements_eval {p : ℂ} {a c : ℕ → ℂ} {S : Set ℂ}
    (hS : S.Finite) (hcenter : ∀ i, c i ∈ S) {j : ℕ} (hj : (lagDisplacements a j).Finite) :
    (lagDisplacements (fun i ↦ c i + p - a i) j).Finite ∧
      (lagDisplacements (fun i ↦ c i + p - a i) j).ncard ≤
        (S - S).ncard * (lagDisplacements a j).ncard := by
  have hsub : lagDisplacements (fun i ↦ c i + p - a i) j ⊆ (S - S) - lagDisplacements a j := by
    rintro _ ⟨i, rfl⟩
    have heq : c (i + j) + p - a (i + j) - (c i + p - a i) =
        (c (i + j) - c i) - (a (i + j) - a i) := by abel
    change c (i + j) + p - a (i + j) - (c i + p - a i) ∈ (S - S) - lagDisplacements a j
    rw [heq]
    exact Set.sub_mem_sub (Set.sub_mem_sub (hcenter _) (hcenter _)) (mem_range_self i)
  have htarget := (hS.sub hS).sub hj
  exact ⟨htarget.subset hsub,
    (Set.ncard_le_ncard hsub htarget).trans (Set.ncard_image2_le (hS.sub hS) hj)⟩

/-- A uniform lag bound for pulled-back centres is equivalent to one for the physical
evaluation points. -/
theorem SwitchWalk.hasBoundedLagDisplacements_iff_eval {p : ℂ} {a c : ℕ → ℂ}
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) :
    HasBoundedLagDisplacements a ↔ HasBoundedLagDisplacements (fun i ↦ c i + p - a i) := by
  let S : Set ℂ := {leftCenter, rightCenter}
  have hS : S.Finite := (finite_singleton rightCenter).insert leftCenter
  have transfer (b : ℕ → ℂ) (hb : HasBoundedLagDisplacements b) :
      HasBoundedLagDisplacements (fun i ↦ c i + p - b i) := by
    obtain ⟨C, hC⟩ := hb
    refine ⟨(S - S).ncard * C, fun j ↦ ?_⟩
    obtain ⟨hfinite, hcard⟩ :=
      finite_card_lagDisplacements_eval (p := p) hS hcenter (hC j).1
    exact ⟨hfinite, hcard.trans (Nat.mul_le_mul_left _ (hC j).2)⟩
  refine ⟨transfer a, fun h ↦ ?_⟩
  have heval : (fun i ↦ c i + p - (c i + p - a i)) = a := by
    funext i
    abel
  rw [← heval]
  exact transfer _ h

/-- At nonzero order, a switch walk has uniformly bounded numbers of displacements at
each lag exactly when its physical evaluation points have a uniform bound on a set of
lags of positive upper density. -/
theorem SwitchWalk.hasBoundedLagDisplacements_iff_dense_eval_lags {n : ℕ} (hn : n ≠ 0)
    {p : ℂ} {a c : ℕ → ℂ} (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) :
    HasBoundedLagDisplacements a ↔
      HasBoundedLagDisplacementsOnDenseLags (fun i ↦ c i + p - a i) := by
  have hS : ({leftCenter, rightCenter} : Set ℂ).Finite :=
    (finite_singleton rightCenter).insert leftCenter
  have hfinite : (lagDisplacements a 1).Finite := finite_range_switch_displacement hn hcenter hstep
  have heval := (finite_card_lagDisplacements_eval (p := p) hS hcenter hfinite).1
  exact (SwitchWalk.hasBoundedLagDisplacements_iff_eval hcenter).trans
    (hasBoundedLagDisplacements_iff_onDenseLags heval)

/-- An infinite-range switch walk needs a uniform lag bound only on a positive upper
density of lags to witness `HasBoundedLagWalk`. -/
theorem hasBoundedLagWalk_iff_exists_dense_lags {n : ℕ} (hn : n ≠ 0) {r : ℝ} :
    HasBoundedLagWalk n r ↔
      ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
        (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, dist p (a i) ≤ r) ∧
        (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
        HasBoundedLagDisplacementsOnDenseLags a := by
  constructor <;> rintro ⟨p, a, c, hinf, hcenter, hactive, hstep, hbound⟩ <;>
    refine ⟨p, a, c, hinf, hcenter, hactive, hstep, ?_⟩
  · exact (SwitchWalk.hasBoundedLagDisplacements_iff_dense_lags hn hcenter hstep).mp hbound
  · exact (SwitchWalk.hasBoundedLagDisplacements_iff_dense_lags hn hcenter hstep).mpr hbound

/-- A uniform bound on physical evaluation displacements witnesses `HasBoundedLagWalk`
on the same switch walk. -/
theorem hasBoundedLagWalk_iff_exists_bounded_eval_lags {n : ℕ} {r : ℝ} :
    HasBoundedLagWalk n r ↔
      ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
        (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, dist p (a i) ≤ r) ∧
        (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
        HasBoundedLagDisplacements (fun i ↦ c i + p - a i) := by
  constructor <;> rintro ⟨p, a, c, hinf, hcenter, hactive, hstep, hbound⟩ <;>
    refine ⟨p, a, c, hinf, hcenter, hactive, hstep, ?_⟩
  · exact (SwitchWalk.hasBoundedLagDisplacements_iff_eval hcenter).mp hbound
  · exact (SwitchWalk.hasBoundedLagDisplacements_iff_eval hcenter).mpr hbound

/-- A uniform bound on physical evaluation displacements on a positive upper density
of lags witnesses `HasBoundedLagWalk` on the same switch walk. -/
theorem hasBoundedLagWalk_iff_exists_dense_eval_lags {n : ℕ} (hn : n ≠ 0) {r : ℝ} :
    HasBoundedLagWalk n r ↔
      ∃ (p : ℂ) (a c : ℕ → ℂ), (range a).Infinite ∧
        (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧ (∀ i, dist p (a i) ≤ r) ∧
        (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
        HasBoundedLagDisplacementsOnDenseLags (fun i ↦ c i + p - a i) := by
  constructor <;> rintro ⟨p, a, c, hinf, hcenter, hactive, hstep, hbound⟩ <;>
    refine ⟨p, a, c, hinf, hcenter, hactive, hstep, ?_⟩
  · exact (SwitchWalk.hasBoundedLagDisplacements_iff_dense_eval_lags hn hcenter hstep).mp hbound
  · exact (SwitchWalk.hasBoundedLagDisplacements_iff_dense_eval_lags hn hcenter hstep).mpr hbound

/-- An infinite-range switch walk with uniformly bounded lag displacement counts yields
bounded coset prefixes at the same radius. -/
theorem mem_boundedCosetRadii_of_hasBoundedLagWalk {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    (hwalk : HasBoundedLagWalk n r) : r ∈ boundedCosetRadii n := by
  classical
  obtain ⟨p, a, c, hinf, hcenter, hactive, hstep, C, hC⟩ := hwalk
  have hheight (i : ℕ) : |((i + 1 : ℕ) : ℤ) - (i : ℤ)| ≤ (1 : ℤ) := by simp
  obtain ⟨H, h, d, w, B, hproper, hcover⟩ :=
    exists_height_projection_of_small_difference_extensions (b := fun i ↦ (i : ℤ))
      (L := 1) (C := 2 * C + 1) hinf hheight
      (fun _ hT ↦ exists_small_difference_extension_of_lagDisplacements hC hT)
  obtain ⟨p', a', c', A', H', h', hproper', hinj, _, hcenter', hactive', hstep', _, hcover'⟩ :=
    exists_injective_switch_walk_with_finite_coset_cover_of_bounded_transverse_walk hn {a 0} H h w B
      (fun L R ↦ (hproper L R).subset fun _ hz ↦ ⟨hz.1, hz.2.2⟩)
      hinf (fun i ↦ ⟨a 0, Finset.mem_singleton_self _, hcover i⟩) hcenter hactive hstep
  exact mem_boundedCosetRadii_of_injective_switch_walk_with_finite_coset_cover
    A' H' h' hproper' hinj hcenter' hactive' hstep' hcover'

/-- A switch walk with infinite range and a uniform bound on a set of lags of positive
upper density yields bounded coset prefixes at the same radius. -/
theorem mem_boundedCosetRadii_of_switch_walk_with_dense_lags {n : ℕ} (hn : n ≠ 0)
    {p : ℂ} {a c : ℕ → ℂ} {r : ℝ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hbound : HasBoundedLagDisplacementsOnDenseLags a) : r ∈ boundedCosetRadii n :=
  mem_boundedCosetRadii_of_hasBoundedLagWalk hn
    ⟨p, a, c, hinf, hcenter, hactive, hstep,
      (SwitchWalk.hasBoundedLagDisplacements_iff_dense_lags hn hcenter hstep).mpr hbound⟩

/-- An infinite-range switch walk with uniformly bounded lag displacement counts at the
critical radius forces that radius to be algebraic. -/
theorem isAlgebraic_criticalRadius_of_hasBoundedLagWalk {n : ℕ} (hn : n ≠ 0)
    (hwalk : HasBoundedLagWalk n (criticalRadius n)) : IsAlgebraic ℚ (criticalRadius n) :=
  isAlgebraic_criticalRadius_of_mem_boundedCosetRadii
    (mem_boundedCosetRadii_of_hasBoundedLagWalk hn hwalk)

/-- At orders greater than two, attaining a uniform lag bound at the critical radius
bounds its rational degree by twice the degree of the rotation field. -/
theorem natDegree_minpoly_criticalRadius_le_two_mul_finrank_of_hasBoundedLagWalk
    {n : ℕ} (hn : 2 < n) (hwalk : HasBoundedLagWalk n (criticalRadius n)) :
    (minpoly ℚ (criticalRadius n)).natDegree ≤ 2 * Module.finrank ℚ (cyclotomicField n) :=
  natDegree_minpoly_criticalRadius_le_two_mul_finrank_of_mem_boundedCosetRadii hn
    (mem_boundedCosetRadii_of_hasBoundedLagWalk (by omega) hwalk)

end CriticalRadius
end TDCSG
