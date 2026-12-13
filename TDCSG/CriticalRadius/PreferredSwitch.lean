/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.RaySplit
import TDCSG.CriticalRadius.SplitTriangle
import TDCSG.ForMathlib.PreferredRay

/-!
# Preferred rays in the switch graph

An infinite switch walk gives a ray whose segments are shortest among paths with the same
endpoints. Among shortest paths, the ray minimizes the first displacement in a fixed order.
The graph may restrict the allowed pulled-back centres.
-/

@[expose] public section

open Complex Metric Relation Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- A switch between active states whose pulled-back centres lie in the allowed set. -/
def SwitchWalk.restrictedAdj (n : ℕ) (r : ℝ) (p : ℂ) (S : Set ℂ)
    (u v : ℂ × ℂ) : Prop :=
  (u.1 ∈ S ∧ dist p u.1 ≤ r ∧ u.2 ∈ CosetWalk.DiskCenter) ∧
    (v.1 ∈ S ∧ dist p v.1 ≤ r ∧ v.2 ∈ CosetWalk.DiskCenter) ∧
    ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (v.1 - u.1) = v.2 - u.2

/-- A ray that minimizes length and then first displacement on every segment. -/
structure IsPreferredSwitchRay (n : ℕ) (r : ℝ) (p : ℂ) (S : Set ℂ)
    (order : LinearOrder ℂ) (a c : ℕ → ℂ) : Prop extends IsSwitchRay n r p a c where
  /-- The pulled-back centres obey the graph restriction. -/
  mem_allowed (i : ℕ) : a i ∈ S
  /-- A competing path with the same endpoints is at least as long. In case of a tie
  its first displacement is at least that of the ray. -/
  preferred (i m k : ℕ) (y : ℕ → ℂ × ℂ)
      (hy : ∀ j < k, SwitchWalk.restrictedAdj n r p S (y j) (y (j + 1)))
      (h₀ : y 0 = (a i, c i)) (hk : y k = (a (i + m), c (i + m))) :
    m ≤ k ∧ (m = k → 0 < m → order.le (a (i + 1) - a i) ((y 1).1 - (y 0).1))

/-- An infinite switch walk in the allowed set starts a preferred ray at the same state. -/
theorem exists_preferred_switch_ray {n : ℕ} {r : ℝ} {p : ℂ} {S : Set ℂ} {a c : ℕ → ℂ}
    (hn : n ≠ 0) (order : LinearOrder ℂ) (hinf : (range a).Infinite)
    (hc : ∀ i, c i ∈ CosetWalk.DiskCenter) (ha : ∀ i, dist p (a i) ≤ r)
    (hs : ∀ i, a i ∈ S)
    (hstep : ∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) =
      c (i + 1) - c i) :
    ∃ b d : ℕ → ℂ, (b 0, d 0) = (a 0, c 0) ∧ IsPreferredSwitchRay n r p S order b d := by
  let _ : LinearOrder ℂ := order
  let E := SwitchWalk.restrictedAdj n r p S
  let x (i : ℕ) := (a i, c i)
  have hreach (i : ℕ) : ReflTransGen E (x 0) (x i) := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact ih.tail ⟨⟨hs i, ha i, hc i⟩, ⟨hs _, ha _, hc _⟩, hstep i⟩
  have hinfinite : {v | ReflTransGen E (x 0) v}.Infinite := by
    intro hfinite
    refine hinf ((hfinite.image Prod.fst).subset ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨x i, hreach i, rfl⟩
  obtain ⟨y, hy₀, hinj, hy, hpreferred⟩ := Relation.exists_preferred_ray
    (fun u v : ℂ × ℂ ↦ v.1 - u.1)
    (fun u ↦ (SwitchWalk.finite_targets hn u).subset fun _ hv ↦ ⟨hv.2.1.2.2, hv.2.2⟩)
    hinfinite
  refine ⟨fun i ↦ (y i).1, fun i ↦ (y i).2, hy₀, ⟨?_, ?_, hpreferred⟩⟩
  · exact ⟨hinj, fun i ↦ (hy i).1.2.2, fun i ↦ (hy i).1.2.1, fun i ↦ (hy i).2.2⟩
  · exact fun i ↦ (hy i).1.1

/-- A switch ray in the allowed set can be replaced by a preferred ray at the same state. -/
theorem IsSwitchRay.exists_preferred {n : ℕ} {r : ℝ} {p : ℂ} {S : Set ℂ} {a c : ℕ → ℂ}
    (h : IsSwitchRay n r p a c) (hn : n ≠ 0) (order : LinearOrder ℂ)
    (hs : ∀ i, a i ∈ S) :
    ∃ b d : ℕ → ℂ, (b 0, d 0) = (a 0, c 0) ∧ IsPreferredSwitchRay n r p S order b d := by
  exact exists_preferred_switch_ray hn order h.infinite_range_pulledBack
    h.center h.active hs h.step

end TDCSG.CriticalRadius
