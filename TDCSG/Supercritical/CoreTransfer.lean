/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Supercritical.Existence
public import TDCSG.CriticalRadius.StrictOrbit
import TDCSG.CriticalRadius.BoundaryFreeOrbit
import Mathlib.Analysis.Normed.Module.Convex

/-!
# From a dense central region to the whole union

Paths entering a central region might meet a boundary circle. A dense set of starting
points avoids all such contacts, so those paths can be reversed on an orbit closure.
-/

public section

open Set Metric TDCSG.CriticalRadius

namespace TDCSG.Supercritical

/-- A dense set of seeds can realize every endpoint by strictly interior turns. -/
theorem dense_strict_eq (n : ℕ) (hn : n ≠ 0) (s : ℝ) :
    Dense {x | strictOrbit n s x = orbit n n s s x} := by
  let A := {a : ℂ | IsAlgebraic ℚ a}
  let : Countable A := (Algebraic.countable ℚ ℂ).to_subtype
  have hd (a : A) : Dense (sphere (a : ℂ) s)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (interior_sphere' _ _)
  refine (dense_iInter_of_isOpen (fun _ ↦ isClosed_sphere.isOpen_compl) hd).mono ?_
  intro x hx
  exact strictOrbit_eq_orbit_of_disjoint_diskBoundary hn
    (disjoint_diskBoundary_of_avoiding_circles hn fun a ha ↦ mem_iInter.mp hx ⟨a, ha⟩)

/-- If every core seed can reach a region and each seed there approximates the whole
region, every seed in the closed union has dense orbit. -/
theorem allDense_of_reaching_region {n : ℕ} {s : ℝ} {K : Set ℂ}
    (h : Admissible n n) (hs : 2 ≤ s)
    (hreach : ∀ x ∈ closedUnion 2, ∃ z ∈ orbit n n s s x, z ∈ K)
    (hK : ∀ z ∈ K, K ⊆ closure (orbit n n s s z)) :
    AllDense n n s (closedUnion s) := by
  have hn : n ≠ 0 := by linarith [h.left_le]
  apply allDense_of_core h.left_le h.right_le h.orders hs
  intro x hx
  obtain ⟨z, hz, hzK⟩ := hreach x hx
  rw [← orbit_eq_of_mem hz, ← closure_openUnion (by norm_num : (0 : ℝ) < 2)]
  apply closure_minimal _ isClosed_closure
  intro y hy
  by_contra hmiss
  obtain ⟨q, ⟨hq, hq'⟩, he⟩ := (dense_strict_eq n hn s).inter_open_nonempty _
    ((isOpen_ball.union isOpen_ball).inter isClosed_closure.isOpen_compl) ⟨y, hy, hmiss⟩
  obtain ⟨w, hw, hwK⟩ := hreach q (openUnion_subset_closedUnion 2 hq)
  change strictOrbit n s q = orbit n n s s q at he
  rw [← he] at hw
  obtain ⟨t, ht, hwt⟩ := hw
  have hsub := orbit_subset_closure_of_lt hn hn ht (hK z hzK hwK)
  rw [orbit_eq_of_mem hwt] at hsub
  exact hq' (hsub (mem_orbit_self _ _ _ _ _))

end TDCSG.Supercritical
