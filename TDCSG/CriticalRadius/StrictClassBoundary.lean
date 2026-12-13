/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.FrameFrontier
public import TDCSG.CriticalRadius.StrictThickening
import TDCSG.CriticalRadius.WidthContacts

/-!
# Boundary points of an open strict orbit class

A boundary seed below the class radius lies on a segment of the boundary. At a transcendental
class radius, an algebraic boundary seed with threshold equal to that radius gives a minimal
strict set on the same threshold level in the boundary.
-/

public section

open Set TDCSG.Family

namespace TDCSG.CriticalRadius

variable {n : ℕ} {r s : ℝ} {p x : ℂ}

/-- Outside the open class but in its closure, either the threshold equals the radius
or the boundary contains a centered segment and the orbit closure at the threshold
is covered by finitely many lines. -/
theorem seedThreshold_eq_or_segment_of_mem_strictOrbitClass_boundary
    (hp : (orbit n n r r p).Infinite) (h : ∀ u > r, HasSmallFrameBasis n u p) (hrs : r < s)
    (hx : x ∈ closure (strictOrbit n s p) \ strictOrbitClass n s p) :
    seedThreshold n x = s ∨
      seedThreshold n x < s ∧ CoveredByLines (closure
        (orbit n n (seedThreshold n x) (seedThreshold n x) x)) ∧
      ∃ V : ℂ, ‖V‖ = 1 ∧ segment ℝ (x - (s - seedThreshold n x) • V)
        (x + (s - seedThreshold n x) • V) ⊆
          closure (strictOrbit n s p) \ strictOrbitClass n s p := by
  have hn : (infiniteRadii n).Nonempty := ⟨r, infinite_GG_of_infinite_orbit hp⟩
  have hn' := order_ne_zero_of_nonempty hn
  have hinf := infinite_orbit_of_mem_closure_orbit (hp.mono (orbit_mono n n hrs.le hrs.le p))
    (closure_mono (strictOrbit_subset_orbit n s p) hx.1)
  rcases ((infinite_orbit_iff_seedThreshold_le hn).mp hinf).eq_or_lt with he | hlt
  · exact .inl he
  have hopen := isOpen_strictOrbitClass hn' h hrs
  rw [← closure_strictOrbitClass, ← hopen.frontier_eq] at hx ⊢
  have hi : interior (frontier (strictOrbitClass n s p)) = ∅ := by
    rw [← frontier_compl, interior_frontier hopen.isClosed_compl]
  have hinv := fun y (hy : y ∈ frontier (strictOrbitClass n s p)) ↦
    strictOrbit_subset_frontier hn' (fun _ ↦ strictOrbit_subset_strictOrbitClass) hy
  exact .inr ⟨hlt, (closure_orbit_of_interior_eq_empty hn isClosed_frontier hinv hi hx
    le_rfl hlt).2.1,
    exists_centered_segment_of_seedThreshold_lt hn isClosed_frontier hinv hi hx hlt⟩

/-- An algebraic boundary seed at a transcendental threshold has infinite strict orbit.
The boundary contains a minimal strict set on the same threshold level. -/
theorem exists_minimalStrictSet_of_isAlgebraic_mem_strictOrbitClass_boundary
    (hp : (orbit n n r r p).Infinite) (h : ∀ u > r, HasSmallFrameBasis n u p) (hrs : r < s)
    (hx : x ∈ closure (strictOrbit n s p) \ strictOrbitClass n s p)
    (ha : IsAlgebraic ℚ x) (hs : ¬ IsAlgebraic ℚ s) (he : seedThreshold n x = s) :
    (strictOrbit n s x).Infinite ∧
      ∃ K ⊆ closure (strictOrbit n s p) \ strictOrbitClass n s p,
        IsMinimalStrictSet n s K ∧ ∀ y ∈ K, seedThreshold n y = s := by
  have hn : (infiniteRadii n).Nonempty := ⟨r, infinite_GG_of_infinite_orbit hp⟩
  have hn' := order_ne_zero_of_nonempty hn
  have hstrict : (strictOrbit n s x).Infinite := by
    rw [← he] at hs ⊢
    exact fun hfin ↦ hs (isAlgebraic_seedThreshold_of_finite_strictOrbit hn ha hfin)
  have hlevel : ∀ y ∈ closure (strictOrbit n s x), seedThreshold n y = s := by
    rw [← he]
    exact fun _ hy ↦ seedThreshold_eq_of_mem_closure_strictOrbit hn hy
  have hinf : ∀ y ∈ closure (strictOrbit n s x), (orbit n n s s y).Infinite :=
    fun y hy ↦ (infinite_orbit_iff_seedThreshold_le hn).mpr (hlevel y hy).le
  have hc := (isCompact_setOf_infinite_orbit n s).of_isClosed_subset isClosed_closure
    (show closure (strictOrbit n s x) ⊆ _ from fun y hy ↦ hinf y hy)
  obtain ⟨K, hK, hmin⟩ := exists_minimalStrictSet_subset hc hinf
    (fun _ hy ↦ strictOrbit_subset_of_mem_closure hn'
      (fun _ hz ↦ (strictOrbit_eq_of_mem hz).subset) hy)
    ⟨x, subset_closure (mem_strictOrbit_self n s x), hstrict⟩
  have hopen := isOpen_strictOrbitClass hn' h hrs
  rw [← closure_strictOrbitClass, ← hopen.frontier_eq] at hx ⊢
  refine ⟨hstrict, K, hK.trans (closure_minimal ?_ isClosed_frontier), hmin,
    fun y hy ↦ hlevel y (hK hy)⟩
  exact strictOrbit_subset_frontier hn' (fun _ ↦ strictOrbit_subset_strictOrbitClass) hx

end TDCSG.CriticalRadius

end
