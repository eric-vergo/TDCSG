/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.EndpointOffsets
public import TDCSG.CriticalRadius.SplitTriangle
import TDCSG.CriticalRadius.SplitDetours

/-!
# Balanced split contacts on the original ray

Separate the finitely many candidate endpoints that are not split contacts from the split
contacts of the given ray. A detour ray approaching the boundary only in the resulting
neighbourhood has the same normalized width support. Each of its recurrent endpoints
on that support must therefore be a split contact of the original ray.
-/

public section

namespace TDCSG.CriticalRadius

open Complex Set
open scoped Real

variable {n : ℕ} (hn : n ≠ 0) {p V : ℂ} {a c : ℕ → ℂ}
  (h : IsSwitchRay n (criticalRadius n) p a c) (hV : ‖V‖ = 1)
  (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
  {Y : ℝ} {S : Finset ℝ} {q : ℝ → ℚ} (hs : IsNormalizedWidthSupport (criticalRadius n) Y S q)
  (htr : ¬ IsAlgebraic ℚ (criticalRadius n)) (j : ℕ)
  (hY : IsAlgebraic ℚ (((a j - p) / V).im - Y))

include hn h hV hf hs htr hY

/-- At a transcendental critical radius, the normalized weight on each height can be
assigned to split contacts of this ray, giving each side exactly half the total weight. -/
theorem IsNormalizedWidthSupport.balanced_split_endpoints :
    HasBalancedEndpointWeights S q (fun y b ↦
      sliceEndpointOffset (criticalRadius n) V y b ∈
        raySplitContacts n (criticalRadius n) p a c) := by
  let r := criticalRadius n
  let E := raySplitContacts n r p a c
  let T := Set.image2 (sliceEndpointOffset r V) (S : Set ℝ) univ
  have hT : T.Finite := S.finite_toSet.image2 _ finite_univ
  have hE : E.Finite := finite_raySplitContacts_of_parallel_slices hV hf
  obtain ⟨U, hU, hsub, hcl⟩ := normal_exists_closure_subset hE.isClosed
    (hT.sdiff (t := E)).isClosed.isOpen_compl (fun _ hz hm ↦ hm.2 hz)
  obtain ⟨s, hsr, a', c', h', ⟨k, hk⟩, hinf', hf', hkeep⟩ :=
    h.exists_switch_ray_of_isOpen_superset_raySplitContacts hn hf htr hU hsub
  have hY' : IsAlgebraic ℚ (((a' 0 - p) / V).im - Y) := by
    rw [← hk]
    have hVa := isAlgebraic_direction_of_parallel_slices hn hV h.infinite_range_pulledBack
      h.center h.step hf
    simpa only [sub_add_sub_cancel] using
      (isAlgebraic_sub_slice_heights hn (p := p) hVa h.center h.step k j).add hY
  refine (IsNormalizedWidthSupport.balanced_endpoints_of_parallel_slices
    hn hV hinf' h'.center h'.active h'.step hf' hs htr 0 hY').mono ?_
  intro z hz b he
  have hm := he.mem_closure hV h'.active hsr
    (U := U) (fun i hi ↦ ((hkeep i).resolve_left hi.not_ge).2)
  exact by_contra fun hnot ↦ hcl hm ⟨⟨z, hz, b, mem_univ _, rfl⟩, hnot⟩

/-- Every height of the normalized support has a split contact of the given ray. -/
theorem IsNormalizedWidthSupport.exists_split_endpoint {y : ℝ} (hy : y ∈ S) :
    ∃ b, sliceEndpointOffset (criticalRadius n) V y b ∈
      raySplitContacts n (criticalRadius n) p a c :=
  (IsNormalizedWidthSupport.balanced_split_endpoints hn h hV hf hs htr j hY).exists_endpoint
    hy (hs.weight y hy)

/-- A set of heights carrying more than half the weight has a split contact on each side. -/
theorem IsNormalizedWidthSupport.exists_split_endpoint_of_half_lt
    {T : Finset ℝ} (ht : T ⊆ S) (hq : 1 / 2 < ∑ z ∈ T, q z) (b : Bool) :
    ∃ y ∈ T, sliceEndpointOffset (criticalRadius n) V y b ∈
      raySplitContacts n (criticalRadius n) p a c := by
  by_contra! hnot
  exact hq.not_ge ((IsNormalizedWidthSupport.balanced_split_endpoints
    hn h hV hf hs htr j hY).sum_le_half ht (b := b) hnot)

/-- Rational barycentres of split contacts on opposite sides of a given ray differ by a
nonzero algebraic vector whose longitudinal coordinate is twice the weighted width. -/
theorem IsNormalizedWidthSupport.exists_split_barycentres :
    ∃ l u : ℝ → ℚ, (∑ z ∈ S, l z) = 1 ∧ (∑ z ∈ S, u z) = 1 ∧
      (∀ z ∈ S, 0 ≤ l z ∧ 0 ≤ u z ∧ l z + u z = 2 * q z ∧
        (0 < l z → sliceEndpointOffset (criticalRadius n) V z false ∈
          raySplitContacts n (criticalRadius n) p a c) ∧
        (0 < u z → sliceEndpointOffset (criticalRadius n) V z true ∈
          raySplitContacts n (criticalRadius n) p a c)) ∧
      let v := (∑ z ∈ S, (l z : ℂ) * sliceEndpointOffset (criticalRadius n) V z false) -
        ∑ z ∈ S, (u z : ℂ) * sliceEndpointOffset (criticalRadius n) V z true
      IsAlgebraic ℚ v ∧ v ≠ 0 ∧
        (v / V).re = 2 * ∑ z ∈ S, (q z : ℝ) * √(criticalRadius n ^ 2 - z ^ 2) :=
  hs.exists_endpoint_barycentres hV
    (isAlgebraic_direction_of_parallel_slices hn hV h.infinite_range_pulledBack h.center h.step hf)
    (IsNormalizedWidthSupport.balanced_split_endpoints hn h hV hf hs htr j hY)

end TDCSG.CriticalRadius
