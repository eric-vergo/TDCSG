/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.SigmoidPolesPair

import Mathlib.Topology.Perfect

/-!
# Simultaneous density from a common irrational left turn

The right profile is a squared-radius logistic. The left profile is continuous
on the real line and injective on positive radii.
Independent left rotations of distinct configurations give the full product
of left circles by closedness.
-/

public section

open Set Filter
open scoped Topology

namespace TDCSG.Smoothing

variable {ι : Type*} {z : ι → ℂ} {r : ℝ}

namespace SigmoidPoles

private theorem update_injective [DecidableEq ι] (hd : Function.Injective z) (i : ι)
    {w : ℂ} (hw : w ∉ range z) : Function.Injective (Function.update z i w) := by
  intro j k he
  by_cases hj : j = i
  · by_cases hk : k = i
    · exact hj.trans hk.symm
    exact (hw ⟨k, by simpa [hj, hk] using he.symm⟩).elim
  by_cases hk : k = i
  · exact (hw ⟨j, by simpa [hj, hk] using he⟩).elim
  exact hd (by simpa [hj, hk] using he)

variable [Finite ι]

/-- Single-coordinate freedom at all distinct configurations extends to
the whole product of circles, including configurations with collisions. -/
theorem product_of_independent [DecidableEq ι] {K : Set (ι → ℂ)}
    (hK : IsClosed K) (hr : 0 < r) (hz : z ∈ K)
    (hd : Function.Injective z) (hrz : ∀ i, ‖z i‖ = r)
    (hmove : ∀ y ∈ K, Function.Injective y → (∀ i, ‖y i‖ = r) →
      ∀ i w, ‖w‖ = r → Function.update y i w ∈ K) :
    (fun _ ↦ 0) ∈ productSphereCenters K (fun _ ↦ r) := by
  let := Fintype.ofFinite ι
  let : Nontrivial Circle := ⟨⟨1, -1, fun h ↦ by
    have h' := congrArg (fun u : Circle ↦ (u : ℂ)) h
    norm_num at h'⟩⟩
  have hpartial (S : Finset ι) (y : ι → ℂ) (hy : y ∈ K)
      (hdy : Function.Injective y) (hry : ∀ i, ‖y i‖ = r)
      (w : ι → ℂ) (hw : ∀ i, ‖w i‖ = r) (hfix : ∀ i ∉ S, w i = y i) : w ∈ K := by
    induction S using Finset.induction_on generalizing y w with
    | empty =>
      rwa [show w = y from funext fun i ↦ hfix i (by simp)]
    | @insert i S _ ih =>
      let p (u : Circle) := (u : ℂ) * w i
      have hinj : Function.Injective p := by
        intro u v he
        have hne : w i ≠ 0 := norm_pos_iff.mp (by rw [hw]; exact hr)
        exact Subtype.ext (mul_right_cancel₀ hne he)
      have hfre : ∃ᶠ u in 𝓝 (1 : Circle), p u ∉ range y := by
        exact frequently_iff.mpr fun h ↦ (infinite_of_mem_nhds _ h).exists_notMem_finite
          ((finite_range y).preimage hinj.injOn)
      have hc : Continuous fun u ↦ Function.update w i (p u) :=
        continuous_const.update i (continuous_subtype_val.mul continuous_const)
      have hmem : Function.update w i (p 1) ∈ K := by
        refine hK.mem_of_frequently_of_tendsto (hfre.mono fun u hu ↦ ?_) hc.continuousAt
        have hp : ‖p u‖ = r := by simp [p, hw]
        refine ih _ (hmove y hy hdy hry i _ hp) (update_injective hdy i hu) ?_ _ ?_ ?_
        · intro j
          by_cases hj : j = i <;> simp [hj, hp, hry]
        · intro j
          by_cases hj : j = i <;> simp [hj, hp, hw]
        · intro j hj
          by_cases hji : j = i
          · simp [hji]
          simp [hji, hfix j (by simp [hji, hj])]
      simpa [p] using hmem
  intro w hw
  exact hpartial Finset.univ z hz hd hrz w (by simpa using hw) (by simp)

end SigmoidPoles

/-- Common forward words are dense from every finite tuple of distinct
points on a positive left circle with irrational turn, for a squared-radius
logistic right profile. The right multiplier and width can have either sign.
No phase separation or condition on the threshold radius is required. -/
theorem denseRange_forwardWord_logistic_on_circle [Finite ι]
    {f : ℝ → ℝ} (hcf : Continuous f) (hif : InjOn f (Ioi 0))
    (hd : Function.Injective z) (hr : 0 < r) (hrz : ∀ i, ‖z i‖ = r)
    (hirr : Irrational (f r)) {s R h : ℝ} {n : ℕ} (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0) :
    DenseRange (fun l i ↦ forwardWord f (logisticTurns (· ^ 2) s n R h) l (z i)) := by
  classical
  let g := logisticTurns (· ^ 2) s n R h
  let K := closure (range (fun l i ↦ forwardWord f g l (z i)))
  have hcg : Continuous g := continuous_logisticTurns (continuous_id.pow 2) hn _ _ _
  have hig : InjOn g (Ioi 0) := injOn_logisticTurns
    (fun _ ha _ hb he ↦ (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).mp he) hs hn hh
  have hL : MapsTo (fun y i ↦ twist 0 f (y i)) K K := by
    refine MapsTo.closure ?_ (continuous_pi fun i ↦ (continuous_twist hcf 0).comp
      (continuous_apply i))
    rintro _ ⟨l, rfl⟩
    exact ⟨l ++ [false], funext fun i ↦ forwardWord_append _ _ _ _ _⟩
  have hT : MapsTo (fun y i ↦ twist 1 g (y i)) K K := by
    refine MapsTo.closure ?_ (continuous_pi fun i ↦ (continuous_twist hcg 1).comp
      (continuous_apply i))
    rintro _ ⟨l, rfl⟩
    exact ⟨l ++ [true], funext fun i ↦ forwardWord_append _ _ _ _ _⟩
  have hz : z ∈ K := subset_closure ⟨[], rfl⟩
  exact denseRange_forwardWord_of_product_sphere hcf hcg hif hig (fun _ ↦ hr)
    (SigmoidPoles.product_of_independent isClosed_closure hr hz hd hrz fun _ hy hdy hry ↦
      SigmoidPoles.independent_left hs hn hh isClosed_closure hL hT hcf hif hr hirr hy hdy hry)

end TDCSG.Smoothing
