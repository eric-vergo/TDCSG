/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.StarFiniteCover
public import TDCSG.Walls.StarCodeLens
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Uniform strict slack for affine encodings of Penrose edges

Suppose each directed edge between one-sided vertices has an actual word
of length at most `B` at radius `r > 0` in the encoding `x ↦ c + d * x` of
the internal plane, with `d ≠ 0`. Outside a finite set of internal coordinates,
every compact subset of the closed disk of radius `6 / 5` admits all five
directed steps between its points at one common radius strictly below `r`.
-/

@[expose] public section

open Set Metric TDCSG.CriticalRadius TDCSG.Continuation

namespace TDCSG.Five.Label

private theorem strict_lens {k : ℕ} {r : ℝ} (hr : 0 < r) (c d : ℂ) (hd : d ≠ 0)
    (B : ℕ) (i : Fin 5)
    (h : ∀ a : Label, proj a ∈ penroseSide k → proj (a + basis i) ∈ penroseSide k →
      ∃ w : List Letter, w.length ≤ B ∧
        applyWord 5 r w (c + d * internal a) = c + d * internal (a + basis i)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ x : ℂ, ‖x‖ < 5 / 4 → ‖x + internal (basis i)‖ < 5 / 4 →
      x ∉ E → ∃ w : List Letter, w.length ≤ B ∧
        (∀ z, globalWord 5 w z = z + d * internal (basis i)) ∧ wordCost 5 w (c + d * x) < r := by
  let f (x : ℂ) := c + d * x
  let U := {x : ℂ | ‖x‖ < 5 / 4 ∧ ‖x + internal (basis i)‖ < 5 / 4}
  have hf : Continuous f := by unfold f; fun_prop
  have hi : Function.Injective f := fun _ _ he ↦ mul_left_cancel₀ hd (add_left_cancel he)
  have ho : IsOpenMap f := (isOpenMap_add_left c).comp (Homeomorph.mulLeft₀ d hd).isOpenMap
  have hU : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)
  have hcov : f '' U ⊆ closure {x | ∃ w : List Letter, w.length ≤ B ∧
      applyWord 5 r w x = x + d * internal (basis i)} := by
    refine (image_mono (starLens_subset_closure k i)).trans
      ((image_closure_subset_closure_image hf).trans (closure_mono ?_))
    rintro _ ⟨_, ⟨a, rfl, ha, hb⟩, rfl⟩
    obtain ⟨w, hw, he⟩ := h a ha hb
    exact ⟨w, hw, by rw [show f (internal a) = c + d * internal a from rfl, he, internal_add,
      mul_add, add_assoc]⟩
  obtain ⟨E, hE, he⟩ := bounded_translation_strict (ho U hU) hr _ B hcov
  exact ⟨f ⁻¹' E, hE.preimage hi.injOn,
    fun x hx hy hxe ↦ he (f x) ⟨x, ⟨hx, hy⟩, rfl⟩ hxe⟩

/-- A bounded edge code yields a common smaller radius on each compact patch
of the central disk missing finitely many exceptional internal coordinates. -/
theorem star_strict_compact {k : ℕ} {r : ℝ} (hr : 0 < r) (c d : ℂ) (hd : d ≠ 0) (B : ℕ)
    (h : ∀ a : Label, proj a ∈ penroseSide k → ∀ i, proj (a + basis i) ∈ penroseSide k →
      ∃ w : List Letter, w.length ≤ B ∧
        applyWord 5 r w (c + d * internal a) = c + d * internal (a + basis i)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ K : Set ℂ, IsCompact K → K ⊆ closedBall (0 : ℂ) (6 / 5) →
      Disjoint K E → ∃ s < r, ∀ x ∈ K, ∀ i, x + internal (basis i) ∈ K →
        c + d * (x + internal (basis i)) ∈ orbit 5 5 s s (c + d * x) := by
  choose E hE he using fun i ↦ strict_lens (k := k) hr c d hd B i (fun a ha ↦ h a ha i)
  refine ⟨⋃ i, E i, finite_iUnion hE, ?_⟩
  intro K hK hsub hdisj
  have hnorm {x : ℂ} (hx : x ∈ K) : ‖x‖ < 5 / 4 := by
    simpa only [dist_zero_right] using (mem_closedBall.mp (hsub hx)).trans_lt
      (by norm_num : (6 : ℝ) / 5 < 5 / 4)
  let f (x : ℂ) := c + d * x
  let A (i : Fin 5) := K ∩ (fun x ↦ x + internal (basis i)) ⁻¹' K
  have hc (i : Fin 5) : IsCompact (f '' A i) :=
    (hK.inter_right (hK.isClosed.preimage (continuous_id.add continuous_const))).image
      (show Continuous f by unfold f; fun_prop)
  have hs (i : Fin 5) : ∃ s < r, ∀ x ∈ f '' A i, ∃ w : List Letter, w.length ≤ B ∧
      (∀ z, globalWord 5 w z = z + d * internal (basis i)) ∧ wordCost 5 w x ≤ s := by
    refine compact_translation_cost (hc i) hr _ B ?_
    rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩
    exact he i x (hnorm hx) (hnorm hy)
      (fun hxe ↦ disjoint_left.mp hdisj hx (mem_iUnion.mpr ⟨i, hxe⟩))
  choose s hsr hw using hs
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image s Finset.univ_nonempty
  refine ⟨s j, hsr j, ?_⟩
  intro x hx i hy
  obtain ⟨w, -, hg, hcost⟩ := hw i (f x) ⟨x, ⟨hx, hy⟩, rfl⟩
  have hle := hcost.trans (hj i (Finset.mem_univ _))
  have hv := (wordCost_le_iff ((wordCost_nonneg ..).trans hle)).mp hle
  have hmem := applyWord_mem_orbit w (mem_orbit_self 5 5 (s j) (s j) (f x))
  rw [IntervalWalk.applyWord_eq_globalWord_of_valid hv, hg] at hmem
  rw [mul_add, ← add_assoc]
  exact hmem

end TDCSG.Five.Label
