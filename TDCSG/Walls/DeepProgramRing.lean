/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DeepPersistent
public import TDCSG.Walls.DeepRing
import all TDCSG.Walls.Intrinsic

/-!
# The sharp all-active threshold for compiled walks

One fixed simple walk of eighteen sites obstructs the final all-active contact
of every program for that walk at and above the threshold.
-/

@[expose] public section

open TDCSG.Family TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio

namespace TDCSG.Exterior

/-- No implementation of the ordered ring tests reaches the last circle
through a strictly active prefix at or above the threshold. -/
theorem DeepTrace.ring_blocked {o : Label} {v : List Letter} (h : DeepTrace o [] deepRing v)
    {r : ℝ} (hr : 2 * (φ - 1) ≤ r) {x : ℂ}
    (hx : dist x (pull 5 v (deepLetter deepRingCenter)) = r) : ¬ Active 5 r v x :=
  h.blocked deepRing_endpoint (fun _ ↦ deepRing_covered hr) hx

private theorem ring_initial {q : Label} (hq : deepRing.tail.head? = some q) :
    pull 5 [] (deepLetter q) ≠ deepCenter (deepRingCenter + basis 0) q := by
  have he : deepRing.tail.head? = some (deepRingCenter + basis 0 - basis 3) := by decide
  rw [he] at hq
  obtain rfl := Option.some.inj hq
  have hl : deepLetter (deepRingCenter + basis 0 - basis 3) = .a := by decide
  have hr : deepLetter (deepRingCenter + basis 0) = .b := by decide
  rw [hl, deepCenter, hr, map_sub, proj_basis, pull]
  change (-1 : ℂ) ≠ 1 + 2 * (proj _ - dir 3 - proj _)
  intro h
  have hd : dir 3 = 1 := by linear_combination h / 2
  have hi := congrArg Complex.re hd
  rw [show dir 3 = Five.zeta ^ 3 by rfl, re_zeta_pow_three, Complex.one_re] at hi
  linarith [Real.goldenRatio_pos]

/-- A single word with seventeen switches realizes all eighteen
circles below the threshold. Its last all-active contact is then lost. -/
theorem deepRing_program :
    ∃ v : List Letter, DeepTrace (deepRingCenter + basis 0) [] deepRing v ∧
      switches (v ++ [deepLetter deepRingCenter]) = 17 ∧
      ∀ r : ℝ, 0 < r →
        ((∃ x, Active 5 r v x ∧ dist x (pull 5 v (deepLetter deepRingCenter)) = r) ↔
          r < 2 * (φ - 1)) ∧
        (r < 2 * (φ - 1) → ∀ a ∈ deepRing,
          {x | dist x (deepCenter (deepRingCenter + basis 0) a) = r ∧
            ¬ ContinuousAt (run 5 r (v ++ [deepLetter deepRingCenter])) x}.Infinite) := by
  have hu : ‖(101 : ℂ)⁻¹‖ ≤ 1 / 100 := by rw [norm_inv, Complex.norm_ofNat]; norm_num
  have hg := genericShift_inv_natCast (N := 101) (by decide)
  obtain ⟨B, hc⟩ := deepRing_deepChain hu
  obtain ⟨v, hv⟩ := compile_deepTrace hc deepRing_head
  refine ⟨v, hv, by rw [hv.switches_eq deepRing_endpoint, deepRing_length], fun r hr ↦ ?_⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact lt_of_not_ge fun h ↦ hv.ring_blocked h he hx
  · intro hr'
    obtain ⟨hx, he, -⟩ := hv.jump deepRing_endpoint hc deepRing_nodup hg hr hr'
    exact ⟨_, hx, he⟩
  · intro hr' a ha
    obtain ⟨U, ho, hx, hh⟩ := hv.persistent_arc_of_start deepRing_endpoint hc deepRing_nodup
      hg hr hr' ha (fun _ _ ↦ ring_initial)
    let c := deepCenter (deepRingCenter + basis 0) a
    exact (infinite_arc (c := c) hr ho hx).mono
      fun y (hy : y ∈ U ∩ Metric.sphere c r) ↦ ⟨hy.2, hh y hy⟩

/-- Exact range of radii where every nonempty simple middle-level chain
admits an ordered program ending in an all-active contact and a jump. -/
theorem deepTrace_jump_iff {r : ℝ} (hr : 0 < r) :
    (∀ {u : ℂ} {B : ℝ} {l : List Label} {o b : Label}, GenericShift u →
      l.IsChain (DeepNeighbor u B) → l.Nodup → l.head? = some o → l.getLast? = some b →
      ∃ v : List Letter, DeepTrace o [] l v ∧ switches (v ++ [deepLetter b]) = l.length - 1 ∧
        ∃ x : ℂ, Active 5 r v x ∧ dist x (pull 5 v (deepLetter b)) = r ∧
          ¬ ContinuousAt (run 5 r (v ++ [deepLetter b])) x) ↔
      r < 2 * (φ - 1) := by
  constructor
  · intro h
    have hu : ‖(101 : ℂ)⁻¹‖ ≤ 1 / 100 := by rw [norm_inv, Complex.norm_ofNat]; norm_num
    obtain ⟨B, hc⟩ := deepRing_deepChain hu
    obtain ⟨v, hv, -, x, hx, he, -⟩ := h (genericShift_inv_natCast (N := 101) (by decide))
      hc deepRing_nodup deepRing_head deepRing_endpoint
    exact lt_of_not_ge fun h ↦ hv.ring_blocked h he hx
  · intro hr' u B l o b hu hc hn ho hb
    obtain ⟨v, hv⟩ := compile_deepTrace hc ho
    exact ⟨v, hv, hv.switches_eq hb, _, hv.jump hb hc hn hu hr hr'⟩

end TDCSG.Exterior

end
