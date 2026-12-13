/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.Strip

/-!
# Finite pools for bridges between strip sources

A phase with unbounded active reach yields a common finite set of sources on a relatively
open set of phases. Each sufficiently small translation with large enough rise gives paths
from those sources to their translates, through a finite pool of vertices at the same radius.
-/

@[expose] public section

open Metric Set

namespace TDCSG.CriticalRadius.StripGraph

variable {V : Type*} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (G : StripGraph V E)

/-- If translations approximate shifts along `W` at arbitrarily large rises, a phase with
unbounded active reach supplies a common nonempty finite source set. Every sufficiently small
translation along `W` with rise at least `G.step` gives paths from all these sources to
translated sources. For each translation, a finite vertex pool works for every phase
within the specified displacement bound. -/
theorem exists_finite_source_bridges (W : Submodule ℝ E)
    (hT : ∀ (w : W) (ε : ℝ), 0 < ε → ∀ m : ℤ,
      ∃ T : G.Translation, dist T.shift (w : E) < ε ∧ m ≤ T.rise)
    {p : E} {r : ℝ} {u : V} (hu : G.ReachesUnbounded p r u) :
    ∃ (x : E) (ε : ℝ) (S : Set V), 0 < ε ∧ S.Nonempty ∧ S.Finite ∧
      (∀ v ∈ S, G.Active x r v) ∧
      ∀ (T : G.Translation), G.step ≤ T.rise → T.shift ∈ W → ‖T.shift‖ < ε →
        ∃ C : Set V, C.Finite ∧ S ⊆ C ∧
          ∀ (Z : E), Z ∈ W → ‖Z‖ < ε → ∀ v ∈ S,
            ∃ w ∈ S, G.Path (fun a ↦ a ∈ C ∧ G.Active (x - Z) r a) v (T.equiv w) := by
  let f : W → E := fun y ↦ p + (y : E)
  have hnonempty (y : W) (L : ℤ) (hL : G.step ≤ L) : (G.sources (f y) r L).Nonempty := by
    obtain ⟨δ, hδ, hsub⟩ :=
      Metric.eventually_nhds_iff.1 (G.eventually_sources_subset (f y) r hL)
    obtain ⟨T, hclose, hheight⟩ := hT (-y) δ hδ (G.height u + 1)
    obtain ⟨v, hv, hp⟩ := hu (T.rise + L)
    have hstep := G.step_pos
    obtain ⟨w, hw, _⟩ := T.exists_prefix_to_source (x := p) (r := r)
      (by omega) (by omega) hv hp (fun _ h ↦ h)
    refine ⟨w, hsub ?_ hw⟩
    rw [dist_comm T.shift, dist_eq_norm] at hclose
    rw [dist_eq_norm]
    convert hclose using 2
    change p - T.shift - (p + (y : E)) = -(y : E) - T.shift
    abel
  have hf : Continuous f := continuous_const.add continuous_subtype_val
  obtain ⟨y, L, hL, hnear⟩ := G.exists_eventually_sources_eq_of_continuous f hf r
  obtain ⟨δ, hδ, hstable⟩ := Metric.eventually_nhds_iff.1 hnear
  let x := f y
  let S := G.sources x r L
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hstable' (Z : E) (hZ : Z ∈ W) (hnorm : ‖Z‖ < δ) (M : ℤ) (hM : L ≤ M) :
      G.sources (x - Z) r M = S := by
    let z : W := ⟨Z, hZ⟩
    have hdist : dist (y - z) y < δ := by
      rw [dist_comm, dist_eq_norm, show y - (y - z) = z by abel]
      exact hnorm
    simpa only [f, x, Submodule.coe_sub, z, add_sub_assoc] using hstable hdist M hM
  have hactive (v : V) (hv : v ∈ S) : G.Active x r v := by
    obtain ⟨_, _, _, _, hp⟩ := hv
    exact hp.source.1
  refine ⟨x, ε, S, hε, hnonempty y L hL, G.finite_sources x r L, hactive, ?_⟩
  intro T hTstep hTW hTnorm
  let C := {a | 0 ≤ G.height a ∧ G.height a ≤ T.rise + L + G.step ∧
    dist x (G.center a) ≤ r + ε}
  have hstep := G.step_pos
  refine ⟨C, G.finite_vertices 0 (T.rise + L + G.step) x (r + ε), ?_, ?_⟩
  · intro v hv
    have hdist : dist x (G.center v) ≤ r := hactive v hv
    exact ⟨hv.1, by have := hv.2.1; omega, by linarith⟩
  · intro Z hZW hZnorm v hv
    have hZδ : ‖Z‖ < δ := by
      dsimp only [ε] at hZnorm
      linarith
    have hsum : ‖Z + T.shift‖ < δ := by
      have hle := norm_add_le Z T.shift
      dsimp only [ε] at hZnorm hTnorm
      linarith
    have hv' : v ∈ G.sources (x - Z) r (T.rise + L) := by
      rw [hstable' Z hZW hZδ _ (by omega)]
      exact hv
    obtain ⟨_, hheight, a, ha, hp⟩ :=
      (G.mem_sources_iff_exists_bounded_path (by omega)).1 hv'
    obtain ⟨w, hw, hpath⟩ := T.exists_prefix_to_source (x := x - Z) (r := r)
      (L := L) (by omega) (by omega) ha hp (fun _ hb ↦ hb.1.1)
    rw [← sub_add_eq_sub_sub, hstable' _ (W.add_mem hZW hTW) hsum _ le_rfl] at hw
    refine ⟨w, hw, hpath.mono fun b hb ↦ ⟨⟨hb.1.2, hb.2, ?_⟩, hb.1.1⟩⟩
    have hdist : dist x (x - Z) = ‖Z‖ := by
      rw [dist_eq_norm, show x - (x - Z) = Z by abel]
    have htriangle := dist_triangle x (x - Z) (G.center b)
    have hactive' : dist (x - Z) (G.center b) ≤ r := hb.1.1
    linarith

end TDCSG.CriticalRadius.StripGraph
