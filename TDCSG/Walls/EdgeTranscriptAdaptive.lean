/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.EdgeTranscript
public import TDCSG.Tiling.Rhombs

/-!
# Adaptive disk probes at the endpoints of an edge

An adaptive rule may ask a new disk membership question after each reply
and halt after a number of questions depending on the replies.
-/

@[expose] public section

open Filter Metric Set TDCSG.CriticalRadius TDCSG.Five
open scoped Topology

namespace TDCSG.Five.EdgeTranscript

open Scan Label Tiling.Rhombs

/-- Ask for the bit of a signed turn after applying a finite word at one endpoint. -/
structure Probe where
  second : Bool
  word : List Letter
  letter : Letter

/-- The answer to one probe, computed with the actual disk action. -/
noncomputable def Probe.answer (q : Probe) (r : ℝ) (x y : ℂ) : Bool :=
  (bits 5 r [q.letter] (applyWord 5 r q.word (if q.second then y else x))).headD false

/-- Given the previous bits, a rule returns a decision or asks another question. -/
abbrev Rule := List Bool → Bool ⊕ Probe

/-- A finite run starting at the supplied history and halting with a decision. -/
inductive Halts (r : ℝ) (f : Rule) (x y : ℂ) : List Bool → Bool → Prop
  | stop {history out} : f history = .inl out → Halts r f x y history out
  | ask {history out q} : f history = .inr q →
      Halts r f x y (history ++ [q.answer r x y]) out → Halts r f x y history out

private theorem Probe.answer_eq {r : ℝ} {x y a b : ℂ} {q : Probe} {N : ℕ}
    (hq : q.word.length + 1 ≤ N) (hx : Same 5 r N x a) (hy : Same 5 r N y b) :
    q.answer r x y = q.answer r a b := by
  have he {z c : ℂ} (h : Same 5 r N z c) :
      (bits 5 r [q.letter] (applyWord 5 r q.word z)).headD false =
        (bits 5 r [q.letter] (applyWord 5 r q.word c)).headD false := by
    exact congrArg (·.headD false)
      (bits_append_eq (h (q.word ++ [q.letter]) (by simpa only
        [List.length_append, List.length_singleton] using hq))).2
  cases hq' : q.second
  · simpa [Probe.answer, hq'] using he hx
  · simpa [Probe.answer, hq'] using he hy

/-- A single halting run forces the same decision at every pair matching
its bounded word records, even if the rule has no global bound on word length. -/
theorem Halts.exists_depth {r : ℝ} {f : Rule} {x y : ℂ} {history : List Bool} {out : Bool}
    (hrun : Halts r f x y history out) :
    ∃ N : ℕ, ∀ a b : ℂ, Same 5 r N x a → Same 5 r N y b → Halts r f a b history out := by
  induction hrun with
  | stop h => exact ⟨0, fun _ _ _ _ ↦ .stop h⟩
  | @ask history out q hq _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max (q.word.length + 1) N, fun a b ha hb ↦ .ask hq ?_⟩
    rw [← q.answer_eq (le_max_left ..) ha hb]
    exact hN a b (fun w hw ↦ ha w (hw.trans (le_max_right ..)))
      (fun w hw ↦ hb w (hw.trans (le_max_right ..)))

/-- A rule that halts at a central pair also halts with the same decision
at arbitrarily nearby pairs outside a locally finite target. -/
theorem Halts.eventually_off_target {r : ℝ} {S : Set ℂ} {f : Rule} {x y : ℂ} {out : Bool}
    (hrun : Halts r f x y [] out) (hi : ¬ IsIntegral ℤ ((r : ℂ) ^ 2))
    (hS : ∀ L : ℝ, (S ∩ closedBall 0 L).Finite) (hx : x ∈ Central r) (hy : y ∈ Central r) :
    ∀ᶠ j : ℕ in atTop,
      let h := chordScale j
      x + h ∈ Central r \ S ∧ y + h ∈ Central r \ S ∧ Halts r f (x + h) (y + h) [] out := by
  obtain ⟨N, hN⟩ := hrun.exists_depth
  filter_upwards [eventually_collision (N := N) hS hx hy
    (offRims_of_not_isIntegral hi hx.1) (offRims_of_not_isIntegral hi hy.1)] with j hj
  exact ⟨hj.1, hj.2.1, hN _ _ hj.2.2.1 hj.2.2.2⟩

/-- A finite accepting run cannot reject every arbitrarily close pair of the same
displacement with both endpoints outside the target. -/
theorem Halts.exists_off_target {r : ℝ} {S : Set ℂ} {f : Rule} {x y : ℂ} {out : Bool}
    (hrun : Halts r f x y [] out) (hi : ¬ IsIntegral ℤ ((r : ℂ) ^ 2))
    (hS : ∀ L : ℝ, (S ∩ closedBall 0 L).Finite) (hx : x ∈ Central r) (hy : y ∈ Central r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℂ, a ∈ Central r \ S ∧ b ∈ Central r \ S ∧ b - a = y - x ∧
      0 < dist a x ∧ dist a x < ε ∧ 0 < dist b y ∧ dist b y < ε ∧ Halts r f a b [] out := by
  obtain ⟨j, hj, hnear⟩ := ((hrun.eventually_off_target hi hS hx hy).and
    (tendsto_chordScale.norm.eventually_lt_const (by simpa using hε))).exists
  have hpos := norm_pos_iff.mpr (chordScale_ne_zero j)
  have hdist (z : ℂ) : dist (z + chordScale j) z = ‖chordScale j‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  refine ⟨x + chordScale j, y + chordScale j, hj.1, hj.2.1, by ring, ?_⟩
  rw [hdist, hdist]
  exact ⟨hpos, hnear, hpos, hnear, hj.2.2⟩

/-- Each of the four positively oriented sides of a detected Penrose placement
is an edge of the same one-sided vertex set. -/
theorem placed_penrose_edges {m : ℕ} (t : rhombTiles (penroseSide m)) :
    ∃ (z : ℂ) (i j : Fin 5), i ≠ j ∧ (place t : Set ℂ) = gridRhomb z i j ∧
      PenroseEdge m z (z + dir i) ∧ PenroseEdge m z (z + dir j) ∧
      PenroseEdge m (z + dir i) (z + dir i + dir j) ∧
      PenroseEdge m (z + dir j) (z + dir i + dir j) := by
  obtain ⟨z, i, j, hij, hv, ht⟩ := t.property
  have h₀ := hv (show z ∈ rhombVertices z i j by simp [rhombVertices])
  have h₁ := hv (show z + dir i ∈ rhombVertices z i j by simp [rhombVertices])
  have h₂ := hv (show z + dir j ∈ rhombVertices z i j by simp [rhombVertices])
  have h₃ := hv (show z + dir i + dir j ∈ rhombVertices z i j by simp [rhombVertices])
  exact ⟨z, i, j, hij, (coe_place t).trans ht, ⟨h₀, h₁, i, Or.inl rfl⟩,
    ⟨h₀, h₂, j, Or.inl rfl⟩, ⟨h₁, h₃, j, Or.inl rfl⟩,
    ⟨h₂, h₃, i, Or.inl (add_right_comm z (dir i) (dir j))⟩⟩

/-- Either one-sided tiling has a placed rhomb through zero whose deflated side
and arbitrarily near unused competitors share a transport word at radius `5/2`. -/
theorem exists_placed_edge_at_five_halves (m : ℕ) :
    ∃ (t : rhombTiles (penroseSide m)) (z : ℂ) (i j : Fin 5),
      (0 : ℂ) ∈ (place t : Set ℂ) ∧ i ≠ j ∧ (place t : Set ℂ) = gridRhomb z i j ∧
      PenroseEdge m z (z + dir i) ∧
      ∀ᶠ k : ℕ in atTop,
        let a := chordScale k * z
        let b := chordScale k * (z + dir i)
        let S := (chordScale k * ·) '' penroseSide m
        a ∈ Central (5 / 2) ∧ b ∈ Central (5 / 2) ∧
          ∃ w : List Letter, WordValid 5 (5 / 2) w a a ∧ applyWord 5 (5 / 2) w a = b ∧
            ∀ N : ℕ, ∀ᶠ ℓ : ℕ in atTop, Collision (5 / 2) N S a b (chordScale ℓ) ∧
              WordValid 5 (5 / 2) w (a + chordScale ℓ) (a + chordScale ℓ) ∧
              applyWord 5 (5 / 2) w (a + chordScale ℓ) = b + chordScale ℓ := by
  obtain ⟨t, ht⟩ := covers (penroseSide_rhombTiling m) 0
  have ht₀ : (0 : ℂ) ∈ (place t : Set ℂ) := ht
  obtain ⟨z, i, j, hij, hc, he, -⟩ := placed_penrose_edges t
  have hfit : gridRhomb z i j ⊆ closedBall 0 (0 + 4) :=
    gridRhomb_subset_of_meets ⟨0, hc ▸ ht₀, mem_closedBall_self le_rfl⟩
  have h₀ : ‖z‖ ≤ 4 := by
    simpa [mem_closedBall] using hfit (subset_convexHull ℝ _ (by simp [rhombVertices] :
      z ∈ rhombVertices z i j))
  have h₁ : ‖z + dir i‖ ≤ 4 := by
    simpa [mem_closedBall] using hfit (subset_convexHull ℝ _ (by simp [rhombVertices] :
      z + dir i ∈ rhombVertices z i j))
  refine ⟨t, z, i, j, ht₀, hij, hc, he, ?_⟩
  filter_upwards [eventually_penrose_edge_transport criticalRadius_lt_five_halves
    not_isIntegral_five_halves_sq m 4] with k hk
  exact hk h₀ h₁ he

end TDCSG.Five.EdgeTranscript

end
