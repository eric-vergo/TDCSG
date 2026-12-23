/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG.Walls

/-!
# Downstream tests of disk transcripts on a Penrose placement
-/

open Filter Metric Set TDCSG TDCSG.CriticalRadius TDCSG.Five TDCSG.Five.Label
open TDCSG.Five.EdgeTranscript TDCSG.Scan TDCSG.Tiling.Rhombs
open scoped Topology

namespace EdgeTranscriptCheck

/-- At a rim contact the first bit can change under arbitrarily small displacements. -/
theorem not_eventually_same_at_rim : ¬ (∀ᶠ x in 𝓝 (0 : ℂ), Same 5 1 1 0 x) := by
  intro he
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp he
  let x : ℂ := (↑(ε / 2) : ℂ)
  have hx : dist x 0 < ε := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h := (bits_cons_eq.mp (hball hx [Letter.a] (by decide))).1
  have hmem : x ∈ closedBall Letter.a.center 1 := h.mp (by
    norm_num [Letter.center, leftCenter, mem_closedBall, dist_eq_norm])
  rw [mem_closedBall, Letter.center, leftCenter, dist_eq_norm, sub_neg_eq_add,
    ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at hmem
  linarith [(abs_le.mp hmem).2]

/-- The first side of a placed rhomb through zero is tested at radius `5/2`.
A competitor has the same displacement and transport word and reproduces the
accepted adaptive run while both endpoints lie outside the scaled vertex set. -/
theorem placed_side_adaptive (m : ℕ) :
    ∃ (t : rhombTiles (penroseSide m)) (z : ℂ) (i j : Fin 5),
      (0 : ℂ) ∈ (place t : Set ℂ) ∧ i ≠ j ∧ (place t : Set ℂ) = gridRhomb z i j ∧
      ∀ᶠ k : ℕ in atTop,
        let a := chordScale k * z
        let b := chordScale k * (z + dir i)
        let S := (chordScale k * ·) '' penroseSide m
        a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
          ∃ w : List Letter, WordValid 5 (5 / 2) w a a ∧ applyWord 5 (5 / 2) w a = b ∧
            ∀ f : Rule, Halts (5 / 2) f a b [] true →
              ∀ᶠ ℓ : ℕ in atTop,
                let h := chordScale ℓ
                h ≠ 0 ∧ a + h ∈ Central (5 / 2) \ S ∧ b + h ∈ Central (5 / 2) \ S ∧
                  (b + h) - (a + h) = b - a ∧ WordValid 5 (5 / 2) w (a + h) (a + h) ∧
                  applyWord 5 (5 / 2) w (a + h) = b + h ∧
                  Halts (5 / 2) f (a + h) (b + h) [] true := by
  obtain ⟨t, z, i, j, ht, hij, hc, he, hscale⟩ := exists_placed_edge_at_five_halves m
  refine ⟨t, z, i, j, ht, hij, hc, ?_⟩
  filter_upwards [hscale] with k hk
  obtain ⟨ha, hb, w, hv, hm, hmatch⟩ := hk
  refine ⟨mem_image_of_mem _ he.1, mem_image_of_mem _ he.2.1, ?_, w, hv, hm, fun f hf ↦ ?_⟩
  · intro hab
    have heq := mul_left_cancel₀ (chordScale_ne_zero k) hab
    exact dir_ne_zero i (add_left_cancel (show z + dir i = z + 0 by simpa using heq.symm))
  filter_upwards [hmatch 0, hf.eventually_off_target not_isIntegral_five_halves_sq
    (finite_scaled_penrose m k) ha hb] with ℓ hℓ hfℓ
  exact ⟨chordScale_ne_zero ℓ, hfℓ.1, hfℓ.2.1, by ring, hℓ.2.1, hℓ.2.2, hfℓ.2.2⟩

end EdgeTranscriptCheck

#print axioms Scan.OffRims.eventually_same
#print axioms Scan.wordValid_iff_of_bits_eq
#print axioms Collision.wordValid_iff
#print axioms offRims_of_not_isIntegral
#print axioms eventually_collision
#print axioms exists_collision
#print axioms eventually_penrose_edge_collision
#print axioms eventually_penrose_edge_transport
#print axioms criticalRadius_lt_five_halves
#print axioms not_isIntegral_five_halves_sq
#print axioms placed_penrose_edges
#print axioms exists_placed_edge_at_five_halves
#print axioms Halts.exists_depth
#print axioms Halts.eventually_off_target
#print axioms Halts.exists_off_target
#print axioms EdgeTranscriptCheck.not_eventually_same_at_rim
#print axioms EdgeTranscriptCheck.placed_side_adaptive
