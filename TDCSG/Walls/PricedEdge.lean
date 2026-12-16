/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PricedEdgeBasic
public import TDCSG.Walls.EdgeTranscriptAdaptive
import all TDCSG.Walls.EdgeTranscript
import all TDCSG.Walls.EdgeTranscriptAdaptive
import TDCSG.Walls.StarLower

/-!
# Cost and bit depth on a placed Penrose side
-/

@[expose] public section

open Filter Metric Set TDCSG.CriticalRadius
open scoped goldenRatio Topology

namespace TDCSG.Five.PricedEdge

open EdgeTranscript Scan Label Tiling.Rhombs

local notation "r₅" => (5 / 2 : ℝ)
local notation "R" => criticalRadius 5

/-- The physical size of a golden shift at each index. -/
theorem norm_chordScale (j : ℕ) :
    ‖chordScale j‖ = (φ - 1) ^ j * ‖2 * Cyc.embed pointE‖ := by
  rw [chordScale, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio)]

/-- Three extra deflation steps suffice for the vertex clearance. -/
theorem golden_clearance_of_index {k j : ℕ} (hkj : k + 3 ≤ j) :
    ‖chordScale j‖ < ‖chordScale k‖ / 4 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkj
  have hτ₀ := sub_pos.mpr Real.one_lt_goldenRatio
  have hτ₁ : φ - 1 ≤ 1 := by linarith [Real.goldenRatio_lt_two]
  have hp : (φ - 1) ^ 3 < 1 / 4 := by
    have ht : (φ - 1) ^ 3 = 2 * φ - 3 := by
      linear_combination (φ - 2) * Real.goldenRatio_sq
    rw [ht]
    have hs : Real.sqrt 5 < 9 / 4 := by rw [Real.sqrt_lt'] <;> norm_num
    change 2 * ((1 + Real.sqrt 5) / 2) - 3 < 1 / 4
    linarith
  have hk := norm_pos_iff.mpr (chordScale_ne_zero k)
  rw [norm_chordScale k] at hk
  rw [norm_chordScale, norm_chordScale, pow_add, pow_add]
  calc
    _ = ((φ - 1) ^ k * ‖2 * Cyc.embed pointE‖) * ((φ - 1) ^ 3 * (φ - 1) ^ s) := by ring
    _ ≤ ((φ - 1) ^ k * ‖2 * Cyc.embed pointE‖) * ((φ - 1) ^ 3 * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_one₀ hτ₀.le hτ₁)
        (by positivity)) hk.le
    _ < _ := by
      rw [mul_one, div_eq_mul_one_div]
      exact mul_lt_mul_of_pos_left hp hk

/-- The four Penrose windows give a global clearance about each scaled vertex. -/
theorem scaled_penrose_separation {m k : ℕ} {a b : ℂ}
    (ha : a ∈ (chordScale k * ·) '' penroseSide m)
    (hb : b ∈ (chordScale k * ·) '' penroseSide m) (hne : a ≠ b) :
    ‖chordScale k‖ / 4 ≤ dist b a := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  obtain ⟨_, hc⟩ := (GoldenPair.commonWindow_side m).differences hx
  obtain ⟨v, hv, hv', -⟩ := hc y hy
  have hn : proj v ≠ 0 := by
    rw [hv, sub_ne_zero]
    exact fun e ↦ hne (by rw [e])
  have h := (GoldenPair.norm_product hn).trans
    (mul_le_mul_of_nonneg_left hv' (norm_nonneg (proj v)))
  rw [hv] at h
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr h)
    (norm_nonneg _)

private theorem shifted_site {a : ℂ} {m k j : ℕ} (h : a ∈ Central r₅)
    (ha : a ∈ (chordScale k * ·) '' penroseSide m)
    (hcore : ‖chordScale j‖ < r₅ - R - ‖a‖)
    (hclear : ‖chordScale j‖ < ‖chordScale k‖ / 4) :
    a + chordScale j ∈ Central r₅ \ ((chordScale k * ·) '' penroseSide m) := by
  refine ⟨add_chordScale_mem_central h ?_, fun hb ↦ ?_⟩
  · rw [mem_ball, dist_zero_right]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · have hne : a ≠ a + chordScale j := by
      intro he
      exact chordScale_ne_zero j (add_right_inj a |>.mp (he.symm.trans (add_zero a).symm))
    have hd := scaled_penrose_separation ha hb hne
    rw [dist_eq_norm, add_sub_cancel_left] at hd
    exact hclear.not_ge hd

/-- A single quantitative cutoff gives central unused endpoints and the two
complete bounded records at the very same golden shift. -/
theorem collision_at_scale {a b : ℂ} {m k j L M N : ℕ}
    (ha : a ∈ Central r₅) (hb : b ∈ Central r₅)
    (haS : a ∈ (chordScale k * ·) '' penroseSide m) (hbS : b ∈ (chordScale k * ·) '' penroseSide m)
    (hL : a ∈ depthImage r₅ L) (hM : b ∈ depthImage r₅ M)
    (hcore : ‖chordScale j‖ < r₅ - R - max ‖a‖ ‖b‖)
    (hclear : ‖chordScale j‖ < ‖chordScale k‖ / 4)
    (hbits : 550 * (((max L M : ℕ) : ℝ) + N + 1) ^ 2 * ‖chordScale j‖ < 1) :
    Collision r₅ N ((chordScale k * ·) '' penroseSide m) a b (chordScale j) := by
  have test {x : ℂ} {n : ℕ} (hn : n ≤ max L M) (hx : x ∈ depthImage r₅ n) :
      Same 5 r₅ N x (x + chordScale j) := by
    apply same_of_depthImage hx
    rw [dist_eq_norm, ← neg_sub, norm_neg, add_sub_cancel_left]
    refine lt_of_le_of_lt ?_ hbits
    gcongr
  exact ⟨shifted_site ha haS (hcore.trans_le (by gcongr; exact le_max_left ..)) hclear,
    shifted_site hb hbS (hcore.trans_le (by gcongr; exact le_max_right ..)) hclear,
    test (le_max_left ..) hL, test (le_max_right ..) hM⟩

/-- The least cost of a shifted endpoint satisfies the same separation
constraint as every supplied route to it. -/
theorem shifted_zeroCost {r : ℝ} {a h : ℂ} {L : ℕ} (ha : a ∈ depthImage r L)
    (hb : a + h ∈ orbit 5 5 r r 0) (hne : h ≠ 0) :
    1 ≤ longChord * ((L : ℝ) + zeroCost hb) * ‖h‖ := by
  have hab : a ≠ a + h := by
    intro he
    exact hne (add_right_inj a |>.mp (he.symm.trans (add_zero a).symm))
  have hc := endpoint_separation ha (mem_depthImage_zeroCost hb) hab
  rwa [dist_eq_norm, ← neg_sub, norm_neg, add_sub_cancel_left] at hc

private theorem internal_shift {r : ℝ} {a : ℂ} {j : ℕ} (ha : a ∈ orbit 5 5 r r 0)
    (hb : a + chordScale j ∈ orbit 5 5 r r 0) :
    ‖starInternal (a + chordScale j) - starInternal a‖ = longChord * (2 * φ ^ j) := by
  obtain ⟨u, ⟨_, hu⟩, -⟩ := orbit_zero_lift ha
  obtain ⟨v, ⟨_, hv⟩, -⟩ := orbit_zero_lift hb
  have hp : proj (v - u) = chordScale j * internal (basis 0) := by
    rw [map_sub, hv, hu, add_sub_cancel_left, internal_basis, dir_zero, one_pow, mul_one]
  have h := norm_internal_of_chordScale hp
  rwa [internal_sub, proj_basis, dir_zero, norm_one, mul_one,
    ← starInternal_proj v, ← starInternal_proj u, hv, hu] at h

/-- Along the chosen golden shifts, both route lengths together cost at least
twice the corresponding power of the golden ratio. -/
theorem shifted_zeroCost_scale {r : ℝ} {a : ℂ} {j L : ℕ}
    (ha : a ∈ depthImage r L) (hb : a + chordScale j ∈ orbit 5 5 r r 0) :
    2 * φ ^ j ≤ (L : ℝ) + zeroCost hb := by
  have h := internal_shift (depthImage_subset_orbit _ _ ha) hb
  have hi := depthImage_internal_le ha
  have hj := depthImage_internal_le (mem_depthImage_zeroCost hb)
  apply le_of_mul_le_mul_left _ longChord_pos
  rw [← h, mul_add]
  exact (norm_sub_le ..).trans (add_le_add hj hi |>.trans_eq (add_comm ..))

/-- On a fixed smaller central patch the zero-orbit cost has an upper bound
of the same order along the golden shifts. -/
theorem shifted_zeroCost_scale_upper {r ρ : ℝ} {a : ℂ} (hρ : 0 < ρ)
    (hr : ρ < r - R) (ha : a ∈ orbit 5 5 r r 0) :
    ∃ C : ℕ, 0 < C ∧ ∀ j : ℕ, ∀ hb : a + chordScale j ∈ orbit 5 5 r r 0,
      ‖a + chordScale j‖ ≤ ρ →
        zeroCost hb ≤ C * (⌈‖starInternal a‖ + longChord * (2 * φ ^ j)⌉₊ + 1) := by
  obtain ⟨C, hC, hc⟩ := mem_depthImage_of_internal_le hρ hr
  refine ⟨C, hC, fun j hb hfit ↦ zeroCost_le hb (hc _ _ hb hfit ?_)⟩
  refine le_trans ?_ (Nat.le_ceil _)
  rw [← internal_shift ha hb]
  nth_rw 1 [← sub_add_cancel (starInternal (a + chordScale j)) (starInternal a)]
  exact (norm_add_le ..).trans_eq (add_comm ..)

/-- Any disk bit queried from either endpoint at the bounded depth agrees. -/
theorem probe_answer_eq_of_same {N : ℕ} {a b c d : ℂ} {q : Probe}
    (hq : q.word.length + 1 ≤ N) (ha : Same 5 r₅ N a c) (hb : Same 5 r₅ N b d) :
    q.answer r₅ a b = q.answer r₅ c d :=
  q.answer_eq hq ha hb

private theorem global_translation_of_matches {a b h : ℂ} {w : List Letter} (hn : h ≠ 0)
    (h₀ : globalWord 5 w a = b) (h₁ : globalWord 5 w (a + h) = b + h) (z : ℂ) :
    globalWord 5 w z = z + (b - a) := by
  obtain ⟨d, v, -, hg, -, -⟩ := globalWord_affine_bound w
  rw [hg] at h₀ h₁ ⊢
  have hprod : (dir d - 1) * h = 0 := by linear_combination h₁ - h₀
  have hd : dir d = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hn)
  rw [hd, one_mul] at h₀ ⊢
  linear_combination h₀

/-- At sufficiently deep placement scales an actual rhomb side, with its least
zero-orbit endpoint costs, comes with a single translation word. Whenever the
golden shift meets the stated clearance and depth cutoffs, both new endpoints
are unused and give the same records and the same transport. -/
theorem exists_placed_edge (m : ℕ) :
    ∃ (t : rhombTiles (penroseSide m)) (z : ℂ) (i l : Fin 5),
      (0 : ℂ) ∈ (place t : Set ℂ) ∧ i ≠ l ∧ (place t : Set ℂ) = gridRhomb z i l ∧
      PenroseEdge m z (z + dir i) ∧
      ∀ᶠ k : ℕ in atTop,
        let a := chordScale k * z
        let b := chordScale k * (z + dir i)
        let S := (chordScale k * ·) '' penroseSide m
        ∃ (ha : a ∈ Central r₅) (hb : b ∈ Central r₅) (w : List Letter),
          a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
          WordValid 5 r₅ w a a ∧ applyWord 5 r₅ w a = b ∧
          ∀ j N : ℕ,
            let h := chordScale j
            let D := max N w.length
            let L := max (zeroCost ha.1) (zeroCost hb.1)
            ‖h‖ < r₅ - R - max ‖a‖ ‖b‖ → ‖h‖ < ‖chordScale k‖ / 4 →
            550 * ((L : ℝ) + D + 1) ^ 2 * ‖h‖ < 1 →
            Collision r₅ D S a b h ∧
              WordValid 5 r₅ w (a + h) (a + h) ∧ applyWord 5 r₅ w (a + h) = b + h := by
  obtain ⟨t, z, i, l, ht, hil, heq, he, hscale⟩ := exists_placed_edge_at_five_halves m
  refine ⟨t, z, i, l, ht, hil, heq, he, ?_⟩
  filter_upwards [hscale] with k hk
  obtain ⟨ha, hb, w, hw, hm, hmatches⟩ := hk
  have haS := mem_image_of_mem (chordScale k * ·) he.1
  have hbS := mem_image_of_mem (chordScale k * ·) he.2.1
  have hne : chordScale k * z ≠ chordScale k * (z + dir i) := by
    intro h
    have e := mul_left_cancel₀ (chordScale_ne_zero k) h
    exact dir_ne_zero i (by linear_combination -e)
  obtain ⟨j₀, _, hw₀, hm₀⟩ := (hmatches 0).exists
  have hg := global_translation_of_matches (chordScale_ne_zero j₀)
    ((replay hw rfl).symm.trans hm) ((replay hw₀ rfl).symm.trans hm₀)
  refine ⟨ha, hb, w, haS, hbS, hne, hw, hm, fun j N hcore hclear hbits ↦ ?_⟩
  have hc := collision_at_scale (N := max N w.length) ha hb haS hbS (mem_depthImage_zeroCost ha.1)
    (mem_depthImage_zeroCost hb.1) hcore hclear hbits
  have hs := hc.2.2.1 w (le_max_right ..)
  refine ⟨hc, (wordValid_iff_of_bits_eq hs hs).mp hw, ?_⟩
  rw [replay hw hs, hg]
  ring

end TDCSG.Five.PricedEdge

end
