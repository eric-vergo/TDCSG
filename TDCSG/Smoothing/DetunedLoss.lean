/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.DetunedLossGrid
public import TDCSG.Smoothing.DeletedResonance

/-!
# Sharp nominal lengths after a lost reading at two nonzero drifts
-/

@[expose] public section

namespace TDCSG.Smoothing.DetunedLoss

open DriftIndices Walls.DeletedPulse Walls.PulseDuration

/-- Independent initial phases and independent single losses on a common clock. -/
def lost (δ : ℝ) (L t : ℕ) : Prop :=
  ∃ (x y : ℝ) (d e : ℕ) (z : ℕ → Bool), d < L ∧ e < L ∧
    errors (L - 1) (dropTick d (short δ x)) z ≤ t ∧
    errors (L - 1) (dropTick e (long δ y)) z ≤ t

/-- Test whether every pair has more than `2*t` mismatches after one loss each. -/
def separates (b a L t : ℕ) : Bool :=
  (phases 4 b a L).all fun u ↦ (phases 8 b a L).all fun v ↦
    decide (2 * t < scan (2 * t) (row 4 b a u) (row 8 b a v) (L - 1) 0 0 0 0)

variable {b a u v d e L N t : ℕ} {δ : ℝ}

private theorem congr_drop {x y x' y' : ℕ → Bool} (hx : ∀ i < L, x i = x' i)
    (hy : ∀ i < L, y i = y' i) (d e : ℕ) :
    errors (L - 1) (dropTick d x) (dropTick e y) =
      errors (L - 1) (dropTick d x') (dropTick e y') := by
  unfold errors
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [dropTick, Function.comp_apply]
  rw [hx _ (show tick d i < L by unfold tick; split <;> omega),
    hy _ (show tick e i < L by unfold tick; split <;> omega)]

/-- A finite disagreement certificate gives a collision of the actual flags. -/
theorem collision (hb : 0 < b) (hδ : |δ| ≤ 1) (hr : 1 + δ / 8 = a / (25 * (b : ℝ)))
    (hd : d < L) (he : e < L)
    (hm : errors (L - 1) (dropTick d (row 4 b a u)) (dropTick e (row 8 b a v)) ≤ 2 * t) :
    lost δ L t := by
  let x := u / (50 * (b : ℝ))
  let y := v / (50 * (b : ℝ))
  have h := SlowResonance.logistic (w := 9 / 25) (by norm_num) (by norm_num) hδ x y
  obtain ⟨z, hx, hy⟩ := common_record_iff.mpr hm
  refine ⟨x, y, d, e, z, hd, he, ?_, ?_⟩
  · rw [short, h.1, realize (by decide) hb hr u]
    exact hx
  rw [long, h.2, realize (by decide) hb hr v]
  exact hy

/-- The finite test decides the full real phase problem for every calibrated rational rate. -/
theorem separates_iff (hb : 0 < b) (hL : 0 < L) (hδ : |δ| ≤ 1)
    (hr : 1 + δ / 8 = a / (25 * (b : ℝ))) :
    separates b a L t = true ↔ ¬ lost δ L t := by
  simp only [separates, List.all_eq_true, decide_eq_true_eq, scan_iff,
    Nat.sub_add_cancel hL]
  constructor
  · rintro h ⟨x, y, d, e, z, hd, he, hx, hy⟩
    have hl := SlowResonance.logistic (w := 9 / 25) (by norm_num) (by norm_num) hδ x y
    obtain ⟨u, hu, hx'⟩ := cover (p := 4) (by decide) hb hr x L
    obtain ⟨v, hv, hy'⟩ := cover (p := 8) (by decide) hb hr y L
    rw [short, hl.1] at hx
    rw [long, hl.2] at hy
    apply (h u hu v hv d hd e he).not_ge
    rw [← congr_drop hx' hy']
    exact common_record_iff.mp ⟨z, hx, hy⟩
  intro h u _ v _ d hd e he
  exact lt_of_not_ge fun hm ↦ h (collision hb hδ hr hd he hm)

/-- To shorten a damaged record, move any later loss to the last nominal tick. -/
theorem lost.mono (h : lost δ N t) (hL : 0 < L) (hl : L ≤ N) : lost δ L t := by
  obtain ⟨x, y, d, e, z, _, _, hx, hy⟩ := h
  have cut (d : ℕ) (w : ℕ → Bool) :
      errors (L - 1) (dropTick (min d (L - 1)) w) z =
        errors (L - 1) (dropTick d w) z := by
    unfold errors
    congr 1
    exact Finset.filter_congr fun i hi ↦ by simp [dropTick, tick, Finset.mem_range.mp hi]
  refine ⟨x, y, min d (L - 1), min e (L - 1), z, by omega, by omega, ?_, ?_⟩
  · rw [cut]
    exact (errors_mono (Nat.sub_le_sub_right hl 1) _ _).trans hx
  rw [cut]
  exact (errors_mono (Nat.sub_le_sub_right hl 1) _ _).trans hy

private theorem cutoff (hN : 0 < N) (hL : 0 < L) (hs : ¬ lost δ N t)
    (hc : lost δ (N - 1) t) : lost δ L t ↔ L < N := by
  constructor
  · exact fun h ↦ lt_of_not_ge fun h' ↦ hs (h.mono hN h')
  exact fun h ↦ hc.mono hL (by omega)

set_option maxRecDepth 4096 in
/-- Last collision at negative drift, losing original ticks 7 and 2. -/
theorem negative_collision : lost (-8 / 225) 36 3 := by
  apply collision (b := 9) (a := 224) (u := 904) (v := 2705) (d := 7) (e := 2)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  decide +kernel

set_option maxRecDepth 4096 in
/-- Last collision at positive drift, losing original ticks 14 and 10. -/
theorem positive_collision : lost (8 / 175) 33 3 := by
  apply collision (b := 7) (a := 176) (u := 848) (v := 2401) (d := 14) (e := 10)
    (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
  decide +kernel

/-- Control at the same budget with the drift set to zero. -/
theorem zero_iff (hL : 0 < L) : lost 0 L 3 ↔ L < 37 :=
  DeletedResonance.lost_iff (t := 3) hL

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Evaluate the full product of phase lists and suffix scans in the kernel.
private theorem negative_test : separates 9 224 37 3 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Evaluate the full product of phase lists and suffix scans in the kernel.
private theorem positive_test : separates 7 176 34 3 = true := by decide +kernel

/-- At drift `-8/225`, order identification requires 36 surviving bits. -/
theorem negative_iff (hL : 0 < L) : lost (-8 / 225) L 3 ↔ L < 37 := by
  apply cutoff (by decide) hL _ negative_collision
  exact (separates_iff (by decide : 0 < 9) (by decide) (by norm_num)
    (a := 224) (by norm_num)).mp negative_test

/-- At drift `8/175`, order identification requires 33 surviving bits. -/
theorem positive_iff (hL : 0 < L) : lost (8 / 175) L 3 ↔ L < 34 := by
  apply cutoff (by decide) hL _ positive_collision
  exact (separates_iff (by decide : 0 < 7) (by decide) (by norm_num)
    (a := 176) (by norm_num)).mp positive_test

end TDCSG.Smoothing.DetunedLoss
