/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.OffsetShift
public import TDCSG.Walls.PenroseWindow
public import TDCSG.Walls.DecagonRegular

/-!
# Penrose patches from four consecutive uncoloured observations

Take the common points two stages apart and require all five neighbours.
Two successive instances of this test supply the four scaled layers.
-/

@[expose] public section

open Filter Topology TDCSG.Five TDCSG.Five.Label
open scoped goldenRatio Pointwise Real ComplexConjugate

namespace TDCSG.Five.Label

/-- The Penrose patch selected by approaching the origin on the signed real ray. -/
def penroseSide (k : ℕ) : Set ℂ :=
  {z | ∀ᶠ ε : ℝ in 𝓝[>] 0, z ∈ penroseWindow ((-1 : ℂ) ^ k * ε)}

end TDCSG.Five.Label

namespace TDCSG.Exterior

/-- The four-window construction using only observed points at stages k through k + 3. -/
noncomputable def observerPenrose (r : ℝ) (k : ℕ) : Set ℂ :=
  fiveNeighbors (persistentObserver r k) ∪
    (((φ : ℂ) - 1) • fiveNeighbors (persistentObserver r (k + 1))) ∪
    ((-((φ : ℂ) - 1)) • fiveNeighbors (persistentObserver r k)) ∪
    ((-1 : ℂ) • fiveNeighbors (persistentObserver r (k + 1)))

private theorem shifted_bound {a : Label} (ha : weight a = 0) {u : ℂ} (hu : ‖u‖ ≤ 1)
    (hg : internalGauge (internal a + u) ≤ 2 * (2 + (φ - 1))) :
    ‖internal a‖ ≤ 2 * 2 * φ := by
  have h : internalGauge (internal a) ≤ 2 * 2 * (2 + (φ - 1)) := by
    apply (internalGauge_le_scaled_iff _).mpr
    intro i
    have hs := internalGauge_le_budget_iff.mp hg i
    have ht : |(u * conj (dir i)).re| ≤ 1 := (Complex.abs_re_le_norm (u * conj (dir i))).trans
      (by rw [norm_mul, Complex.norm_conj, norm_dir, mul_one]; exact hu)
    rw [add_mul, Complex.add_re, decagon_apothem] at hs
    rw [decagon_apothem]
    obtain ⟨hl, hr⟩ := abs_le.mp hs
    obtain ⟨hl', hr'⟩ := abs_le.mp ht
    exact abs_le.mpr ⟨by linarith [Real.goldenRatio_pos], by linarith [Real.goldenRatio_pos]⟩
  simpa using norm_internal_le_of_labelGauge (p := 2) (q := 1) (by decide) ha
    (by simpa [labelGauge_eq_internalGauge ha] using h)

private theorem eventually_small_shift :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : ℕ, ‖(-1 : ℂ) ^ k * ε‖ ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with ε hε hε' k
  change 0 < ε at hε
  simpa [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hε] using hε'.le

private theorem eventually_shift_iff (R : ℝ) (k : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z : ℂ, ‖z‖ ≤ R →
      ((∃ a : Label, weight a = 0 ∧ proj a = z ∧ OffsetWindow k a) ↔
        z ∈ shiftedSwitchLimit ((-1 : ℂ) ^ k * ε)) := by
  have hs := finite_window 0 R (2 * 2 * φ)
  filter_upwards [eventually_small_shift, (eventually_all_finite hs).mpr
    (fun a ha ↦ eventually_offsetWindow_iff_shift k ha.1)] with ε hε hk z hz
  simp only [shiftedSwitchLimit, Set.mem_ofPred_eq, ← internalGauge_le_budget_iff]
  refine exists_congr fun a ↦ and_congr_right fun ha ↦ and_congr_right fun he ↦ ?_
  by_cases hu : ‖internal a‖ ≤ 2 * 2 * φ
  · exact hk a ⟨ha, he.symm ▸ hz, hu⟩
  · refine iff_of_false ?_ (mt (shifted_bound ha (hε k)) hu)
    intro hw
    obtain ⟨δ, hδ, hh⟩ := (eventually_small_shift.and
      (eventually_offsetWindow_iff_shift k ha)).exists
    exact hu (shifted_bound ha (hδ k) (hh.mp hw))

private theorem eventually_shift_uniform (R : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : ℕ, ∀ z : ℂ, ‖z‖ ≤ R →
      ((∃ a : Label, weight a = 0 ∧ proj a = z ∧ OffsetWindow k a) ↔
        z ∈ shiftedSwitchLimit ((-1 : ℂ) ^ k * ε)) := by
  filter_upwards [eventually_shift_iff R 0, eventually_shift_iff R 1] with ε he ho k
  rcases Nat.even_or_odd k with hk | hk
  · simpa only [OffsetWindow, hk.neg_one_pow, pow_zero,
      iff_false_intro (Nat.not_odd_iff_even.mpr hk), iff_false_intro (by decide : ¬Odd 0)] using he
  · simpa only [OffsetWindow, hk.neg_one_pow, pow_one, iff_true_intro hk,
      iff_true_intro (by decide : Odd 1)] using ho

private theorem scaled_neighbors_iff {R : ℝ} {S U : Set ℂ}
    (hs : ∀ z : ℂ, ‖z‖ ≤ φ * R + 1 → (z ∈ S ↔ z ∈ U))
    {c z : ℂ} (hc : φ - 1 ≤ ‖c‖) (hz : ‖z‖ ≤ R) :
    z ∈ c • fiveNeighbors S ↔ z ∈ c • fiveNeighbors U := by
  rw [Set.mem_smul_set, Set.mem_smul_set]
  refine exists_congr fun w ↦ and_congr_left fun he ↦ ?_
  have hw : ‖w‖ ≤ φ * R := by
    change c * w = z at he
    rw [← he, norm_mul] at hz
    calc
      ‖w‖ = φ * ((φ - 1) * ‖w‖) := by linear_combination -‖w‖ * Real.goldenRatio_sq
      _ ≤ φ * R := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hc (norm_nonneg w)).trans hz) Real.goldenRatio_pos.le
  exact forall_congr' fun i ↦ hs (w - dir i)
    ((norm_sub_le _ _).trans (add_le_add hw (norm_dir i).le))

private theorem div_phi_tendsto :
    Tendsto (fun ε : ℝ ↦ ε / φ) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).div_const φ
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact div_pos hε Real.goldenRatio_pos

/-- A single stage threshold and a single displacement tolerance work on a fixed
ball for all disk radii and both parities. -/
theorem eventually_observerPenrose_eq (R : ℝ) :
    ∃ N : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k ≥ N, ∀ r : ℝ, 0 < r →
      observerPenrose r k ∩ Metric.closedBall 0 R =
        penroseWindow ((-1 : ℂ) ^ k * ε) ∩ Metric.closedBall 0 R := by
  let B := φ * R + 1
  obtain ⟨N, hn⟩ := eventually_atTop.mp (eventually_persistentObserver_iff B)
  refine ⟨N, ?_⟩
  have hs := eventually_shift_uniform B
  filter_upwards [hs, div_phi_tendsto.eventually hs] with ε he hd k hk r hr
  have hk' : N ≤ k + 1 := by omega
  let u := (-1 : ℂ) ^ k * ε
  have h₁ (z : ℂ) (hz : ‖z‖ ≤ B) :
      z ∈ persistentObserver r k ↔ z ∈ shiftedSwitchLimit u :=
    (hn k hk r hr z hz).trans (he k z hz)
  have h₂ (z : ℂ) (hz : ‖z‖ ≤ B) :
      z ∈ persistentObserver r (k + 1) ↔ z ∈ shiftedSwitchLimit (-u / φ) := by
    rw [hn _ hk' r hr z hz, hd (k + 1) z hz,
      show (-1 : ℂ) ^ (k + 1) * ↑(ε / φ) = -u / φ by
        unfold u; rw [Complex.ofReal_div, pow_succ]; ring]
  have h₃ (z : ℂ) (hz : ‖z‖ ≤ B) :
      z ∈ persistentObserver r k ↔ z ∈ shiftedSwitchLimit (u / φ) := by
    rw [hn k hk r hr z hz, hd k z hz, Complex.ofReal_div, ← mul_div_assoc]
  have h₄ (z : ℂ) (hz : ‖z‖ ≤ B) :
      z ∈ persistentObserver r (k + 1) ↔ z ∈ shiftedSwitchLimit (-u) := by
    rw [hn _ hk' r hr z hz, he (k + 1) z hz, pow_succ, mul_neg_one, neg_mul]
  have hτ : φ - 1 ≤ ‖(φ : ℂ) - 1‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  have ho : φ - 1 ≤ ‖(1 : ℂ)‖ := by rw [norm_one]; linarith [Real.goldenRatio_lt_two]
  rw [observerPenrose, penroseWindow_eq_fiveNeighbors]
  ext z
  rw [Set.mem_inter_iff, Set.mem_inter_iff]
  apply and_congr_left
  intro hz
  have hb : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz
  have h₁' := scaled_neighbors_iff h₁ ho hb
  rw [one_smul, one_smul] at h₁'
  simp only [Set.mem_union]
  exact or_congr (or_congr (or_congr h₁' (scaled_neighbors_iff h₂ hτ hb))
    (scaled_neighbors_iff h₃ (by rwa [norm_neg]) hb))
    (scaled_neighbors_iff h₄ (by rwa [norm_neg]) hb)

/-- Every bounded patch extracted from the four observations eventually agrees
exactly with the corresponding one-sided Penrose model. -/
theorem eventually_observerPenrose_eq_side (R : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r →
      observerPenrose r k ∩ Metric.closedBall 0 R = penroseSide k ∩ Metric.closedBall 0 R := by
  obtain ⟨N, hn⟩ := eventually_observerPenrose_eq R
  filter_upwards [eventually_ge_atTop N] with k hk r hr
  ext z
  constructor
  · intro hz
    refine ⟨?_, hz.2⟩
    filter_upwards [hn] with ε he
    exact ((Set.ext_iff.mp (he k hk r hr) z).mp hz).1
  · rintro ⟨hz, hb⟩
    obtain ⟨ε, he, hε⟩ := (hn.and hz).exists
    exact (Set.ext_iff.mp (he k hk r hr) z).mpr ⟨hε, hb⟩

end TDCSG.Exterior

end
