/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
import TDCSG

/-! # Downstream checks for fivefold wall length and surviving capacity -/

open Metric Set MeasureTheory
open TDCSG.CriticalRadius TDCSG.ThinWall
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity

namespace TDCSG.LengthReview

local notation "R" => criticalRadius 5

private theorem infinite_zero {r : ℝ} (hr : R ≤ r) : (orbit 5 5 r r 0).Infinite :=
  Supercritical.five_critical_coexistence.1.mono (orbit_mono 5 5 hr hr 0)

/-- One wall protects zero while cutting its entire saturation at all radii.
Above onset it has positive length and leaves an infinite component elsewhere. -/
theorem protected_common_wall {r : ℝ} (hr : R < r) :
    ∃ D : Set ℂ, IsClosed D ∧ IsNowhereDense D ∧ 0 ∉ D ∧
      (∀ s : ℝ, ∀ a ∈ orbit 5 5 s s 0, (⋃ t : ℝ, component 5 t D a).Finite) ∧
      0 < μH[1] D ∧ ∃ b, Unlimited (component 5 r D b) := by
  obtain ⟨D, hc, hn, hd, hf, _⟩ := WallPrice.exists_common_wall
    (countable_singleton (0 : ℂ)) (finite_singleton (0 : ℂ))
  have hf' (s : ℝ) (a : ℂ) (ha : a ∈ orbit 5 5 s s 0) :=
    hf 0 (mem_singleton 0) s a ha
  have hl := linear_length_bound hr (infinite_zero hr.le) hc
    (fun a ha ↦ (hf' r a ha).subset (fun _ hy ↦ mem_iUnion.mpr ⟨r, hy⟩))
  have hpos : 0 < μH[1] D := by
    by_contra! hp
    rw [le_zero_iff.mp hp, mul_zero] at hl
    exact (by positivity : 0 < ENNReal.ofReal (2 * (r - R))).not_ge hl
  obtain ⟨b, _, hb, hi, _⟩ := exists_uncut hn.isMeagre hr (show 0 < (1 : ℝ) by norm_num)
  exact ⟨D, hc, hn, fun h ↦ disjoint_left.mp hd h (mem_singleton 0), hf', hpos, b,
    (component_infinite_iff_unlimited (by decide)).mp (hb.symm ▸ hi)⟩

/-- The compact upper construction and the quadratic lower bound apply to
the same nontrivial wall and the same infinite orbit. -/
theorem compact_two_sided :
    ∃ c > (0 : ℝ), ∃ R₀ > R, ∀ r ≥ R₀, ∃ D : Set ℂ, IsCompact D ∧ 0 ∉ D ∧
      (∀ s : ℝ, ∀ a ∈ orbit 5 5 s s 0, (⋃ t ≤ r, component 5 t D a).Finite) ∧
      ENNReal.ofReal (c * r ^ 2) ≤ μH[1] D ∧
      μH[1] D ≤ ENNReal.ofReal (1800 * (r + 1) ^ 2) := by
  obtain ⟨c, hc, R₀, hR₀, hlow⟩ := quadratic_length_bound
  refine ⟨c, hc, R₀, hR₀, fun r hr ↦ ?_⟩
  have hrR := hR₀.trans_le hr
  have hr0 : 0 ≤ r := Suspension.fiveChord.radius_pos.le.trans hrR.le
  obtain ⟨D, hk, _, hd, hf, hup⟩ := WallPrice.exists_compact_wall
    (countable_singleton (0 : ℂ)) (finite_singleton (0 : ℂ)) hr0
  have hf' (s : ℝ) (a : ℂ) (ha : a ∈ orbit 5 5 s s 0) :=
    hf 0 (mem_singleton 0) s a ha
  have hl := hlow r hr 0 (infinite_zero hrR.le) D hk.isClosed
    (fun a ha ↦ (hf' r a ha).subset (fun _ hy ↦ mem_iUnion₂.mpr ⟨r, le_rfl, hy⟩))
  exact ⟨D, hk, fun h ↦ disjoint_left.mp hd h (mem_singleton 0), hf',
    hl.trans (measure_mono inter_subset_left), hup⟩

/-- Even a protected anchor with a uniform finite endpoint set need not
certify orbit-wide fragmentation. The same orbit retains unbounded capacity. -/
theorem one_anchor_zero_price {r : ℝ} (hr : R ≤ r) :
    ∃ F : Set ℂ, F.Finite ∧ 0 ∉ F ∧ μH[1] F = 0 ∧
      (⋃ t : ℝ, component 5 t F 0).Finite ∧
      ∃ a ∈ orbit 5 5 r r 0, a ≠ 0 ∧ Unlimited (component 5 r F a) := by
  let E := range (fun i : WallPrice.Index ↦ WallPrice.phase i 0)
  have he : E.Finite := finite_range _
  obtain ⟨c, hc⟩ := he.exists_notMem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (he.isClosed.isOpen_compl.mem_nhds hc)
  obtain ⟨F, hF, hf, hall⟩ := WallPrice.near_lines c hε 0
  have hzero : 0 ∉ F := by
    intro hz
    obtain ⟨i, hi⟩ := hF 0 hz
    exact hball (mem_ball.mpr hi) ⟨i, rfl⟩
  have hcut := hall F Subset.rfl
  obtain ⟨a, ha, _, hu⟩ := exists_unlimited_of_finite (by decide) (infinite_zero hr) hf
  have hne : a ≠ 0 := by
    rintro rfl
    exact hu.infinite (hcut.subset (fun _ hy ↦ mem_iUnion.mpr ⟨r, hy⟩))
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact ⟨F, hf, hzero, hf.countable.measure_zero _, hcut, a, ha, hne, hu⟩

/-- A removed exterior anchor can reappear after truncation. -/
theorem exterior_truncation_changes_component :
    component 5 0 ({(2 : ℂ)} ∩ closedBall 0 1) 2 ≠ component 5 0 {2} 2 := by
  intro h
  have ho : (2 : ℂ) ∉ closedBall 0 1 := by norm_num [mem_closedBall, dist_zero_right]
  have hm : (2 : ℂ) ∈ component 5 0 ({(2 : ℂ)} ∩ closedBall 0 1) 2 :=
    mem_component_self.mpr (fun hz ↦ ho hz.2)
  rw [h] at hm
  exact (mem_component_self.mp hm) (mem_singleton 2)

/-- Two successive deletions of the current anchor force two genuine restarts.
The final survivor has the sharp width criterion at every dimension at least two. -/
theorem two_forced_restarts :
    ∃ a ∈ orbit 5 5 R R 0, a ≠ 0 ∧ Unlimited (component 5 R {0} a) ∧
      ∃ b ∈ component 5 R {0} a, b ≠ a ∧
        ∀ k ≥ 2, ∀ m, Fits (component 5 R ({0} ∪ {a}) b) m k ↔ 2 * k ≤ m := by
  obtain ⟨a, ha, _, hu⟩ := exists_unlimited_of_finite (by decide) (infinite_zero le_rfl)
    (finite_singleton (0 : ℂ))
  have hi := hu.infinite
  obtain ⟨b, hb, _, hv⟩ := exists_unlimited_after_finite (by decide) hi (finite_singleton a)
  have removed_anchor {D : Set ℂ} {x : ℂ} (hx : x ∈ D) :
      ¬ Unlimited (component 5 R D x) := by
    intro h
    apply h.infinite
    apply finite_empty.subset
    rintro y ⟨w, hw, _⟩
    exact (hw.start hx).elim
  refine ⟨a, ha, ?_, hu, b, hb, ?_, fun k hk m ↦ hv.fits_iff hk⟩
  · rintro rfl
    exact removed_anchor (mem_singleton 0) hu
  · intro he
    subst b
    exact removed_anchor (Or.inr (mem_singleton a)) hv

/-- Order two fails the one-arrival-per-line geometric lemma. -/
theorem half_turn_line_counterprobe :
    ¬ {z ∈ realAffineLine ((0 : ℂ), (1 : ℂ)) |
      Letter.glob 2 .a z ∈ realAffineLine ((0 : ℂ), (1 : ℂ))}.Subsingleton := by
  have hf : Letter.factor 2 .a = -1 := by
    have h : 2 * (Real.pi : ℂ) * Complex.I / (2 : ℕ) = Real.pi * Complex.I := by
      push_cast
      ring
    simp only [Letter.factor, h, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hm (t : ℝ) : (t : ℂ) ∈
      {z ∈ realAffineLine ((0 : ℂ), (1 : ℂ)) |
        Letter.glob 2 .a z ∈ realAffineLine ((0 : ℂ), (1 : ℂ))} := by
    refine ⟨⟨t, by simp⟩, ⟨-2 - t, ?_⟩⟩
    rw [Letter.glob, hf]
    change (0 : ℂ) + (↑(-2 - t : ℝ) : ℂ) * 1 = -1 + -1 * ((t : ℂ) - -1)
    push_cast
    ring
  intro h
  have he := h (hm 0) (hm 1)
  norm_num at he

#print axioms protected_common_wall
#print axioms compact_two_sided
#print axioms one_anchor_zero_price
#print axioms exterior_truncation_changes_component
#print axioms two_forced_restarts
#print axioms half_turn_line_counterprobe

end TDCSG.LengthReview
