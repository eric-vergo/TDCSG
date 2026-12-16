/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.CubicItineraryPlacement
public import TDCSG.CriticalRadius.SturmianScaleHolonomy
import TDCSG.CriticalRadius.SeedThreshold
import TDCSG.Family.RepeatWord

/-!
# From a collapsing scale to a common cubic base
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.CubicItinerary

open Set Submodule CubicRank

variable {a : ℝ} {p v : ℂ}

open Scale QuarticTracks Family Continuation Filter Metric
open scoped Topology

variable {n : ℕ} {r s δ : ℝ}

/-- One fixed base serves every eligible slope at every enlargement and scale cutoff. -/
def Common (n : ℕ) (r : ℝ) (p : ℂ) : Prop :=
  ∀ a : ℝ, Irrational a → a ∈ Ioo 0 1 → (a : ℂ) ∈ cyclotomicField n →
    ∀ s > r, ∀ ε > (0 : ℝ), ∃ v w, ‖v‖ < ε ∧ Placed n n s p v a w

/-- A line at every enlarged cutoff suffices at this base. -/
theorem common_of_lines (hn : 3 ≤ n) (hd : n.totient = 6)
    (h : ∀ δ > 0, Line n (space n (r + δ) p δ)) : Common n r p := by
  intro a ha hi hk s hs ε hε
  let δ := min ε ((s - r) / 9)
  have hδ : 0 < δ := lt_min hε (by linarith)
  obtain ⟨v, w, hv, hw⟩ := of_line (m := n) (n := n) (r := r + δ) (c := p) (p := p)
    (by simpa) (by simpa) ha hi (by simpa) hδ (by simpa only [Nat.lcm_self, space] using h δ hδ)
    (s := s) (by rw [dist_self]; linarith [show δ ≤ (s - r) / 9 from min_le_right _ _])
  exact ⟨v, w, hv.trans_le (min_le_left _ _), hw⟩

private theorem seam (h : AtScale n a r v) (ha : 0 < a) :
    ∃ p : ℂ, ‖p‖ ≤ r + 1 ∧ ∀ b : Bool, ∃ w : List Letter, WordValid n r w p p ∧
      ∀ y, globalWord n w y = y + (if b then a - 1 else a) • v := by
  obtain ⟨hv, w, c, hw, hc⟩ := h
  have hr : 0 ≤ r := le_trans (le_max_of_le_left
    (le_max_of_le_left (wordCost_nonneg _ _ _))) hc
  simp only [selectedCost, max_le_iff, wordCost_le_iff hr] at hc
  let p := c + (1 - a) • v
  have h₀ : WordValid n r (w false) p p := hc.1.2
  refine ⟨p, ?_, fun b ↦ ⟨w b, by cases b; exacts [h₀, hc.2.1], hw b⟩⟩
  cases he : w false with
  | nil =>
    have hm := hw false 0
    simp [he, globalWord, ha.ne', hv] at hm
  | cons l u =>
    rw [he] at h₀
    have h₁ : ‖l.center‖ = 1 := by cases l <;> simp [Letter.center, leftCenter, rightCenter]
    apply (norm_le_norm_sub_add p l.center).trans
    rw [← dist_eq_norm, h₁]
    exact add_le_add (mem_closedBall.mp h₀.1) le_rfl

private theorem pair_at {q : ℂ} (hn : n ≠ 0) (hi : a ∈ Ioo 0 1)
    (hw : ∀ b : Bool, ∃ w : List Letter, WordValid n r w q q ∧
      ∀ y, globalWord n w y = y + (if b then a - 1 else a) • v)
    (hs : r + dist q p ≤ s) (hv : ‖v‖ ≤ δ) :
    v ∈ span ℤ (shifts n n s p δ) ∧ a • v ∈ span ℤ (shifts n n s p δ) := by
  have mem (b : Bool) : (if b then a - 1 else a) • v ∈ span ℤ (shifts n n s p δ) := by
    obtain ⟨w, hw, he⟩ := hw b
    apply subset_span
    rw [mem_shifts_iff hn]
    constructor
    · rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hv
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_le] <;>
        constructor <;> linarith [hi.1, hi.2]
    have hp : WordValid n s w p p := by
      rw [dist_comm, dist_eq_norm] at hs
      simpa only [add_sub_cancel] using (wordValid_add (v := p - q) hw).mono hs
    have ht : p + (if b then a - 1 else a) • v ∈ frameEndpoints n s p 1 :=
      ⟨w, hp, fun y ↦ by rw [he]; ring⟩
    refine ⟨1, 0, .one, ?_⟩
    simpa using (mem_frameEndpoints_iff_reachableFrame hn).mp ht
  refine ⟨?_, mem false⟩
  simpa only [Bool.false_eq_true, ↓reduceIte, sub_smul, one_smul, sub_sub_cancel]
    using sub_mem (mem false) (mem true)

/-- Compactness of the seams turns a family of shrinking placements with varying bases
into cubic lines at a single base, uniformly over the enlarged cutoffs. -/
theorem lines_of_small (hn : 3 ≤ n) (hd : n.totient = 6) (ha : Irrational a)
    (hi : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ cyclotomicField n) (h : Scale.Small n a) :
    ∃ p, ∀ δ > 0, Line n (space n (criticalRadius n + δ) p δ) := by
  have hn₀ : n ≠ 0 := by omega
  let F := criticalRadius n
  let ε (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  have hp (k) : 0 < ε k := by unfold ε; positivity
  choose v hv hl using fun k ↦ h (F + ε k) (lt_add_of_pos_right _ (hp k)) (ε k) (hp k)
  choose q hq hw using fun k ↦ seam (hv k) hi.1
  have hb (k) : q k ∈ closedBall (0 : ℂ) (F + 2) := by
    rw [mem_closedBall, dist_zero_right]
    have hu : ε k ≤ 1 := by unfold ε; rw [div_le_iff₀ (by positivity)]; simp
    linarith [hq k]
  obtain ⟨p, -, f, hf, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  refine ⟨p, fun δ hδ ↦ ?_⟩
  let S := shifts n n (F + δ) p δ
  have hsize : ∀ x ∈ S, ∃ H, CyclotomicSize n H x := by
    intro x hx
    simpa only [Nat.lcm_self] using shifts_size (Nat.lcm_ne_zero hn₀ hn₀) hx
  apply (pairs_iff_line hn hd hsize ha hk).mp
  intro d hd
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k, hk₁, hk₂⟩ := ((tendsto_nhds.mp ht _ (half_pos hδ)).and
    ((hε.comp hf.tendsto_atTop).eventually (gt_mem_nhds (lt_min hd (half_pos hδ))))).exists
  change dist (q (f k)) p < δ / 2 at hk₁
  obtain ⟨h₁, h₂⟩ : ε (f k) < d ∧ ε (f k) < δ / 2 := lt_min_iff.mp hk₂
  have hm := pair_at (p := p) (s := F + δ) (δ := δ) hn₀ hi (hw (f k))
    (by linarith) (by linarith [hl (f k)])
  exact ⟨v (f k), hm.1, (hv (f k)).1, (hl (f k)).trans h₁, hm.2⟩

theorem Common.small (h : Common n (criticalRadius n) p) (hn : n ≠ 0) (ha : Irrational a)
    (hi : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ cyclotomicField n) : Scale.Small n a := by
  intro s hs ε hε
  obtain ⟨v, w, hv, hw⟩ := h a ha hi hk s hs ε hε
  have hne : (infiniteRadii n).Nonempty :=
    ⟨s, infinite_GG_of_infinite_orbit (hw.infinite (Nat.lcm_ne_zero hn hn))⟩
  have hs₀ : 0 ≤ s := le_trans zero_le_one ((one_le_criticalRadius hne).trans hs.le)
  have expand (b : Bool) := expand_mixed (Nat.lcm_ne_zero hn hn) (w (false, b))
  simp only [Nat.lcm_self] at expand
  choose u he hu using expand
  have valid (b : Bool) (t) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (hu b s _).mpr (hw.active _ t ht)
  have ht : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hi.2], by linarith [hi.1]⟩
  refine ⟨v, ⟨hw.ne, u, p, fun b y ↦ (he b y).trans (hw.shift _ _), ?_⟩, hv⟩
  simp only [selectedCost, max_le_iff, wordCost_le_iff hs₀]
  refine ⟨⟨?_, valid false _ ht⟩, valid true _ ht, ?_⟩
  · simpa using valid false 0 ⟨le_rfl, zero_le_one⟩
  · simpa using valid true 1 ⟨zero_le_one, le_rfl⟩

/-- One collapsing slope is equivalent to one common critical seed for every
cubic itinerary. Placement is asserted only at strict enlargements. -/
theorem small_iff_common (hn : 3 ≤ n) (hd : n.totient = 6) (ha : Irrational a)
    (hi : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ cyclotomicField n) :
    Scale.Small n a ↔ ∃ p, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite ∧
      Common n (criticalRadius n) p := by
  have hn₀ : n ≠ 0 := by omega
  constructor
  · intro h
    obtain ⟨p, hp⟩ := lines_of_small hn hd ha hi hk h
    have hc := common_of_lines hn hd hp
    have horb (s) (hs : criticalRadius n < s) : (orbit n n s s p).Infinite := by
      obtain ⟨_, _, -, hw⟩ := hc a ha hi hk s hs 1 one_pos
      exact hw.infinite (Nat.lcm_ne_zero hn₀ hn₀)
    have hr : (infiniteRadii n).Nonempty :=
      ⟨_, infinite_GG_of_infinite_orbit (horb _ (lt_add_one _))⟩
    exact ⟨p, (infinite_orbit_iff_seedThreshold_le hr).mpr
      (le_of_forall_gt_imp_ge_of_dense fun s hs ↦
        (infinite_orbit_iff_seedThreshold_le hr).mp (horb s hs)), hc⟩
  · rintro ⟨_, -, h⟩
    exact h.small hn₀ ha hi hk

/-- The onset alternative for one mechanical infimum. -/
theorem algebraic_or_common (hn : 3 ≤ n) (hd : n.totient = 6) (ha : Irrational a)
    (hi : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ cyclotomicField n) (h : Infimum n a) :
    IsAlgebraic ℚ (criticalRadius n) ∨
      ∃ p, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite ∧
        Common n (criticalRadius n) p := by
  rcases (infimum_iff (by omega) ha hi).mp h with he | he
  · exact Or.inl (he.algebraic (by omega) ha hi).1
  · exact Or.inr ((small_iff_common hn hd ha hi hk).mp he)

end TDCSG.CriticalRadius.Sturmian.CubicItinerary
