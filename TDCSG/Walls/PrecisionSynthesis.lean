/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.WallCapacity
public import TDCSG.Walls.WallPriceCompact
public import TDCSG.Walls.WallLower
public import TDCSG.Walls.LineSafe
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import all TDCSG.Walls.PrefixSafe

/-! # The length cost of suppressing unbounded fivefold capacity -/

@[expose] public noncomputable section

open Set Metric MeasureTheory TDCSG.CriticalRadius TDCSG.Suspension
open TDCSG.Tensor.CrossingPower.CutSynthesis.Capacity
open scoped ENNReal
open TDCSG.Continuation Clearance

namespace TDCSG.ThinWall

local notation "R" => criticalRadius 5

/-- No surviving anchor in any prescribed orbit has unlimited affine capacity. -/
def Suppresses (r : ℝ) (S D : Set ℂ) : Prop :=
  ∀ x ∈ S, ∀ a ∈ orbit 5 5 r r x, ¬ Unlimited (component 5 r D a)

/-- Least length in the sense of an infimum. For one seed take `S = {x}`. -/
def cost (r : ℝ) (S : Set ℂ) : ℝ≥0∞ :=
  ⨅ D : Set ℂ, ⨅ _ : IsClosed D ∧ Suppresses r S D, μH[1] D

variable {r : ℝ} {S D : Set ℂ} {x : ℂ}

/-- Passing from unbounded logical dimension to infinite components needs no
regularity, even when the prescribed orbits overlap. -/
theorem suppresses_iff :
    Suppresses r S D ↔ ∀ x ∈ S, ∀ a ∈ orbit 5 5 r r x, (component 5 r D a).Finite := by
  simp only [Suppresses, finite_components_iff (show 3 ≤ 5 by decide)]

theorem cost_eq_finite (r : ℝ) (S : Set ℂ) :
    cost r S = ⨅ D : Set ℂ, ⨅ _ : IsClosed D ∧
      ∀ x ∈ S, ∀ a ∈ orbit 5 5 r r x, (component 5 r D a).Finite, μH[1] D := by
  simp only [cost, suppresses_iff]

theorem cost_le (hc : IsClosed D) (hs : Suppresses r S D) : cost r S ≤ μH[1] D :=
  iInf₂_le D ⟨hc, hs⟩

theorem dimH_le_one_of_length_ne_top (hl : μH[1] D ≠ ∞) : dimH D ≤ 1 := by
  simpa using dimH_le_of_hausdorffMeasure_ne_top (d := 1) (s := D) (by simpa using hl)

theorem nowhereDense_of_length_ne_top (hc : IsClosed D) (hl : μH[1] D ≠ ∞) :
    IsNowhereDense D := by
  rw [IsNowhereDense, hc.closure_eq, ← not_nonempty_iff_eq_empty]
  intro h
  have hu := dimH_le_one_of_length_ne_top hl
  rw [Real.dimH_of_nonempty_interior h, Complex.finrank_real_complex] at hu
  norm_num at hu

/-- Truncation does not affect an active anchor. An inactive anchor, even
when uncovered by the truncation, has at most one reachable point. -/
theorem Suppresses.truncate (hs : Suppresses r S D) :
    Suppresses r S (D ∩ closedBall 0 (r + 1)) := by
  rw [suppresses_iff] at hs ⊢
  intro x hx a ha
  by_cases h : a ∈ diskUnion r r
  · rw [WallPrice.component_truncate h le_rfl]
    exact hs x hx a ha
  refine (finite_singleton a).subset fun y hy ↦ ?_
  obtain ⟨g, hg, rfl⟩ := (component_subset hy).1
  exact apply_eq_of_notMem_diskUnion hg h

/-- Compact nowhere dense walls give the same infimum at each fixed radius.
This holds even when the cost is infinite. -/
theorem cost_eq_compact (r : ℝ) (S : Set ℂ) :
    cost r S = ⨅ D : Set ℂ, ⨅ _ : IsCompact D ∧ IsNowhereDense D ∧
      ∀ x ∈ S, ∀ a ∈ orbit 5 5 r r x, (component 5 r D a).Finite, μH[1] D := by
  refine le_antisymm (le_iInf₂ fun D h ↦ cost_le h.1.isClosed (suppresses_iff.mpr h.2.2))
    (le_iInf₂ fun D h ↦ ?_)
  by_cases hl : μH[1] D = ∞
  · exact hl.symm ▸ le_top
  exact (iInf₂_le (D ∩ closedBall 0 (r + 1))
    ⟨(isCompact_closedBall ..).inter_left h.1,
      (nowhereDense_of_length_ne_top h.1 hl).mono inter_subset_left,
      suppresses_iff.mp h.2.truncate⟩).trans (measure_mono inter_subset_left)

/-- The prefix count is positive because the empty wall test cannot certify
a point off the whole plane. -/
private theorem chordPrefixes_pos : 0 < chordPrefixes.card := by
  by_contra! h
  have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  exact off_censor (D := univ) (a := 0) (by simp [he]) (mem_univ _)

/-- Above onset a single infinite orbit forces a positive length budget. -/
theorem linear_le_cost (hr : R < r) (hx : x ∈ S) (hi : (orbit 5 5 r r x).Infinite) :
    ENNReal.ofReal (2 * (r - R)) / chordPrefixes.card ≤ cost r S := by
  refine le_iInf₂ fun D h ↦ ?_
  rw [ENNReal.div_le_iff (by exact_mod_cast chordPrefixes_pos.ne') (by simp), mul_comm (μH[1] D)]
  exact linear_length_bound hr hi h.1 (suppresses_iff.mp h.2 x hx)

theorem cost_eq_zero_iff (hr : R < r) :
    cost r S = 0 ↔ ∀ x ∈ S, (orbit 5 5 r r x).Finite := by
  constructor
  · intro h x hx
    by_contra hi
    have hp := linear_le_cost hr hx hi
    rw [h] at hp
    exact (ENNReal.div_pos (ENNReal.ofReal_pos.mpr
      (mul_pos two_pos (sub_pos.mpr hr))).ne' (by simp)).not_ge hp
  · intro h
    have hs : Suppresses r S ∅ := by
      rw [suppresses_iff]
      intro x hx a ha
      rw [component_empty, orbit_eq_of_mem ha]
      exact h x hx
    exact le_bot_iff.mp ((cost_le isClosed_empty hs).trans (measure_empty.le))

/-- One common budget for a countable request, with no dependence on its size. -/
theorem cost_le_quadratic (hr : 0 ≤ r) (hS : S.Countable) :
    cost r S ≤ ENNReal.ofReal (1800 * (r + 1) ^ 2) := by
  obtain ⟨D, hc, -, -, hf, hl⟩ := WallPrice.exists_compact_wall hS finite_empty hr
  refine (cost_le hc.isClosed (suppresses_iff.mpr fun x hx a ha ↦
    (hf x hx r a ha).subset ?_)).trans hl
  exact fun y hy ↦ mem_iUnion₂.mpr ⟨r, le_rfl, hy⟩

/-- Sharp order, uniform even over countable families which vary with radius. -/
theorem cost_quadratic :
    ∃ c > (0 : ℝ), ∃ R₀ > R, ∀ r ≥ R₀, ∀ S : Set ℂ, S.Countable →
      (∃ x ∈ S, (orbit 5 5 r r x).Infinite) →
      cost r S ∈ Icc (ENNReal.ofReal (c * r ^ 2)) (ENNReal.ofReal (7200 * r ^ 2)) := by
  obtain ⟨c, hc, t, ht, h⟩ := quadratic_length_bound
  refine ⟨c, hc, max t 1, ht.trans_le (le_max_left ..), ?_⟩
  rintro r hr S hS ⟨x, hx, hi⟩
  obtain ⟨ht', hr'⟩ := max_le_iff.mp hr
  constructor
  · exact le_iInf₂ fun D hd ↦ (h r ht' x hi D hd.1
      (suppresses_iff.mp hd.2 x hx)).trans (measure_mono inter_subset_left)
  · refine (cost_le_quadratic (zero_le_one.trans hr') hS).trans
      (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [sq_nonneg (r - 1)]

private instance : Finite Letter :=
  finite_univ_iff.mp (by
    have h : (univ : Set Letter) = {.a, .aInv, .b, .bInv} := by
      ext l
      cases l <;> simp
    rw [h]
    simp)

/-- Every prescribed infinite orbit must meet the wall. Reverse the orbit
relation at that visit and erase idle letters to recover the seed. -/
theorem Suppresses.cover (hs : Suppresses r S D) :
    S ∩ {x | (orbit 5 5 r r x).Infinite} ⊆ ⋃ w, globalWord 5 w '' D := by
  rintro x ⟨hx, hi⟩
  have hit : ∃ y ∈ orbit 5 5 r r x, y ∈ D := by
    by_contra! h
    apply hi
    apply (suppresses_iff.mp hs x hx x (mem_orbit_self ..)).subset
    rw [← component_empty]
    rintro _ ⟨w, -, rfl⟩
    exact ⟨w, fun u _ ↦ h _ (applyWord_mem_orbit u (mem_orbit_self ..)), rfl⟩
  obtain ⟨y, hy, hd⟩ := hit
  have hxy : x ∈ orbit 5 5 r r y := by rw [orbit_eq_of_mem hy]; exact mem_orbit_self ..
  obtain ⟨_, ⟨w, rfl, -⟩, he⟩ := (mem_orbit_iff_active (by decide)).mp hxy
  exact mem_iUnion.mpr ⟨w, y, hd, he⟩

/-- A necessary dimension bound for any censor, including nonclosed ones. -/
theorem Suppresses.dimH_le (hs : Suppresses r S D) :
    dimH (S ∩ {x | (orbit 5 5 r r x).Infinite}) ≤ dimH D := by
  apply (dimH_mono hs.cover).trans
  rw [dimH_iUnion]
  exact iSup_le fun w ↦ ((isometry_five_word w).dimH_image D).le

theorem cost_eq_top_of_dimH (h : 1 < dimH (S ∩ {x | (orbit 5 5 r r x).Infinite})) :
    cost r S = ∞ := by
  apply top_unique
  refine le_iInf₂ fun D hd ↦ ?_
  by_contra! hl
  exact h.not_ge (hd.2.dimH_le.trans (dimH_le_one_of_length_ne_top hl.ne))

/-- The quantifier over countable families cannot be moved after the wall. -/
theorem cost_univ (hr : R < r) : cost r univ = ∞ := by
  apply top_unique
  refine le_iInf₂ fun D hd ↦ ?_
  by_contra! hl
  obtain ⟨x, -, he, hi, -⟩ := exists_uncut
    (nowhereDense_of_length_ne_top hd.1 hl.ne).isMeagre hr one_pos
  exact hi (he ▸ suppresses_iff.mp hd.2 x (mem_univ x) x (mem_orbit_self ..))

/-- A finite length budget preserves the full strict clearance interval
when the anchor may depend on the request. The optimal width suffices. -/
theorem fitsWith_iff_of_length_ne_top (hr : R < r) (hi : (orbit 5 5 r r x).Infinite)
    (hc : IsClosed D) (hl : μH[1] D ≠ ∞) {ρ ε : ℝ} (hρ : 0 < ρ) (hb : ρ ≤ r - R)
    {k : ℕ} (hk : 2 ≤ k) (he : 0 < ε) :
    (∃ a ∈ orbit 5 5 r r x ∩ ball 0 ρ, a ∉ D ∧
      FitsWith (component 5 r D a ∩ ball 0 ρ) (2 * k) k ε) ↔
      ε < ρ * Real.sin (Real.pi / (4 * k)) := by
  have hd := nowhereDense_of_length_ne_top hc hl
  constructor
  · rintro ⟨a, ha, hw, hf⟩
    exact (clearance_iff hr hρ hb hk he hi hd).mp ⟨a, ha, hw, _, hf⟩
  · intro ht
    exact clearance hr hρ hk he (by rwa [min_eq_left hb]) hi hd

/-- No closed wall of finite length gives a uniform size bound in one
infinite orbit. The large components already occur in every central crop. -/
theorem unbounded_of_length_ne_top (hr : R < r) (hi : (orbit 5 5 r r x).Infinite)
    (hc : IsClosed D) (hl : μH[1] D ≠ ∞) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ∃ a ∈ orbit 5 5 r r x ∩ ball 0 ρ, a ∉ D ∧
      ↑n < (component 5 r D a ∩ ball 0 ρ).encard := by
  obtain ⟨a, ha, hd, hb⟩ := bank_any hr hρ (show 0 < 2 * (n + 2) by omega) hi
    (nowhereDense_of_length_ne_top hc hl)
  have hs := (hb.fits (k := n + 2) (by omega) le_rfl).sites (by omega)
  exact ⟨a, ha, hd, lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by omega)) hs⟩

/-- Two protected tests can be requested at one anchor. Intersect the
activation balls before avoiding the wall for the combined prefix list. -/
theorem Protected.sum {ι κ : Type} [Finite ι] [Finite κ] {ρ : ℝ}
    {w : ι → List Letter} {v : κ → List Letter}
    {P : (ι → ℂ) → Prop} {Q : (κ → ℂ) → Prop}
    (hw : Protected r ρ w P) (hv : Protected r ρ v Q) (hr : R < r) :
    Protected r ρ (Sum.elim w v) (fun f ↦ P (f ∘ Sum.inl) ∧ Q (f ∘ Sum.inr)) := by
  obtain ⟨δ, hδ, s, hs, hp, -⟩ := hw
  obtain ⟨γ, hγ, t, ht, hq, -⟩ := hv
  refine protected_of_ball hr (lt_min hδ hγ) (max_lt hs ht) ?_
  intro a ha
  obtain ⟨haδ, haγ⟩ := lt_min_iff.mp (mem_ball.mp ha)
  obtain ⟨hb, hu, h₁⟩ := hp a (mem_ball.mpr haδ)
  obtain ⟨-, hz, h₂⟩ := hq a (mem_ball.mpr haγ)
  refine ⟨hb, ?_, h₁, h₂⟩
  rintro (i | j)
  · exact (hu i).trans (le_max_left ..)
  · exact (hz j).trans (le_max_right ..)

/-- The same small crop of the same component can supply both an unrestricted
switch menu and an encoder at optimal width. The two tuples may differ. -/
theorem bank_and_clearance_iff (hr : R < r) (hi : (orbit 5 5 r r x).Infinite)
    (hd : IsNowhereDense D) {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hb : ρ ≤ r - R) (he : 0 < ε) :
    (∃ a ∈ orbit 5 5 r r x ∩ ball 0 ρ, a ∉ D ∧
      Bank (component 5 r D a ∩ ball 0 ρ) m ∧
      FitsWith (component 5 r D a ∩ ball 0 ρ) (2 * k) k ε) ↔
      ε < ρ * Real.sin (Real.pi / (4 * k)) := by
  constructor
  · rintro ⟨a, ha, hw, -, hf⟩
    exact (clearance_iff hr hρ hb hk he hi hd).mp ⟨a, ha, hw, _, hf⟩
  · intro ht
    obtain ⟨_, hw⟩ := bank_words hr hρ hm
    obtain ⟨_, hv⟩ := clearance_words hr hρ hk he (by rwa [min_eq_left hb])
    obtain ⟨a, ha, hd', hc, ⟨hp, ht'⟩, hj, hq, he'⟩ := (hw.sum hv hr).anchor hi hd
    exact ⟨a, ha, hd', ⟨_, fun i ↦ ⟨hc (.inl i), hp i⟩, ht'⟩, _, hj,
      fun i ↦ ⟨hc (.inr i), hq i⟩, he'⟩

/-- Exact strict budget test. The wall is chosen before the seed in the
family and before both finite requests. Each request pair has one anchor,
and no anchor in the family provides unlimited capacity. -/
theorem cost_lt_iff (hr : R < r) {b : ℝ≥0∞} :
    cost r S < b ↔ ∃ D : Set ℂ, IsCompact D ∧ μH[1] D < b ∧
      Suppresses r S D ∧ ∀ x ∈ S, (orbit 5 5 r r x).Infinite →
        ∀ m : ℕ, 0 < m → ∀ k : ℕ, 2 ≤ k → ∀ ρ : ℝ, 0 < ρ → ρ ≤ r - R → ∀ ε : ℝ,
          0 < ε → ((∃ a ∈ orbit 5 5 r r x ∩ ball 0 ρ, a ∉ D ∧ (component 5 r D a).Finite ∧
            Bank (component 5 r D a ∩ ball 0 ρ) m ∧
            FitsWith (component 5 r D a ∩ ball 0 ρ) (2 * k) k ε) ↔
            ε < ρ * Real.sin (Real.pi / (4 * k))) := by
  constructor
  · rw [cost_eq_compact]
    intro h
    obtain ⟨D, hD⟩ := iInf_lt_iff.mp h
    obtain ⟨⟨hc, hd, hf⟩, hl⟩ := iInf_lt_iff.mp hD
    refine ⟨D, hc, hl, suppresses_iff.mpr hf, ?_⟩
    intro x hx hi m hm k hk ρ hρ hb ε he
    rw [← bank_and_clearance_iff hr hi hd hm hk hρ hb he]
    exact ⟨fun ⟨a, ha, hd', _, h⟩ ↦ ⟨a, ha, hd', h⟩,
      fun ⟨a, ha, hd', h⟩ ↦ ⟨a, ha, hd', hf x hx a ha.1, h⟩⟩
  · rintro ⟨D, hc, hl, hs, -⟩
    exact (cost_le hc.isClosed hs).trans_lt hl

end TDCSG.ThinWall
