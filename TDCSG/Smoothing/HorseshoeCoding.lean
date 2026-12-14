/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.HorseshoeCrossing

/-!
# A four-symbol factor for the double twist

For each infinite itinerary we realize all its finite prefixes on the initial
crossing path. Compactness gives a common seed. Its entire orbit stays in the
union of four disjoint closed sets, giving a continuous reading of its symbols.
-/

@[expose] public section

open Set

namespace TDCSG.Smoothing.Horseshoe

noncomputable section

/-- One symbol records the two successive choices of strip. -/
abbrev Letter := Bool × Bool

/-- One cycle restores the original labelling of the two centres. -/
def cycle (s : ℝ) (f : ℝ → ℝ) := step s f ∘ step s f

/-- The two total turn magnitudes seen in one cycle. -/
def readings (s : ℝ) (f : ℝ → ℝ) (z : ℂ) : ℝ × ℝ := (f ‖z‖, f ‖step s f z‖)

/-- Starting points in the patch whose two successive strip labels are `i`. -/
def tile (s : ℝ) (f : ℝ → ℝ) (i : Letter) : Set ℂ :=
  patch ∩ (step s f ⁻¹' patch ∩ readings s f ⁻¹' (band i.1 ×ˢ band i.2))

/-- Points starting in a strip about centre one and visiting the tiles at every cycle.
The initial strip condition lets us control both radii from time zero. -/
def survivor (s : ℝ) (f : ℝ → ℝ) : Set ℂ :=
  ((fun z : ℂ ↦ f ‖z - 1‖) ⁻¹' (⋃ i, band i)) ∩
    ⋂ k : ℕ, (cycle s f)^[k] ⁻¹' (⋃ i, tile s f i)

variable {s : ℝ} {f : ℝ → ℝ}

theorem continuous_cycle (s : ℝ) (hf : Continuous f) : Continuous (cycle s f) :=
  (continuous_step s hf).comp (continuous_step s hf)

theorem continuous_readings (s : ℝ) (hf : Continuous f) : Continuous (readings s f) :=
  (hf.comp continuous_norm).prodMk (hf.comp (continuous_step s hf).norm)

theorem isClosed_tile (s : ℝ) (hf : Continuous f) (i : Letter) : IsClosed (tile s f i) :=
  isCompact_patch.isClosed.inter
    ((isCompact_patch.isClosed.preimage (continuous_step s hf)).inter
      ((isClosed_Icc.prod isClosed_Icc).preimage (continuous_readings s hf)))

theorem mem_survivor {z : ℂ} :
    z ∈ survivor s f ↔ (∃ i, f ‖z - 1‖ ∈ band i) ∧
      ∀ k : ℕ, ∃ i, (cycle s f)^[k] z ∈ tile s f i := by
  simp [survivor]

theorem survivor_subset (s : ℝ) (f : ℝ → ℝ) : survivor s f ⊆ patch := by
  intro z hz
  obtain ⟨_, hi⟩ := (mem_survivor.mp hz).2 0
  exact hi.1

theorem isCompact_survivor (s : ℝ) (hf : Continuous f) : IsCompact (survivor s f) :=
  isCompact_patch.of_isClosed_subset
    (((isClosed_iUnion_of_finite (fun i ↦ show IsClosed (band i) from isClosed_Icc)).preimage
      (hf.comp (continuous_id.sub continuous_const).norm)).inter
        (isClosed_iInter fun k ↦ (isClosed_iUnion_of_finite (isClosed_tile s hf)).preimage
          ((continuous_cycle s hf).iterate k))) (survivor_subset s f)

theorem mapsTo_survivor (s : ℝ) (f : ℝ → ℝ) :
    MapsTo (cycle s f) (survivor s f) (survivor s f) := by
  intro z hz
  obtain ⟨i, hi⟩ : ∃ i, z ∈ tile s f i := (mem_survivor.mp hz).2 0
  refine mem_survivor.mpr ⟨⟨i.2, ?_⟩, fun k ↦ (mem_survivor.mp hz).2 (k + 1)⟩
  have he : ‖cycle s f z - 1‖ = ‖step s f z‖ := by simp [cycle, step, twist]
  rw [he]
  exact hi.2.2.2

private theorem finite_crossing (hs : |s| = 1) (hf : Spans f) (w : ℕ → Letter) (n : ℕ) :
    ∃ u v, Icc u v ⊆ Icc a b ∧ Crossing ((cycle s f)^[n] ∘ start) u v ∧
      ∀ t ∈ Icc u v, ∀ k < n, (cycle s f)^[k] (start t) ∈ tile s f (w k) := by
  induction n with
  | zero => exact ⟨a, b, Subset.rfl, start_crosses, fun _ _ _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
    obtain ⟨u, v, hsub, hp, hprev⟩ := ih
    obtain ⟨x, y, hxy, h₁, hq⟩ := hp.advance hs hf (w n).1
    obtain ⟨x', y', hxy', h₂, hr⟩ := hq.advance hs hf (w n).2
    refine ⟨x', y', hxy'.trans (hxy.trans hsub), ?_, ?_⟩
    · rw [Function.iterate_succ']
      exact hr
    intro t ht k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · exact hprev t (hxy (hxy' ht)) k h
    · exact ⟨hp.inside (hxy (hxy' ht)), hq.inside (hxy' ht), h₁ t (hxy' ht), h₂ t ht⟩

/-- Every infinite word occurs on a single orbit, even with its seed on the bisector. -/
theorem realize (hs : |s| = 1) (hf : Spans f) (w : ℕ → Letter) :
    ∃ t ∈ Icc a b, start t ∈ survivor s f ∧
      ∀ k : ℕ, (cycle s f)^[k] (start t) ∈ tile s f (w k) := by
  let P (n : ℕ) : Set ℝ := Icc a b ∩
    ⋂ k < n, ((cycle s f)^[k] ∘ start) ⁻¹' tile s f (w k)
  have hc (n : ℕ) : IsClosed (P n) := isClosed_Icc.inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      (isClosed_tile s hf.continuous (w k)).preimage
        (((continuous_cycle s hf.continuous).iterate k).comp start_crosses.continuous))
  have hd (n : ℕ) : P (n + 1) ⊆ P n := by
    intro t ht
    exact ⟨ht.1, mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp ht.2 k (Nat.lt_succ_of_lt hk)⟩
  have hn (n : ℕ) : (P n).Nonempty := by
    obtain ⟨u, v, hsub, hp, h⟩ := finite_crossing hs hf w n
    refine ⟨u, ?_, mem_iInter₂.mpr (h u (left_mem_Icc.mpr hp.ordered))⟩
    exact hsub (left_mem_Icc.mpr hp.ordered)
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    P hd hn (isCompact_Icc.of_isClosed_subset (hc 0) inter_subset_left) hc
  have hw (k : ℕ) : (cycle s f)^[k] (start t) ∈ tile s f (w k) :=
    mem_iInter₂.mp (mem_iInter.mp ht (k + 1)).2 k (Nat.lt_succ_self k)
  refine ⟨t, (mem_iInter.mp ht 0).1, mem_survivor.mpr ⟨⟨(w 0).1, ?_⟩,
    fun k ↦ ⟨w k, hw k⟩⟩, hw⟩
  have he : ‖start t - 1‖ = ‖start t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [Complex.sq_norm, Complex.normSq_apply, start]
    ring
  rw [he]
  exact (hw 0).2.2.1

/-- The two threshold readings of the total turn, in revolutions. -/
def label (s : ℝ) (f : ℝ → ℝ) (z : ℂ) : Letter :=
  (decide (1 ≤ (readings s f z).1), decide (1 ≤ (readings s f z).2))

private theorem bit_of_mem {x : ℝ} {i : Bool} (hx : x ∈ band i) : decide (1 ≤ x) = i := by
  cases i <;> norm_num [band, lower] at hx ⊢ <;> linarith

theorem label_of_mem {z : ℂ} {i : Letter} (hz : z ∈ tile s f i) : label s f z = i :=
  Prod.ext (bit_of_mem hz.2.2.1) (bit_of_mem hz.2.2.2)

private theorem band_eq {x y : ℝ} {i j : Bool} (hx : x ∈ band i) (hy : y ∈ band j)
    (hd : dist x y < 1 / 2) : i = j := by
  rw [Real.dist_eq, abs_lt] at hd
  cases i <;> cases j <;> first | rfl | norm_num [band, lower] at hx hy; linarith

/-- A single spatial scale works for all four symbols and all times. -/
theorem label_scale (s : ℝ) (hf : Continuous f) :
    ∃ δ > 0, ∀ x ∈ survivor s f, ∀ y ∈ survivor s f,
      dist x y < δ → label s f x = label s f y := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_patch.uniformContinuousOn_of_continuous (continuous_readings s hf).continuousOn)
      (1 / 2) (by norm_num)
  refine ⟨δ, hδ, fun x hx y hy hd ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, x ∈ tile s f i := (mem_survivor.mp hx).2 0
  obtain ⟨j, hj⟩ : ∃ j, y ∈ tile s f j := (mem_survivor.mp hy).2 0
  have hh := h x hi.1 y hj.1 hd
  rw [Prod.dist_eq, max_lt_iff] at hh
  rw [label_of_mem hi, label_of_mem hj]
  exact Prod.ext (band_eq hi.2.2.1 hj.2.2.1 hh.1) (band_eq hi.2.2.2 hj.2.2.2 hh.2)

/-- The forward itinerary under the repeated cycle. -/
def code (s : ℝ) (f : ℝ → ℝ) (z : ℂ) (k : ℕ) := label s f ((cycle s f)^[k] z)

theorem continuousOn_code (s : ℝ) (hf : Continuous f) :
    ContinuousOn (code s f) (survivor s f) := by
  have hl : ContinuousOn (label s f) (survivor s f) := by
    obtain ⟨δ, hδ, h⟩ := label_scale s hf
    intro x hx
    refine (continuousWithinAt_const (b := label s f x)).congr_of_eventuallyEq ?_ rfl
    exact Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun y hy ↦ h y hy.2 x hx hy.1⟩
  exact continuousOn_pi.mpr fun k ↦ hl.comp ((continuous_cycle s hf).iterate k).continuousOn
    ((mapsTo_survivor s f).iterate k)

theorem surjOn_code (hs : |s| = 1) (hf : Spans f) :
    SurjOn (code s f) (survivor s f) univ := by
  intro w _
  obtain ⟨t, _, ht, hw⟩ := realize hs hf w
  exact ⟨start t, ht, funext fun k ↦ label_of_mem (hw k)⟩

theorem semiconj_code (s : ℝ) (f : ℝ → ℝ) :
    Function.Semiconj (code s f) (cycle s f) (fun w k ↦ w (k + 1)) := fun _ ↦ rfl

end

end TDCSG.Smoothing.Horseshoe
