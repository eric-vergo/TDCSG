/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianStrict
import TDCSG.Family.WideWord

/-!
# Collapse of the scale at an unattained first radius

Both spells of a sufficiently wide mechanical placement admit simultaneous
replacement from a finite menu near the first radius, uniformly in the slope.
The displacement and slope of every such placement persist at the first radius.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.Scale

open Set Metric Continuation Family Filter
open scoped Topology

/-- One pair of words supports every phase of the lower mechanical record. -/
def Supports (n : ℕ) (a r : ℝ) : Prop :=
  ∃ w, ∀ x, ∃ z, Tracks n r w (bit a x) z

/-- The first infinite-orbit radius is the all-phase placement infimum. -/
def Infimum (n : ℕ) (a : ℝ) : Prop :=
  IsGLB {r | Supports n a r} (criticalRadius n)

/-- A placement with specified nonzero displacement. The words are charged
at both endpoints of their respective branches, including the common seam. -/
def AtScale (n : ℕ) (a r : ℝ) (d : ℂ) : Prop :=
  d ≠ 0 ∧ ∃ (w : Bool → List Letter) (c : ℂ),
    (∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • d) ∧
    selectedCost n w a c d ≤ r

/-- Arbitrarily small displacements at each strict enlargement. -/
def Small (n : ℕ) (a : ℝ) : Prop :=
  ∀ t > criticalRadius n, ∀ ε > 0, ∃ d, AtScale n a t d ∧ ‖d‖ < ε

variable {n : ℕ} {a r s ε : ℝ} {d : ℂ}

theorem AtScale.mono (h : AtScale n a r d) (hrs : r ≤ s) : AtScale n a s d := by
  obtain ⟨hd, w, c, hw, hc⟩ := h
  exact ⟨hd, w, c, hw, hc.trans hrs⟩

theorem supports_iff (hn : n ≠ 0) (ha : Irrational a) (ha' : a ∈ Ioo 0 1) :
    Supports n a r ↔ ∃ d, AtScale n a r d := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨z, hz⟩ := hw 0
    obtain ⟨c, d, hd, he, hc, -⟩ :=
      (tracks_iff_selectedCost hn ha ha'.1 ha'.2 hz.pos.le w z).mp hz
    exact ⟨d, hd, w, c, he, hc⟩
  rintro ⟨d, hd, w, c, he, hc⟩
  have hr : 0 ≤ r := le_trans (le_max_of_le_left
    (le_max_of_le_left (wordCost_nonneg _ _ _))) hc
  exact ⟨w, fun x ↦ ⟨fun i ↦ c + site d a x i,
    (tracks_iff_selectedCost hn ha ha'.1 ha'.2 hr w _).mpr
      ⟨c, d, hd, he, hc, fun _ ↦ rfl⟩⟩⟩

theorem Supports.infinite (h : Supports n a r) (hn : n ≠ 0) (ha : Irrational a)
    (ha' : a ∈ Ioo 0 1) : Infinite (GG n n r r) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨z, hz⟩ := hw 0
  obtain ⟨y, _, _, hi⟩ := hz.rephase_strict hn ha ha'.1 ha'.2
  exact infinite_GG_of_infinite_orbit (hi.mono (strictOrbit_subset_orbit _ _ _))

theorem Supports.slope (h : Supports n a r) (hn : n ≠ 0) (ha : Irrational a)
    (ha' : a ∈ Ioo 0 1) : (a : ℂ) ∈ cyclotomicField n := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨z, hz⟩ := hw 0
  exact (word_slope hn ha ha'.1 ha'.2 w hz.1 hz.2.1 hz.2.2).1

/-- Sharp algebraic conclusion when the first radius itself is supported. -/
theorem Supports.algebraic (h : Supports n a (criticalRadius n)) (hn : n ≠ 0)
    (ha : Irrational a) (ha' : a ∈ Ioo 0 1) :
    IsAlgebraic ℚ (criticalRadius n) ∧ (criticalRadius n : ℂ) ^ 2 ∈ cyclotomicField n := by
  obtain ⟨d, hd, w, c, hw, hc⟩ := (supports_iff hn ha ha').mp h
  obtain ⟨y, _, R, hR, hs, he, hl⟩ := minimum_selectedCost hn ha'.1 hd hw
  have h' : Supports n a R := (supports_iff hn ha ha').mpr ⟨d, hd, w, y, hw, he.le⟩
  have eq := le_antisymm (criticalRadius_le (h'.infinite hn ha ha')) ((hl.2 ⟨c, rfl⟩).trans hc)
  rw [eq]
  exact ⟨hR, hs⟩

theorem infimum_iff_above (hn : n ≠ 0) (ha : Irrational a) (ha' : a ∈ Ioo 0 1) :
    Infimum n a ↔ ∀ r > criticalRadius n, Supports n a r := by
  constructor
  · intro h r hr
    obtain ⟨s, hs, -, hsr⟩ := IsGLB.exists_between h hr
    obtain ⟨d, hd⟩ := (supports_iff hn ha ha').mp hs
    exact (supports_iff hn ha ha').mpr ⟨d, hd.mono hsr.le⟩
  exact fun h ↦ ⟨fun _ hs ↦ criticalRadius_le (Supports.infinite hs hn ha ha'),
    fun _ hb ↦ le_of_forall_gt_imp_ge_of_dense fun _ hr ↦ hb (h _ hr)⟩

/-- A lower bound on total width gives a finite menu for both words.
The translation of the longer branch controls the length of the shorter branch. -/
theorem finite_menu (hi : (infiniteRadii n).Nonempty) (hε : 0 < ε) :
    ∃ s > criticalRadius n, ∃ M : Set (Bool → List Letter), M.Finite ∧
      ∀ {a r : ℝ} {d : ℂ}, r ≤ s → a ∈ Ioo (0 : ℝ) 1 → ε ≤ ‖d‖ → AtScale n a r d →
        ∃ w ∈ M, ∃ c, (∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • d) ∧
          selectedCost n w a c d ≤ r := by
  obtain ⟨s, hs, δ, hδ, hg⟩ := exists_pos_le_norm_of_wide_translation_word hi (half_pos hε)
  obtain ⟨t, ht, W, hW⟩ :=
    exists_finite_words_of_dist_le_of_criticalRadius hi (lt_min (half_pos hε) hδ)
  refine ⟨min s t, lt_min hs ht, _, Set.Finite.pi (fun _ : Bool ↦ W.finite_toSet), ?_⟩
  rintro a r d hr ha hwide ⟨hd, w, c, he, hc⟩
  let m := c + (1 - a) • d
  have hr₀ : 0 ≤ r := le_trans (le_max_of_le_left
    (le_max_of_le_left (wordCost_nonneg _ _ _))) hc
  simp only [selectedCost, max_le_iff, wordCost_le_iff hr₀] at hc
  have h₀ : dist c m = ‖(a - 1) • d‖ := by
    rw [show a - 1 = -(1 - a) by ring, neg_smul, norm_neg, dist_self_add_right]
  have h₁ : dist m (c + d) = ‖a • d‖ := by
    rw [show c + d = m + a • d by simp [m, sub_smul, add_assoc], dist_self_add_right]
  have hw : min (ε / 2) δ ≤ dist c m ∧ min (ε / 2) δ ≤ dist m (c + d) := by
    rcases le_or_gt (ε / 2) (dist c m) with h | h
    · refine ⟨le_trans (min_le_left _ _) h, ?_⟩
      rw [h₁]
      exact (min_le_right _ _).trans (hg (le_min_iff.mp hr).1 h hc.1.1 hc.1.2
        (smul_ne_zero ha.1.ne' hd) (he false))
    · have h' : ε / 2 ≤ dist m (c + d) := by
        have := dist_triangle c m (c + d)
        rw [dist_self_add_right] at this
        linarith
      refine ⟨?_, (min_le_left _ _).trans h'⟩
      rw [h₀]
      exact (min_le_right _ _).trans (hg (le_min_iff.mp hr).1 h' hc.2.1 hc.2.2
        (smul_ne_zero (sub_ne_zero.mpr ha.2.ne) hd) (he true))
  obtain ⟨u, hu, eu, vu⟩ := hW (le_min_iff.mp hr).2 hw.1 hc.1.1 hc.1.2
  obtain ⟨v, hv, ev, vv⟩ := hW (le_min_iff.mp hr).2 hw.2 hc.2.1 hc.2.2
  refine ⟨fun b ↦ if b then v else u, mem_pi.mpr ?_, c, ?_, ?_⟩
  · rintro (_ | _) _
    exacts [hu, hv]
  · rintro (_ | _) y
    exacts [(eu y).trans (he false y), (ev y).trans (he true y)]
  · simp only [selectedCost, max_le_iff, wordCost_le_iff hr₀]
    exact ⟨⟨vu hc.1.1, vu hc.1.2⟩, vv hc.2.1, vv hc.2.2⟩

private theorem persist_word (hn : n ≠ 0) (w : Bool → List Letter) :
    ∀ᶠ t in 𝓝[>] (criticalRadius n), ∀ (a : ℝ) (d c : ℂ), 0 < a → d ≠ 0 →
      (∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • d) →
      selectedCost n w a c d ≤ t → AtScale n a (criticalRadius n) d := by
  by_cases h : ∃ (a : ℝ) (d : ℂ), 0 < a ∧ d ≠ 0 ∧
      ∀ b y, globalWord n (w b) y = y + (if b then a - 1 else a) • d
  · obtain ⟨a, d, ha, hd, he⟩ := h
    obtain ⟨p, -, R, -, -, hp, hl⟩ := minimum_selectedCost hn ha hd he
    have hR : ∀ᶠ t in 𝓝[>] (criticalRadius n), R ≤ t → R ≤ criticalRadius n := by
      rcases le_or_gt R (criticalRadius n) with hr | hr
      · exact Eventually.of_forall fun _ _ ↦ hr
      · exact ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds).mono
          fun _ hlt hle ↦ (hlt.not_ge hle).elim
    filter_upwards [hR] with t ht b k c _ _ hb hc
    have ek := (placement_offsets hb).1.symm.trans (placement_offsets he).1
    subst k
    have eb : b = a := by
      have h' := (hb false 0).symm.trans (he false 0)
      exact smul_left_injective ℝ hd (add_left_cancel h')
    subst b
    exact ⟨hd, w, p, he, hp.trans_le (ht ((hl.2 ⟨c, rfl⟩).trans hc))⟩
  exact Eventually.of_forall fun _ a d _ ha hd he _ ↦ (h ⟨a, d, ha, hd, he⟩).elim

/-- Uniform persistence, even when the slope varies. Only the base and
the spellings may need to change to attain the first radius. -/
theorem persist (hn : n ≠ 0) (hε : 0 < ε) :
    ∃ t > criticalRadius n, ∀ a, Irrational a → a ∈ Ioo 0 1 →
      ∀ d, ε ≤ ‖d‖ → AtScale n a t d → AtScale n a (criticalRadius n) d := by
  by_cases hi : (infiniteRadii n).Nonempty
  · obtain ⟨s, hs, M, hf, hm⟩ := finite_menu hi hε
    have hv := hf.eventually_all.mpr (fun w _ ↦ persist_word hn w)
    obtain ⟨t, ht, hts, htM⟩ := ((eventually_mem_nhdsWithin).and
      (((eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds).and hv)).exists
    refine ⟨t, ht, fun a _ ha d hwide h ↦ ?_⟩
    obtain ⟨w, hw, c, he, hc⟩ := hm hts.le ha hwide h
    exact htM w hw a d c ha.1 h.1 he hc
  refine ⟨_, lt_add_one _, fun a ha ha' d _ h ↦ ?_⟩
  exact (hi ⟨_, ((supports_iff hn ha ha').mpr ⟨d, h⟩).infinite hn ha ha'⟩).elim

/-- One positive lower scale available at every enlargement characterizes
attainment. No bound on the lengths or conjugates of the original words is required. -/
theorem attained_iff (hn : n ≠ 0) (ha : Irrational a) (ha' : a ∈ Ioo 0 1) :
    Supports n a (criticalRadius n) ↔
      ∃ ε > 0, ∀ t > criticalRadius n, ∃ d, ε ≤ ‖d‖ ∧ AtScale n a t d := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := (supports_iff hn ha ha').mp h
    exact ⟨‖d‖, norm_pos_iff.mpr hd.1, fun _ ht ↦ ⟨d, le_rfl, hd.mono ht.le⟩⟩
  rintro ⟨ε, hε, h⟩
  obtain ⟨t, ht, hp⟩ := persist hn hε
  obtain ⟨d, hw, hd⟩ := h t ht
  exact (supports_iff hn ha ha').mpr ⟨d, hp a ha ha' d hw hd⟩

/-- At a nonalgebraic first radius all displacements collapse uniformly
over all irrational slopes, including those tending to zero or one. -/
theorem collapse (hn : n ≠ 0) (h : ¬ IsAlgebraic ℚ (criticalRadius n)) (hε : 0 < ε) :
    ∃ t > criticalRadius n, ∀ a, Irrational a → a ∈ Ioo 0 1 →
      ∀ d, AtScale n a t d → ‖d‖ < ε := by
  obtain ⟨t, ht, hp⟩ := persist hn hε
  refine ⟨t, ht, fun a ha ha' d hd ↦ lt_of_not_ge fun hw ↦ h ?_⟩
  exact (((supports_iff hn ha ha').mpr ⟨d, hp a ha ha' d hw hd⟩).algebraic hn ha ha').1

theorem infimum_iff (hn : n ≠ 0) (ha : Irrational a) (ha' : a ∈ Ioo 0 1) :
    Infimum n a ↔ Supports n a (criticalRadius n) ∨ Small n a := by
  rw [infimum_iff_above hn ha ha']
  constructor
  · intro h
    by_cases he : Supports n a (criticalRadius n)
    · exact Or.inl he
    refine Or.inr fun t ht ε hε ↦ ?_
    obtain ⟨s, hs, hp⟩ := persist hn hε
    obtain ⟨d, hd⟩ := (supports_iff hn ha ha').mp (h _ (lt_min ht hs))
    exact ⟨d, hd.mono (min_le_left _ _), lt_of_not_ge fun hw ↦ he
      ((supports_iff hn ha ha').mpr ⟨d, hp a ha ha' d hw (hd.mono (min_le_right _ _))⟩)⟩
  rintro (h | h) t ht
  · obtain ⟨d, hd⟩ := (supports_iff hn ha ha').mp h
    exact (supports_iff hn ha ha').mpr ⟨d, hd.mono ht.le⟩
  · obtain ⟨d, hd, -⟩ := h t ht 1 one_pos
    exact (supports_iff hn ha ha').mpr ⟨d, hd⟩

end TDCSG.CriticalRadius.Sturmian.Scale
