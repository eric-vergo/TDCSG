/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.PairedChord
public import TDCSG.Walls.PlaneFoldChart
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TDCSG.Walls.FiniteErrors

/-!
# A synchronized pair encoding of the plane strictly above the critical radius

Two disjoint residual shifts in the Borel star chart give both sites, with a
single word moving the address at both sites. A common word or two independent
words can join two encoded points exactly when their residuals agree.
-/

@[expose] public section

open Set TDCSG.CriticalRadius TDCSG.Supercritical
open scoped goldenRatio

namespace TDCSG.Five.Label

/-- A Borel pair encoding with a common Penrose edge bound and with disk orbits recovering the
selected residual. -/
structure PairPlaneFoldData (k : ℕ) (r : ℝ) (B : ℕ) (F : ℂ → ℂ × ℂ) : Prop where
  embedding : MeasurableEmbedding F
  mem_disks : ∀ x, (F x).1 ∈ closedUnion r ∧ (F x).2 ∈ closedUnion r
  residual_eq_of_mem_orbits : ∀ x y,
    (F y).1 ∈ orbit 5 5 r r (F x).1 → (F y).2 ∈ orbit 5 5 r r (F x).2 →
    planeResidual k x = planeResidual k y
  not_swapped_orbits : ∀ x y,
    (F y).2 ∈ orbit 5 5 r r (F x).1 → (F y).1 ∉ orbit 5 5 r r (F x).2
  word_of_residual_eq : ∀ x y, planeResidual k x = planeResidual k y → ∃ w : List Letter,
    applyWord 5 r w (F x).1 = (F y).1 ∧ applyWord 5 r w (F x).2 = (F y).2
  edge : ∀ x y, PenroseEdge k (planeAddress k x) (planeAddress k y) →
    planeResidual k x = planeResidual k y → ∃ w : List Letter, w.length ≤ B ∧
    applyWord 5 r w (F x).1 = (F y).1 ∧ applyWord 5 r w (F x).2 = (F y).2

namespace PairPlaneFoldData

variable {k B : ℕ} {r : ℝ} {F : ℂ → ℂ × ℂ}

theorem sites_ne (h : PairPlaneFoldData k r B F) (x : ℂ) : (F x).1 ≠ (F x).2 := by
  intro he
  have h₁ : (F x).2 ∈ orbit 5 5 r r (F x).1 := he ▸ mem_orbit_self ..
  have h₂ : (F x).1 ∈ orbit 5 5 r r (F x).2 := he.symm ▸ mem_orbit_self ..
  exact h.not_swapped_orbits x x h₁ h₂

/-- The simultaneous independent orbit comparisons classify the residuals. -/
theorem mem_orbits_iff (h : PairPlaneFoldData k r B F) (x y : ℂ) :
    ((F y).1 ∈ orbit 5 5 r r (F x).1 ∧ (F y).2 ∈ orbit 5 5 r r (F x).2) ↔
      planeResidual k x = planeResidual k y := by
  refine ⟨fun hz ↦ h.residual_eq_of_mem_orbits x y hz.1 hz.2, fun hu ↦ ?_⟩
  obtain ⟨w, h₁, h₂⟩ := h.word_of_residual_eq x y hu
  exact ⟨h₁ ▸ applyWord_mem_orbit w (mem_orbit_self ..),
    h₂ ▸ applyWord_mem_orbit w (mem_orbit_self ..)⟩

/-- The orbit under the diagonal disk action classifies the same residuals. -/
theorem diagonal_orbit_iff (h : PairPlaneFoldData k r B F) (x y : ℂ) :
    (∃ g : GG 5 5 r r, g.val (F x).1 = (F y).1 ∧ g.val (F x).2 = (F y).2) ↔
      planeResidual k x = planeResidual k y := by
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨g, h₁, h₂⟩
    exact h.residual_eq_of_mem_orbits x y
      ⟨g.val, g.property, h₁⟩ ⟨g.val, g.property, h₂⟩
  · obtain ⟨w, h₁, h₂⟩ := h.word_of_residual_eq x y hu
    exact ⟨FiniteErrors.wordPerm 5 r w, by rwa [FiniteErrors.wordPerm_apply],
      by rwa [FiniteErrors.wordPerm_apply]⟩

/-- The fold has the same common-word bound on the vertices themselves. -/
theorem penroseBound (h : PairPlaneFoldData k r B F) : PairPenroseBound k r B F := by
  intro p q hpq
  exact h.edge p q
    (by simpa only [planeAddress_eq_self hpq.1, planeAddress_eq_self hpq.2.1] using hpq)
    (by rw [planeResidual_eq_zero hpq.1, planeResidual_eq_zero hpq.2.1])

/-- The same bound holds on every sufficiently small translated Penrose graph. -/
theorem penroseBound_shift (h : PairPlaneFoldData k r B F) : ∃ δ > (0 : ℝ),
    ∀ u : ℂ, ‖u‖ < δ → PairPenroseBound k r B (fun p ↦ F (p + u)) := by
  obtain ⟨δ, hδ, hnear⟩ := exists_planeAddress_radius k
  refine ⟨δ, hδ, fun u hu p q hpq ↦ ?_⟩
  obtain ⟨hp, hpu⟩ := hnear p hpq.1 u hu
  obtain ⟨hq, hqu⟩ := hnear q hpq.2.1 u hu
  exact h.edge (p + u) (q + u) (by simpa only [hp, hq] using hpq) (hpu.trans hqu.symm)

theorem criticalRadius_le (h : PairPlaneFoldData k r B F) : criticalRadius 5 ≤ r := by
  obtain ⟨g, hg, _, hgrid⟩ := h.penroseBound.grid
  exact criticalRadius_le_of_pairGrid (h.embedding.injective.comp hg) hgrid

end PairPlaneFoldData

/-- Above the critical radius, shifted residuals keep the sites in disjoint orbit families,
and the uniform deflated chart moves both addresses by the same word. -/
theorem exists_pairPlaneFoldData_of_lt (k : ℕ) {r : ℝ} (hr : criticalRadius 5 < r) :
    ∃ (B : ℕ) (F : ℂ → ℂ × ℂ), PairPlaneFoldData k r B F := by
  obtain ⟨s, hs, ρ, -, η, hh⟩ := eventually_planeChartData hr
  obtain ⟨n, h⟩ := hh.exists
  obtain ⟨B, hB⟩ := h.upper
  let F (x : ℂ) := (planeChart n η (planeAddress k x) (planeResidual k x + 2),
    planeChart n η (planeAddress k x) (planeResidual k x - 2))
  have hp (x : ℂ) := planeAddress_mem k x
  have hm : Measurable F := by
    have ha : Measurable (fun x ↦ (⟨planeAddress k x, hp x⟩ : penroseSide k)) :=
      (measurable_planeAddress k).subtype_mk
    have hf := (h.measurableEmbedding k).measurable
    exact (hf.comp (ha.prodMk ((measurable_planeResidual k).add_const 2))).prodMk
      (hf.comp (ha.prodMk ((measurable_planeResidual k).sub_const 2)))
  have hfi : Function.Injective F := by
    intro x y he
    have hxy := h.injective k (a₁ := (⟨planeAddress k x, hp x⟩, planeResidual k x + 2))
      (a₂ := (⟨planeAddress k y, hp y⟩, planeResidual k y + 2)) (congrArg Prod.fst he)
    have ha := congrArg (fun t ↦ t.1.val) hxy
    have hu := add_right_cancel (congrArg Prod.snd hxy)
    simpa only [planeAddress_add_planeResidual] using congrArg₂ (· + ·) ha hu
  have hword (x y : ℂ) (hu : planeResidual k x = planeResidual k y) :
      ∃ w : List Letter, w.length ≤ B * ⌈‖planeAddress k x - planeAddress k y‖⌉₊ ∧
        applyWord 5 r w (F x).1 = (F y).1 ∧ applyWord 5 r w (F x).2 = (F y).2 := by
    obtain ⟨w, hw, he⟩ := hB k _ (hp x) _ (hp y)
    exact ⟨w, hw, by simpa only [F, ← hu] using he (planeResidual k x + 2) r hs.le,
      by simpa only [F, ← hu] using he (planeResidual k x - 2) r hs.le⟩
  refine ⟨B, F, ⟨hm.measurableEmbedding hfi, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    exact ⟨h.mem_closedUnion hs.le (hp x) _, h.mem_closedUnion hs.le (hp x) _⟩
  · intro x y h₁ _
    exact add_right_cancel ((h.mem_orbit_iff hs.le (hp x) (hp y) _ _).mp h₁)
  · intro x y h₁ _
    have he : planeResidual k x + 2 = planeResidual k y - 2 :=
      (h.mem_orbit_iff hs.le (hp x) (hp y) _ _).mp h₁
    have hr := congrArg Complex.re he
    rw [Complex.add_re, Complex.sub_re, show (2 : ℂ).re = 2 by norm_num] at hr
    have hx := (Complex.abs_re_le_norm (planeResidual k x)).trans (norm_planeResidual_le k x)
    have hy := (Complex.abs_re_le_norm (planeResidual k y)).trans (norm_planeResidual_le k y)
    linarith [(abs_le.mp hx).1, (abs_le.mp hy).2, Real.goldenRatio_lt_two]
  · intro x y hu
    obtain ⟨w, _, hw⟩ := hword x y hu
    exact ⟨w, hw⟩
  · intro x y e hu
    obtain ⟨w, hw, he⟩ := hword x y hu
    have hd : ‖planeAddress k x - planeAddress k y‖ = 1 := by
      obtain ⟨i, h | h⟩ := e.2.2
      · rw [h, norm_sub_rev, add_sub_cancel_left, norm_dir]
      · rw [h, add_sub_cancel_left, norm_dir]
    exact ⟨w, by simpa [hd] using hw, he⟩

end TDCSG.Five.Label

end
