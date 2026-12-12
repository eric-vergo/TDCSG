/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.IntervalWidth
public import TDCSG.CriticalRadius.LineMotion

/-!
# Covered intervals on a horizontal line

A chain covers an interval using finitely many steps supported by algebraic centres.
At a transcendental radius, chains associated with the lengths of an infinite interval
walk can be moved together to a smaller radius.
-/

@[expose] public section

namespace TDCSG.CriticalRadius.IntervalWalk

open Relation Set

/-- All the centres in `F` are within distance `r` of phase `x` at height `y`. -/
def Valid (F : Finset ℂ) (r y x : ℝ) : Prop :=
  ∀ a ∈ F, dist (linePoint x y) a ≤ r

/-- A nondegenerate step with a common valid set of algebraic centres satisfying `P`. -/
def Step (P : Finset ℂ → Prop) (r y x z : ℝ) : Prop :=
  x ≠ z ∧
    ∃ F : Finset ℂ, P F ∧ (∀ a ∈ F, IsAlgebraic ℚ a) ∧ Valid F r y x ∧ Valid F r y z

/-- Reachability by steps using valid sets of algebraic centres satisfying `P`. -/
def Chain (P : Finset ℂ → Prop) (r y : ℝ) : ℝ → ℝ → Prop :=
  ReflTransGen (Step P r y)

variable {P : Finset ℂ → Prop} {F : Finset ℂ} {r y x z t : ℝ}

/-- Validity at the endpoints implies validity throughout the interval. -/
theorem Valid.of_mem_uIcc (hx : Valid F r y x) (hz : Valid F r y z) (ht : t ∈ uIcc x z) :
    Valid F r y t := by
  rw [← segment_eq_uIcc (𝕜 := ℝ)] at ht
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := ht
  have hline : linePoint (a • x + b • z) y = a • linePoint x y + b • linePoint z y := by
    apply Complex.ext
    · simp only [linePoint_re, Complex.add_re, Complex.smul_re]
    · simp only [linePoint_im, Complex.add_im, Complex.smul_im, ← add_smul, hab, one_smul]
  intro c hc
  rw [hline]
  exact (convex_closedBall c r) (hx c hc) (hz c hc) ha hb hab

/-- A step gives a chain between its endpoints. -/
theorem Chain.single (h : Step P r y x z) : Chain P r y x z :=
  ReflTransGen.single h

/-- A chain can be traversed in reverse. -/
theorem Chain.symm (h : Chain P r y x z) : Chain P r y z x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨hne, F, hP, hF, hu, hv⟩ := hstep
    exact ReflTransGen.head ⟨hne.symm, F, hP, hF, hv, hu⟩ ih

/-- Chains with a common endpoint can be concatenated. -/
theorem Chain.trans (h : Chain P r y x z) (h' : Chain P r y z t) : Chain P r y x t :=
  ReflTransGen.trans h h'

/-- A chain can be truncated at any phase between its endpoints. -/
theorem Chain.truncate (h : Chain P r y x z) (ht : t ∈ uIcc x z) : Chain P r y x t := by
  induction h with
  | refl =>
    obtain rfl : t = x := by simpa using ht
    exact .refl
  | @tail u v hxu huv ih =>
    rcases (uIcc_subset_uIcc_union_uIcc ht : t ∈ uIcc x u ∪ uIcc u v) with hxt | hut
    · exact ih hxt
    · by_cases heq : u = t
      · exact heq ▸ hxu
      · obtain ⟨_, F, hP, hF, hu, hv⟩ := huv
        exact ReflTransGen.tail hxu ⟨heq, F, hP, hF, hu, hu.of_mem_uIcc hv hut⟩

private theorem Chain.exists_valid_of_ne (h : Chain P r y x t) (hne : x ≠ t) :
    ∃ F : Finset ℂ, P F ∧ (∀ a ∈ F, IsAlgebraic ℚ a) ∧ Valid F r y t := by
  rcases ReflTransGen.cases_tail h with heq | ⟨_, _, hstep⟩
  · exact (hne heq.symm).elim
  · obtain ⟨_, F, hP, hF, _, ht⟩ := hstep
    exact ⟨F, hP, hF, ht⟩

/-- A chain between distinct phases supplies a valid set of centres at each phase of the
interval. -/
theorem Chain.exists_valid (h : Chain P r y x z) (hne : x ≠ z) (ht : t ∈ uIcc x z) :
    ∃ F : Finset ℂ, P F ∧ (∀ a ∈ F, IsAlgebraic ℚ a) ∧ Valid F r y t := by
  by_cases hxt : x = t
  · subst t
    exact h.symm.exists_valid_of_ne hne.symm
  · exact (h.truncate ht).exists_valid_of_ne hxt

private theorem nonvertical_of_dist_le {a : ℂ} (hne : x ≠ z)
    (hx : dist (linePoint x y) a = r) (hz : dist (linePoint z y) a ≤ r) : a.re ≠ x := by
  intro heq
  rw [← hx, ← sq_le_sq₀ dist_nonneg dist_nonneg, dist_linePoint_sq, dist_linePoint_sq,
    heq, sub_self, zero_pow (by decide)] at hz
  linarith only [hz, sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)]

/-- Finitely many endpoint tests suffice to transport the chain. Every contact in these
tests is nonvertical. -/
theorem Chain.exists_support (h : Chain P r y x z) :
    ∃ T : Set (ℝ × ℂ), T.Finite ∧
      (∀ p ∈ T, IsAlgebraic ℚ p.2) ∧
      (∀ p ∈ T, dist (linePoint p.1 y) p.2 ≤ r) ∧
      (∀ p ∈ T, dist (linePoint p.1 y) p.2 = r → p.2.re ≠ p.1) ∧
      ∀ (s y' : ℝ) (f : ℝ → ℝ), (∀ p ∈ T, dist (linePoint (f p.1) y') p.2 ≤ s) →
        Chain P s y' (f x) (f z) := by
  induction h with
  | refl => exact ⟨∅, finite_empty, by simp, by simp, by simp, fun _ _ _ _ ↦ .refl⟩
  | @tail u v _ hstep ih =>
    obtain ⟨T, hfin, halg, hactive, hnv, htransport⟩ := ih
    obtain ⟨hne, F, hP, hF, hu, hv⟩ := hstep
    let E := ({u, v} : Set ℝ) ×ˢ (F : Set ℂ)
    have hE : E.Finite := ((finite_singleton v).insert u).prod F.finite_toSet
    refine ⟨T ∪ E, hfin.union hE, ?_, ?_, ?_, ?_⟩
    · rintro p (hp | hp)
      · exact halg p hp
      · exact hF p.2 hp.2
    · rintro p (hp | hp)
      · exact hactive p hp
      · rcases mem_insert_iff.mp hp.1 with heq | heq
        · simpa only [heq] using hu p.2 hp.2
        · simpa only [mem_singleton_iff.mp heq] using hv p.2 hp.2
    · rintro p (hp | hp) hcontact
      · exact hnv p hp hcontact
      · rcases mem_insert_iff.mp hp.1 with heq | heq
        · exact nonvertical_of_dist_le (heq ▸ hne) hcontact (hv p.2 hp.2)
        · exact nonvertical_of_dist_le ((mem_singleton_iff.mp heq) ▸ hne.symm) hcontact
            (hu p.2 hp.2)
    · intro s y' f hvalid
      have hxu := htransport s y' f fun p hp ↦ hvalid p (.inl hp)
      by_cases heq : f u = f v
      · exact heq ▸ hxu
      · exact ReflTransGen.tail hxu ⟨heq, F, hP, hF,
          fun a ha ↦ hvalid (u, a) (.inr ⟨by simp, ha⟩),
          fun a ha ↦ hvalid (v, a) (.inr ⟨by simp, ha⟩)⟩

/-- At a transcendental radius, chains covering the intervals for the lengths of an
infinite walk persist together at a smaller radius and a positive algebraic width. -/
theorem exists_lt_radius_of_chains {P : ℝ → Finset ℂ → Prop} {S : Finset ℝ} {w : ℝ}
    (hS : ∀ d ∈ S, 0 < d) (halg : ∀ d ∈ S, IsAlgebraic ℚ d)
    (hr : ¬ IsAlgebraic ℚ r) (hw : HasInfiniteComponent S w)
    (hchain : ∀ d ∈ S, d < w → Chain (P d) r y x (x + w - d)) :
    ∃ s < r, ∃ t > 0, IsAlgebraic ℚ t ∧ HasInfiniteComponent S t ∧
      ∃ y' x' : ℝ, ∀ d ∈ S, d < t → Chain (P d) s y' x' (x' + t - d) := by
  classical
  obtain ⟨t, ht, htw, htalgebraic, hinf⟩ := exists_pos_isAlgebraic_width_le hS halg hw
  let D := S.filter (· < t)
  have hshort (d : D) : Chain (P d) r y x (x + (t - d)) := by
    obtain ⟨hdS, hdt⟩ := Finset.mem_filter.mp d.property
    refine (hchain d hdS (hdt.trans_le htw)).truncate (mem_uIcc_of_le ?_ ?_)
    · exact le_add_of_nonneg_right (sub_nonneg.mpr hdt.le)
    · linarith only [htw]
  choose U hfin hUalg hactive hnv htransport using fun d ↦ (hshort d).exists_support
  let T := ⋃ d, U d
  have hT : T.Finite := finite_iUnion hfin
  have hTalg (p : ℝ × ℂ) (hp : p ∈ T) : IsAlgebraic ℚ p.2 := by
    obtain ⟨d, hd⟩ := mem_iUnion.mp hp
    exact hUalg d p hd
  have hTactive (p : ℝ × ℂ) (hp : p ∈ T) : dist (linePoint p.1 y) p.2 ≤ r := by
    obtain ⟨d, hd⟩ := mem_iUnion.mp hp
    exact hactive d p hd
  have hTnv (p : ℝ × ℂ) (hp : p ∈ T) (heq : dist (linePoint p.1 y) p.2 = r) :
      p.2.re ≠ p.1 := by
    obtain ⟨d, hd⟩ := mem_iUnion.mp hp
    exact hnv d p hd heq
  obtain ⟨s, hs, y', f, hf, htests⟩ :=
    exists_strict_line_reparametrization hr x hT hTalg hTactive hTnv
  refine ⟨s, hs, t, ht, htalgebraic, hinf, y', f x, fun d hd hdt ↦ ?_⟩
  let i : D := ⟨d, Finset.mem_filter.mpr ⟨hd, hdt⟩⟩
  have h := htransport i s y' f fun p hp ↦ htests p (mem_iUnion_of_mem i hp)
  change Chain (P d) s y' (f x) (f (x + (t - d))) at h
  simpa only [hf _ (htalgebraic.sub (halg d hd)), add_sub_assoc] using h

end TDCSG.CriticalRadius.IntervalWalk
