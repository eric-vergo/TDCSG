/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.AtlasFrames
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Common directions and heights for infinite switch walks

If the pairwise displacements of an infinite set lie on finitely many
algebraic lines, a translate of one of those lines meets the set infinitely
often. Subtracting any point of the set from this infinite intersection
forces a parallel line in the same list. This bounds all transverse height
differences using just the finite list of lines.
-/

public section

open Complex Set
open scoped Real

namespace TDCSG.CriticalRadius

variable {A S : Set ℂ} {T : Finset (ℂ × ℂ)} {x y V : ℂ}

private theorem exists_infinite_on_translate
    (hS : S.Infinite) (hT : ∀ x ∈ S, ∃ l ∈ T, ∃ t : ℝ, x - y = l.1 + (t : ℂ) * l.2) :
    ∃ l ∈ T, {x ∈ S | x - y ∈ realAffineLine l}.Infinite := by
  by_contra! hf
  refine hS ((T.finite_toSet.biUnion (t := fun l ↦ {x ∈ S | x - y ∈ realAffineLine l})
    (fun l hl ↦ hf l hl)).subset ?_)
  intro x hx
  obtain ⟨l, hl, t, ht⟩ := hT x hx
  exact mem_iUnion₂.mpr ⟨l, hl, hx, t, ht.symm⟩

private theorem exists_direction_of_infinite_translate {l : ℂ × ℂ}
    (hS : {x ∈ S | x - y ∈ realAffineLine l}.Infinite) :
    l.2 ≠ 0 ∧ ∃ b : ℝ, ∀ x ∈ S, x - y ∈ realAffineLine l →
      (x / (l.2 / (‖l.2‖ : ℂ))).im = b := by
  have hne : l.2 ≠ 0 := by
    intro h
    refine hS ((finite_singleton (l.1 + y)).subset ?_)
    rintro x ⟨-, u, hu⟩
    exact mem_singleton_iff.mpr (sub_eq_iff_eq_add.mp (by simpa [h] using hu.symm))
  let V := l.2 / (‖l.2‖ : ℂ)
  have hV : V ≠ 0 := div_ne_zero hne (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))
  have he : (l.2 / V).im = 0 := by
    rw [show l.2 / V = (‖l.2‖ : ℂ) from (div_eq_iff hV).mpr
      (by rw [mul_comm]; exact (div_mul_cancel₀ _
        (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))).symm), ofReal_im]
  refine ⟨hne, ((l.1 + y) / V).im, ?_⟩
  rintro x - ⟨u, hu⟩
  change (x / V).im = _
  rw [sub_eq_iff_eq_add.mp hu.symm, add_right_comm, add_div, mul_div_assoc, add_im,
    mul_im, ofReal_im, he]
  ring

private theorem height_eq_of_infinite_translate {l : ℂ × ℂ} {b : ℝ}
    (hS : {x ∈ S | x - y ∈ realAffineLine l}.Infinite)
    (hb : ∀ x ∈ S, (x / V).im = b) :
    (l.1 / V).im = b - (y / V).im := by
  obtain ⟨u, ⟨hu, t, ht⟩, v, ⟨hv, s, hs⟩, huv⟩ := hS.nontrivial
  have hne : t ≠ s := by
    rintro rfl
    exact huv (sub_left_inj.mp (ht.symm.trans hs))
  have he (x : ℂ) (hx : x ∈ S) (w : ℝ) (hw : l.1 + (w : ℂ) * l.2 = x - y) :
      (l.1 / V).im + w * (l.2 / V).im = b - (y / V).im := by
    have hh := congrArg (fun z : ℂ ↦ (z / V).im) hw
    simpa only [add_div, mul_div_assoc, add_im, mul_im, ofReal_re, ofReal_im, zero_mul,
      add_zero, sub_div, sub_im, hb x hx] using hh
  have ht' := he u hu t ht
  have hs' := he v hv s hs
  have hm := (mul_eq_mul_right_iff.mp (add_left_cancel (ht'.trans hs'.symm))).resolve_left hne
  simpa only [hm, mul_zero, add_zero] using ht'

/-- A common finite algebraic line cover for differences gives finite lists
of algebraic unit directions and algebraic height differences. Each infinite
set of points uses a single direction from the list. -/
theorem CoveredByAlgebraicLines.exists_finite_heights_of_sub (ha : CoveredByAlgebraicLines A) :
    ∃ (D : Set ℂ) (H : Set ℝ), D.Finite ∧ H.Finite ∧
      (∀ V ∈ D, ‖V‖ = 1 ∧ IsAlgebraic ℚ V) ∧ (∀ b ∈ H, IsAlgebraic ℚ b) ∧
      ∀ S : Set ℂ, S.Infinite → (∀ x ∈ S, ∀ y ∈ S, x - y ∈ A) →
        ∃ V ∈ D, ∀ x ∈ S, ∀ y ∈ S, ((x - y) / V).im ∈ H := by
  obtain ⟨T, hTa, hT⟩ := ha
  let unit (l : ℂ × ℂ) := l.2 / (‖l.2‖ : ℂ)
  let D := unit '' {l ∈ (T : Set (ℂ × ℂ)) | l.2 ≠ 0}
  have hD : D.Finite := (T.finite_toSet.subset (sep_subset _ _)).image unit
  have hDa : ∀ V ∈ D, ‖V‖ = 1 ∧ IsAlgebraic ℚ V := by
    rintro _ ⟨l, ⟨hl, hne⟩, rfl⟩
    have ha := (hTa _ hl).2
    have hn : IsAlgebraic ℚ (‖l.2‖ : ℂ) := (IntervalWalk.isAlgebraic_norm ha).algebraMap
    unfold unit
    rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hne), div_eq_mul_inv]
    exact ⟨rfl, ha.mul hn.inv⟩
  let height (v : ℂ × (ℂ × ℂ) × ℂ × ℂ) := (v.2.1.1 / v.1).im - (v.2.2.1 / v.1).im
  have hH := (hD.prod (T.finite_toSet.prod T.finite_toSet)).image height
  refine ⟨D, _, hD, hH, hDa, ?_, fun S hS hsub ↦ ?_⟩
  · rintro _ ⟨⟨V, l, m⟩, ⟨hV, hl, hm⟩, rfl⟩
    have hi := (hDa _ hV).2.inv
    simp only [height, div_eq_mul_inv]
    exact (isAlgebraic_im ((hTa _ hl).1.mul hi)).sub (isAlgebraic_im ((hTa _ hm).1.mul hi))
  obtain ⟨z, hz⟩ := hS.nonempty
  obtain ⟨l, hl, hi⟩ := exists_infinite_on_translate (y := z) hS
    (fun x hx ↦ hT _ (hsub x hx z hz))
  obtain ⟨hne, b, hb⟩ := exists_direction_of_infinite_translate hi
  let V := unit l
  have hV : V ∈ D := ⟨l, ⟨hl, hne⟩, rfl⟩
  have hlevel (y : ℂ) (hy : y ∈ S) : ∃ m ∈ T, (m.1 / V).im = b - (y / V).im := by
    obtain ⟨m, hm, hi'⟩ := exists_infinite_on_translate (y := y) hi
      (fun x hx ↦ hT _ (hsub x hx.1 y hy))
    exact ⟨m, hm, height_eq_of_infinite_translate hi' (fun x hx ↦ hb x hx.1 hx.2)⟩
  refine ⟨V, hV, fun x hx y hy ↦ ?_⟩
  obtain ⟨m, hm, he⟩ := hlevel x hx
  obtain ⟨k, hk, he'⟩ := hlevel y hy
  refine ⟨(V, k, m), ⟨hV, hk, hm⟩, ?_⟩
  dsimp only [height]
  rw [he, he', sub_sub_sub_cancel_left, sub_div, sub_im]

/-- Below the atlas radius, a fixed finite list of algebraic unit directions
and algebraic height differences suffices for all infinite switch walks.
The direction may depend on the walk, and every vertex is included. -/
theorem HasSegmentAtlas.exists_finite_switch_heights {n : ℕ} {s t : ℝ}
    (h : HasSegmentAtlas n s) (hn : n ≠ 0) (ht : t < s) :
    ∃ (D : Set ℂ) (H : Set ℝ), D.Finite ∧ H.Finite ∧
      (∀ V ∈ D, ‖V‖ = 1 ∧ IsAlgebraic ℚ V) ∧ (∀ b ∈ H, IsAlgebraic ℚ b) ∧
      ∀ {p : ℂ} {a c : ℕ → ℂ}, (range a).Infinite →
        (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) → (∀ i, dist p (a i) ≤ t) →
        (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) →
          ∃ V ∈ D, ∀ i j, ((a i - a j) / V).im ∈ H := by
  obtain ⟨A, hA, hcover⟩ := h.exists_cover_switch_walk hn ht
  obtain ⟨D, H, hD, hH, hDa, hHa, hsub⟩ := hA.exists_finite_heights_of_sub
  refine ⟨D, H, hD, hH, hDa, hHa, ?_⟩
  intro p a c hinf hc ha hstep
  obtain ⟨V, hV, hv⟩ := hsub (range a) hinf (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (hcover hc ha hstep).2 i j)
  exact ⟨V, hV, fun i j ↦ hv _ (mem_range_self i) _ (mem_range_self j)⟩

end TDCSG.CriticalRadius

end
