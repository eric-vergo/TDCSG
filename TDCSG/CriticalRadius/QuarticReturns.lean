/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.QuarticLines
import TDCSG.CriticalRadius.EnclosingDisk
import TDCSG.CriticalRadius.Five
import TDCSG.CriticalRadius.Statements

/-!
# Chord returns at the quartic critical radii

Finite lists of return words give infinitely many reachable chord parameters at the
critical radius for each of the orders `5`, `8`, `10`, and `12`.
-/

@[expose] public section

open Complex Relation Set
open scoped Real goldenRatio

namespace TDCSG.CriticalRadius

private theorem isAlgebraic_five_zeta : IsAlgebraic ℚ Five.zeta :=
  isAlgebraic_of_pow_eq_one (by decide) Five.zeta_pow_five

private theorem infinite_chordReach_five {r : ℝ} (hr : √(3 + φ) ≤ r) :
    IsAlgebraic ℚ (Five.Cyc.embed Five.pointE) ∧
      {s | ChordReach 5 r 0 (Five.Cyc.embed Five.pointE)
        [Five.word₁, Five.word₂, Five.word₃] 0 s}.Infinite := by
  refine ⟨?_, ?_⟩
  · simpa [Five.Cyc.embed, Five.pointE, sub_eq_add_neg] using
      isAlgebraic_five_zeta.sub (isAlgebraic_five_zeta.pow 2)
  have h₁ := Real.one_lt_goldenRatio
  have h₂ := Real.goldenRatio_lt_two
  refine infinite_chordReach_of_wrapped_translation (a := -1) (b := 1) (δ := 2 * φ - 2)
    ⟨by norm_num, by norm_num⟩ (by linarith) (by linarith) ?_ ?_ ?_
  · intro t ht h
    rcases le_or_gt t (1 - φ) with h' | h'
    · exact ReflTransGen.single
        ⟨Five.word₁, by simp, by simpa only [zero_add] using Five.applyWord_word₁ hr ⟨ht.1, h'⟩⟩
    · exact ReflTransGen.single ⟨Five.word₂, by simp, by
        simpa only [zero_add] using Five.applyWord_word₂ hr ⟨h'.le, by linarith⟩⟩
  · intro t ht h
    exact ReflTransGen.single ⟨Five.word₃, by simp, by
      simpa only [zero_add, show t + (2 * φ - 2) - (1 - -1) = t + (2 * φ - 4) by ring] using
        Five.applyWord_word₃ hr ⟨by linarith, ht.2.le⟩⟩
  · intro k m h
    obtain ⟨_, hk⟩ := Five.eq_zero_of_add_mul_phi_eq_zero
      (a := -2 * k + 2 * m) (b := 2 * k) (by push_cast; linear_combination h)
    omega

private theorem infinite_chordReach_ten {r : ℝ} (hr : √(4 - φ) ≤ r) :
    IsAlgebraic ℚ (Five.Cyc.embed Ten.dirU) ∧
      {s | ChordReach 10 r 0 (Five.Cyc.embed Ten.dirU)
        [Ten.word₁, Ten.word₂, Ten.word₃] 0 s}.Infinite := by
  refine ⟨?_, ?_⟩
  · simpa [Five.Cyc.embed, Ten.dirU] using isAlgebraic_five_zeta.pow 2
  have h₁ := Real.one_lt_goldenRatio
  refine infinite_chordReach_of_wrapped_translation (a := 1 - 2 * φ) (b := 2 * φ - 1)
    (δ := 2 * φ - 2) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) ?_ ?_ ?_
  · intro t ht h
    rcases le_or_gt t (1 - φ) with h' | h'
    · exact ReflTransGen.single
        ⟨Ten.word₁, by simp, by simpa only [zero_add] using Ten.applyWord_word₁ hr ⟨ht.1, h'⟩⟩
    · exact ReflTransGen.single ⟨Ten.word₂, by simp, by
        simpa only [zero_add] using Ten.applyWord_word₂ hr ⟨h'.le, by linarith⟩⟩
  · intro t ht h
    exact ReflTransGen.single ⟨Ten.word₃, by simp, by
      simpa only [zero_add, show t + (2 * φ - 2) - (2 * φ - 1 - (1 - 2 * φ)) =
        t + -2 * φ by ring] using Ten.applyWord_word₃ hr ⟨by linarith, ht.2.le⟩⟩
  · intro k m h
    obtain ⟨ha, hb⟩ := Five.eq_zero_of_add_mul_phi_eq_zero
      (a := -2 * k - 2 * m) (b := 2 * k + 4 * m) (by push_cast; linear_combination h)
    omega

open CycQ in
private theorem infinite_chordReach_of_checks {n m : ℕ} {ζ : ℂ} {R h₁ h₂ ε : Quad m}
    {p V : CycQ m} {F : List (Entry m)} {P : List (List (Piece m))} (hn : n ≠ 0)
    (hζ : IsRoot n m ζ)
    (hh₁ : 0 ≤ h₁.toReal) (hh₂ : 0 ≤ h₂.toReal) (hε : 0 < ε.toReal) (hε' : ε.toReal < 1)
    (hreal : realizeOK R h₁ h₂ p V F = true) (hclos : closureOK h₁ h₂ ε F P = true)
    {r : ℝ} (hr : √R.toReal ≤ r) {i : ℕ} (hi : i < F.length)
    (hzero : inDom h₁ h₂ (F.getD i default) ⟨0, 0, 0⟩ = true)
    (hc : (F.getD i default).c.toReal ≠ 0) :
    IsAlgebraic ℚ (embed ζ p) ∧ IsAlgebraic ℚ (embed ζ V) ∧
      {s | ChordReach n r (embed ζ p) (embed ζ V) (F.map Entry.word) 0 s}.Infinite := by
  have hζalg : IsAlgebraic ℚ ζ :=
    isAlgebraic_of_pow_eq_one hn (hζ.exp_eq ▸ (Complex.isPrimitiveRoot_exp n hn).pow_eq_one)
  have halg (x : CycQ m) : IsAlgebraic ℚ (embed ζ x) :=
    (((isAlgebraic_intCast x.c0).add ((isAlgebraic_intCast x.c1).mul hζalg)).add
      ((isAlgebraic_intCast x.c2).mul (hζalg.pow 2))).add
      ((isAlgebraic_intCast x.c3).mul (hζalg.pow 3))
  refine ⟨halg p, halg V, ?_⟩
  have hz : (⟨0, 0, 0⟩ : Lin m).val h₁ h₂ = 0 := by simp [Lin.val]
  simp only [inDom, Bool.and_eq_true] at hzero
  obtain ⟨hlo, hhi⟩ := hzero
  have hlo' : (F.getD i default).lo.val h₁ h₂ ≤ 0 := by
    simpa only [hz] using Lin.val_le_of_le hh₁ hh₂ hlo
  have hhi' : 0 ≤ (F.getD i default).hi.val h₁ h₂ := by
    simpa only [hz] using Lin.val_le_of_le hh₁ hh₂ hhi
  refine infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ ε.toReal ^ k * ((F.getD i default).c.toReal / 2)) ?_ ?_
  · intro k l h
    exact (pow_right_strictAnti₀ hε hε').injective
      (mul_right_cancel₀ (div_ne_zero hc (by norm_num)) h)
  · intro k
    have ht : (0 : ℝ) ∈ Icc (ε.toReal ^ k * (F.getD i default).lo.val h₁ h₂)
        (ε.toReal ^ k * (F.getD i default).hi.val h₁ h₂) :=
      ⟨mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hε.le k) hlo',
        mul_nonneg (pow_nonneg hε.le k) hhi'⟩
    have h := relation_of_checks hζ hh₁ hh₂ hε hreal hclos hr
      (S := ChordReach n r (embed ζ p) (embed ζ V) (F.map Entry.word))
      (fun _ ↦ .refl) (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂)
      (fun w hw {_ _} he ↦ ReflTransGen.single ⟨w, hw, he⟩) k hi ht
    simpa [Renormalization.ract] using h

open Eight in
private theorem infinite_chordReach_eight {r : ℝ} (hr : √(10 - 5 * √2) ≤ r) :
    IsAlgebraic ℚ pStar ∧ IsAlgebraic ℚ I ∧
      {s | ChordReach 8 r pStar I (family.map CycQ.Entry.word) 0 s}.Infinite := by
  have hs := sqrt_two_bounds
  have hh : 0 ≤ radicand.toReal := by rw [toReal_radicand]; linarith
  have hε : 0 < unit.toReal := by rw [toReal_unit]; linarith
  have hε' : unit.toReal < 1 := by rw [toReal_unit]; linarith
  have hc : (family.getD 0 default).c.toReal = -8 + 8 * √2 := by simp [family, Quad.toReal]
  rw [← embed_pModel, ← embed_dirModel]
  exact infinite_chordReach_of_checks (by decide) isRoot_zeta hh hh hε hε'
    realizeOK_family closureOK_family (by rwa [toReal_radiusSq]) (i := 0)
    (by decide) (by decide +kernel) (by rw [hc]; linarith)

open Twelve in
private theorem infinite_chordReach_twelve {r : ℝ} (hr : √(40 - 22 * √3) ≤ r) :
    IsAlgebraic ℚ pStar ∧ IsAlgebraic ℚ chordDir ∧
      {s | ChordReach 12 r pStar chordDir (family.map CycQ.Entry.word) 0 s}.Infinite := by
  have hs := sqrt_three_bounds
  have hh₁ : 0 ≤ radicand₁.toReal := by rw [toReal_radicand₁]; linarith
  have hh₂ : 0 ≤ radicand₂.toReal := by rw [toReal_radicand₂]; linarith
  have hε : 0 < unit.toReal := by rw [toReal_unit]; linarith
  have hε' : unit.toReal < 1 := by rw [toReal_unit]; linarith
  have hc : (family.getD 5 default).c.toReal = 28 - 16 * √3 := by
    simp [family, Quad.toReal]
    ring
  rw [← embed_pModel, ← embed_dirModel]
  exact infinite_chordReach_of_checks (by decide) isRoot_zeta hh₁ hh₂ hε hε'
    realizeOK_family closureOK_family (by rwa [toReal_radiusSq]) (i := 5)
    (by decide) (by decide +kernel) (by rw [hc]; linarith)

/-- At every quartic order, a nondegenerate algebraic chord has infinitely many reachable
parameters at the critical radius. -/
theorem exists_infinite_chordReach_criticalRadius_with_algebraic_chord {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    ∃ (p V : ℂ) (W : List (List Letter)), V ≠ 0 ∧ IsAlgebraic ℚ p ∧ IsAlgebraic ℚ V ∧
      {s | ChordReach n (criticalRadius n) p V W 0 s}.Infinite := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · rw [criticalRadius_five]
    obtain ⟨hV, hreach⟩ := infinite_chordReach_five le_rfl
    exact ⟨0, _, _, Five.embed_pointE_ne_zero, isAlgebraic_zero, hV, hreach⟩
  · rw [criticalRadius_eight]
    exact ⟨Eight.pStar, I, _, I_ne_zero, infinite_chordReach_eight le_rfl⟩
  · rw [criticalRadius_ten]
    obtain ⟨hV, hreach⟩ := infinite_chordReach_ten le_rfl
    exact ⟨0, _, _, Ten.embed_dirU_ne_zero, isAlgebraic_zero, hV, hreach⟩
  · rw [criticalRadius_twelve]
    have hV : Twelve.chordDir ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      norm_num [Twelve.chordDir] at him
    exact ⟨Twelve.pStar, Twelve.chordDir, _, hV, infinite_chordReach_twelve le_rfl⟩

/-- At every quartic order, a finite list of return words reaches infinitely many parameters
on a chord at the critical radius. -/
theorem exists_infinite_chordReach_criticalRadius {n : ℕ} (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    ∃ (p V : ℂ) (W : List (List Letter)), V ≠ 0 ∧
      {s | ChordReach n (criticalRadius n) p V W 0 s}.Infinite := by
  obtain ⟨p, V, W, hV, _, _, hreach⟩ :=
    exists_infinite_chordReach_criticalRadius_with_algebraic_chord hn
  exact ⟨p, V, W, hV, hreach⟩

/-- At every quartic order, there is an infinite-range switch walk at the critical radius
covered by finitely many cosets of a nondense subgroup admitting a proper integer height. -/
theorem exists_infinite_switch_walk_with_finite_coset_cover_criticalRadius {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    ∃ (q : ℂ) (a c : ℕ → ℂ) (A : Finset ℂ) (H : AddSubgroup ℂ) (h : H →+ ℤ),
      (∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      ¬ Dense (H : Set ℂ) ∧ (range a).Infinite ∧
      (∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) ∧
      (∀ i, dist q (a i) ≤ criticalRadius n) ∧
      (∀ i, ∃ k : ℕ, exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i) ∧
      ∀ i, ∃ b ∈ A, a i - b ∈ H := by
  obtain ⟨p, V, W, hV, hreach⟩ := exists_infinite_chordReach_criticalRadius hn
  exact exists_infinite_switch_walk_with_finite_coset_cover_of_chordReach hn hV hreach

/-- The bounded coset and small difference thresholds are attained at every quartic order. -/
theorem criticalRadius_mem_boundedCosetRadii_and_smallDifferenceRadii {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    criticalRadius n ∈ boundedCosetRadii n ∧ criticalRadius n ∈ smallDifferenceRadii n := by
  obtain ⟨p, V, W, hV, hreach⟩ := exists_infinite_chordReach_criticalRadius hn
  exact mem_boundedCosetRadii_and_smallDifferenceRadii_of_chordReach hn hV hreach

private theorem infiniteRadii_nonempty_of_mem_quartic_orders {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) : (infiniteRadii n).Nonempty := by
  obtain ⟨p, V, W, hV, hreach⟩ := exists_infinite_chordReach_criticalRadius hn
  exact ⟨_, infinite_GG_of_infinite_orbit (infinite_orbit_of_infinite_chordReach hV hreach)⟩

private theorem eq_infiniteRadii_of_sandwich {n : ℕ} {S : Set ℝ}
    (hn : (infiniteRadii n).Nonempty) (hsub : Ioi (criticalRadius n) ⊆ S)
    (hsup : S ⊆ Ici (criticalRadius n)) (hmem : criticalRadius n ∈ S) :
    S = infiniteRadii n := by
  rw [infiniteRadii_eq_Ici hn]
  refine hsup.antisymm fun r hr ↦ ?_
  rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hlt
  · exact hmem
  · exact hsub hlt

/-- At a quartic order, the radii with bounded coset prefixes are exactly those with an
infinite group. -/
theorem boundedCosetRadii_eq_infiniteRadii {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) : boundedCosetRadii n = infiniteRadii n := by
  have hnonempty := infiniteRadii_nonempty_of_mem_quartic_orders hn
  exact eq_infiniteRadii_of_sandwich hnonempty
    (Ioi_criticalRadius_subset_boundedCosetRadii hnonempty)
    (boundedCosetRadii_subset_Ici_criticalRadius hnonempty)
    (criticalRadius_mem_boundedCosetRadii_and_smallDifferenceRadii hn).1

/-- At a quartic order, the radii with small difference prefixes are exactly those with an
infinite group. -/
theorem smallDifferenceRadii_eq_infiniteRadii {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) : smallDifferenceRadii n = infiniteRadii n := by
  have hnonempty := infiniteRadii_nonempty_of_mem_quartic_orders hn
  exact eq_infiniteRadii_of_sandwich hnonempty
    (Ioi_criticalRadius_subset_smallDifferenceRadii hnonempty)
    (smallDifferenceRadii_subset_Ici_criticalRadius hnonempty)
    (criticalRadius_mem_boundedCosetRadii_and_smallDifferenceRadii hn).2

end TDCSG.CriticalRadius

end
