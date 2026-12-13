/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.IsolatedExamples
import TDCSG.CriticalRadius.Five
import TDCSG.CriticalRadius.Statements
import TDCSG.CriticalRadius.StrictOrbit

/-!
# Infinite orbits of finitely isolated points

Finite disk-test isolation is preserved by every element of the equal-order, equal-radius
group. At each of the orders five, eight, ten, and twelve, an explicitly isolated seed has an
infinite orbit at the critical radius. Every point of that orbit is also finitely isolated.
-/

@[expose] public section

open Complex Equiv Metric Relation Set
open TDCSG.CriticalRadius
open scoped Real goldenRatio

namespace TDCSG.Family

/-- Precomposing finitely many disk tests by the inverse of the group element that carries
the seed to a new point isolates the new point. -/
theorem FinitelyIsolated.of_mem_orbit {n : ℕ} {r : ℝ} {p q : ℂ}
    (hp : FinitelyIsolated n r p) (hq : q ∈ orbit n n r r p) : FinitelyIsolated n r q := by
  classical
  obtain ⟨g, hg, rfl⟩ := hq
  obtain ⟨T, hT⟩ := hp
  let a : GG n n r r := ⟨g, hg⟩
  let f (t : GG n n r r × ({leftCenter, rightCenter} : Set ℂ)) :
      GG n n r r × ({leftCenter, rightCenter} : Set ℂ) := (t.1 * a⁻¹, t.2)
  refine ⟨T.image f, fun z hz ↦ Perm.inv_eq_iff_eq.mp (hT (g⁻¹ z) ?_)⟩
  intro t ht
  simpa [f, a, diskTestSignature, Perm.mul_apply] using
    hz (f t) (Finset.mem_image_of_mem f ht)

/-- An infinite orbit containing a finitely isolated point gives infinitely many finitely
isolated points with infinite orbits. -/
theorem infinite_finitelyIsolated_of_infinite_orbit {n : ℕ} {r : ℝ} {p : ℂ}
    (hp : FinitelyIsolated n r p) (hinf : (orbit n n r r p).Infinite) :
    {q : ℂ | FinitelyIsolated n r q ∧ (orbit n n r r q).Infinite}.Infinite := by
  refine hinf.mono fun q hq ↦ ⟨hp.of_mem_orbit hq, ?_⟩
  rwa [orbit_eq_of_mem hq]

/-- At the fivefold critical radius, the isolated seed of the chord has an infinite orbit. -/
theorem finitelyIsolated_and_infinite_orbit_criticalRadius_five :
    let p := (((3 - 2 * φ : ℝ) : ℂ) * Five.Cyc.embed Five.pointE)
    FinitelyIsolated 5 (criticalRadius 5) p ∧
      (orbit 5 5 (criticalRadius 5) (criticalRadius 5) p).Infinite := by
  let x := 3 - 2 * φ
  let V := Five.Cyc.embed Five.pointE
  refine ⟨finitelyIsolated_criticalRadius_five, ?_⟩
  have hr : √(3 + φ) ≤ criticalRadius 5 := le_of_eq criticalRadius_five.symm
  have h₁ := Real.one_lt_goldenRatio
  have h₂ := Real.goldenRatio_lt_two
  have hreach : {s | ChordReach 5 (criticalRadius 5) ((x : ℂ) * V) V
      [Five.word₁, Five.word₂, Five.word₃] 0 s}.Infinite := by
    refine infinite_chordReach_of_wrapped_translation (a := -1 - x) (b := 1 - x)
      (δ := 2 * φ - 2) ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      (by linarith) (by linarith) ?_ ?_ ?_
    · intro t ht h
      rcases le_or_gt (x + t) (1 - φ) with h' | h'
      · refine ReflTransGen.single ⟨Five.word₁, by simp, ?_⟩
        convert Five.applyWord_word₁ hr (t := x + t) ⟨by linarith [ht.1], h'⟩ using 1 <;>
          dsimp only [V] <;> push_cast <;> ring_nf
      · refine ReflTransGen.single ⟨Five.word₂, by simp, ?_⟩
        convert Five.applyWord_word₂ hr (t := x + t) ⟨h'.le, by linarith⟩ using 1 <;>
          dsimp only [V] <;> push_cast <;> ring_nf
    · intro t ht h
      refine ReflTransGen.single ⟨Five.word₃, by simp, ?_⟩
      convert Five.applyWord_word₃ hr (t := x + t) ⟨by linarith, by linarith [ht.2]⟩ using 1 <;>
        dsimp only [V] <;> push_cast <;> ring_nf
    · intro k m h
      obtain ⟨_, hk⟩ := Five.eq_zero_of_add_mul_phi_eq_zero
        (a := -2 * k + 2 * m) (b := 2 * k) (by push_cast; linear_combination h)
      omega
  exact infinite_orbit_of_infinite_chordReach Five.embed_pointE_ne_zero hreach

/-- At the eightfold critical radius, the boundary seed of the chord is finitely isolated and
has an infinite orbit. -/
theorem finitelyIsolated_and_infinite_orbit_criticalRadius_eight :
    FinitelyIsolated 8 (criticalRadius 8) Eight.pStar ∧
      (orbit 8 8 (criticalRadius 8) (criticalRadius 8) Eight.pStar).Infinite := by
  exact ⟨finitelyIsolated_criticalRadius_eight,
    infinite_orbit_pStar_eight (le_of_eq criticalRadius_eight.symm)⟩

/-- At the tenfold critical radius, the isolated seed of the chord has an infinite orbit. -/
theorem finitelyIsolated_and_infinite_orbit_criticalRadius_ten :
    FinitelyIsolated 10 (criticalRadius 10) (Five.Cyc.embed Ten.dirU) ∧
      (orbit 10 10 (criticalRadius 10) (criticalRadius 10) (Five.Cyc.embed Ten.dirU)).Infinite := by
  let V := Five.Cyc.embed Ten.dirU
  refine ⟨finitelyIsolated_criticalRadius_ten, ?_⟩
  have hr : √(4 - φ) ≤ criticalRadius 10 := le_of_eq criticalRadius_ten.symm
  have h₁ := Real.one_lt_goldenRatio
  have hreach : {s | ChordReach 10 (criticalRadius 10) V V
      [Ten.word₁, Ten.word₂, Ten.word₃] 0 s}.Infinite := by
    refine infinite_chordReach_of_wrapped_translation (a := -2 * φ) (b := 2 * φ - 2)
      (δ := 2 * φ - 2) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) ?_ ?_ ?_
    · intro t ht h
      rcases le_or_gt (1 + t) (1 - φ) with h' | h'
      · refine ReflTransGen.single ⟨Ten.word₁, by simp, ?_⟩
        convert Ten.applyWord_word₁ hr (s := 1 + t) ⟨by linarith [ht.1], h'⟩ using 1 <;>
          dsimp only [V] <;> push_cast <;> ring_nf
      · refine ReflTransGen.single ⟨Ten.word₂, by simp, ?_⟩
        convert Ten.applyWord_word₂ hr (s := 1 + t) ⟨h'.le, by linarith⟩ using 1 <;>
          dsimp only [V] <;> push_cast <;> ring_nf
    · intro t ht h
      refine ReflTransGen.single ⟨Ten.word₃, by simp, ?_⟩
      convert Ten.applyWord_word₃ hr (s := 1 + t) ⟨by linarith, by linarith [ht.2]⟩ using 1 <;>
        dsimp only [V] <;> push_cast <;> ring_nf
    · intro k m h
      obtain ⟨ha, hb⟩ := Five.eq_zero_of_add_mul_phi_eq_zero
        (a := -2 * k - 2 * m) (b := 2 * k + 4 * m) (by push_cast; linear_combination h)
      omega
  exact infinite_orbit_of_infinite_chordReach Ten.embed_dirU_ne_zero hreach

/-- At the twelvefold critical radius, the boundary seed of the chord is finitely isolated and
has an infinite orbit. -/
theorem finitelyIsolated_and_infinite_orbit_criticalRadius_twelve :
    FinitelyIsolated 12 (criticalRadius 12) Twelve.pStar ∧
      (orbit 12 12 (criticalRadius 12) (criticalRadius 12) Twelve.pStar).Infinite := by
  exact ⟨finitelyIsolated_criticalRadius_twelve,
    infinite_orbit_pStar_twelve (le_of_eq criticalRadius_twelve.symm)⟩

/-- Each quartic rotation order has a finitely isolated point with an infinite orbit at the
critical radius. -/
theorem exists_finitelyIsolated_infinite_orbit_criticalRadius_of_mem_quartic_orders {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    ∃ p : ℂ, FinitelyIsolated n (criticalRadius n) p ∧
      (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact ⟨_, finitelyIsolated_and_infinite_orbit_criticalRadius_five⟩
  · exact ⟨_, finitelyIsolated_and_infinite_orbit_criticalRadius_eight⟩
  · exact ⟨_, finitelyIsolated_and_infinite_orbit_criticalRadius_ten⟩
  · exact ⟨_, finitelyIsolated_and_infinite_orbit_criticalRadius_twelve⟩

/-- At the critical radius of each quartic rotation order there are infinitely many finitely
isolated points with infinite orbits. -/
theorem infinite_finitelyIsolated_criticalRadius_of_mem_quartic_orders {n : ℕ}
    (hn : n ∈ ({5, 8, 10, 12} : Finset ℕ)) :
    {p : ℂ | FinitelyIsolated n (criticalRadius n) p ∧
      (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite}.Infinite := by
  obtain ⟨p, hp, hinf⟩ :=
    exists_finitelyIsolated_infinite_orbit_criticalRadius_of_mem_quartic_orders hn
  exact infinite_finitelyIsolated_of_infinite_orbit hp hinf

/-- A finitely isolated point in an infinite orbit at the critical radius implies algebraicity
of the critical radius. -/
theorem isAlgebraic_criticalRadius_of_exists_finitelyIsolated_infinite_orbit {n : ℕ}
    (h : ∃ p : ℂ, FinitelyIsolated n (criticalRadius n) p ∧
      (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) :
    IsAlgebraic ℚ (criticalRadius n) := by
  obtain ⟨p, hp, hinf⟩ := h
  have hne : (infiniteRadii n).Nonempty := ⟨_, infinite_GG_of_infinite_orbit hinf⟩
  exact isAlgebraic_of_finitelyIsolated (order_ne_zero_of_nonempty hne)
    (zero_lt_one.trans (one_lt_criticalRadius hne)) hp

end TDCSG.Family

end
