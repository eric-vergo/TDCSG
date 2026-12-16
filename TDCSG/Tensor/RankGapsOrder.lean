/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.RankGapsFive

/-! # Sorting distinct switch times and certifying a simple walk -/

@[expose] public section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps

open Laminar.CrossingExample (reading)

variable {m q : ℕ} {z : Fin m × Site → ℂ}

/-- Each switch is assigned a distinct integer time. Compress the times to consecutive
positions, keeping the state at each requested threshold before the last event. -/
theorem compress (t : Fin m × Bool → ℕ) (ht : Function.Injective t) :
    ∃ e : Fin m × Bool ≃ Fin (2 * m),
      (∀ a b, e a < e b ↔ t a < t b) ∧
      ∀ u, (∃ x, u ≤ t x) → ∃ i, ∀ a, e a < i ↔ t a < u := by
  classical
  let c := Equiv.ofInjective t ht
  let := Fintype.ofEquiv _ c
  let o := Fintype.orderIsoFinOfCardEq (Set.range t)
    (show Fintype.card (Set.range t) = 2 * m by
      rw [← Fintype.card_congr c]; simp [mul_comm])
  let e := c.trans o.symm.toEquiv
  have he (a b) : e a < e b ↔ t a < t b := o.symm.lt_iff_lt
  refine ⟨e, he, fun u hu ↦ ?_⟩
  let s := Finset.univ.filter fun a ↦ u ≤ t a
  obtain ⟨b, hb, hmin⟩ := s.exists_min_image t (by simpa [s, Finset.Nonempty] using hu)
  have hub := (Finset.mem_filter.mp hb).2
  refine ⟨e b, fun a ↦ (he a b).trans ⟨fun h ↦ ?_, fun h ↦ h.trans_le hub⟩⟩
  exact lt_of_not_ge fun hn ↦ h.not_ge (hmin a (by simp [s, hn]))

/-- Two chords interlace in the given direction. -/
def Cross (t : Fin m × Bool → ℕ) (a b : Fin m) : Prop :=
  t (a, false) < t (b, false) ∧ t (b, false) < t (a, true) ∧ t (a, true) < t (b, true)

/-- Connectedness in the form that every predicate constant across crossings is constant. -/
def Linked (t : Fin m × Bool → ℕ) : Prop :=
  ∀ P : Fin m → Prop, (∀ a b, Cross t a b → (P a ↔ P b)) → ∀ a b, P a → P b

/-- A proper nonempty block of complete pairs would disconnect the interlacing graph. -/
theorem distinct_of_linked {t : Fin m × Bool → ℕ} {e : Fin m × Bool ≃ Fin (2 * m)}
    (he : ∀ a b, e a < e b ↔ t a < t b) (ht : Linked t) (v : Word m) :
    Function.Injective fun i : Fin (2 * m) ↦ walk e v i.val := by
  suffices h : ∀ r s : Fin (2 * m), r < s → walk e v r.val ≠ walk e v s.val by
    exact fun r s h' ↦ le_antisymm (not_lt.mp fun hs ↦ h s r hs h'.symm)
      (not_lt.mp fun hr ↦ h r s hr h')
  intro r s hrs h
  let I (i : Fin (2 * m)) := r ≤ i ∧ i < s
  let P (a : Fin m) := I (e (a, false))
  have both (a : Fin m) (b : Bool) : P a ↔ I (e (a, b)) := by
    cases b
    · rfl
    · have ha := congrFun h a
      simp only [walk] at ha
      unfold P I
      by_cases hr : (e (a, false)).val < r.val <;>
        by_cases hs : (e (a, false)).val < s.val <;>
        by_cases hr' : (e (a, true)).val < r.val <;>
        by_cases hs' : (e (a, true)).val < s.val <;>
        cases hv : v a <;> simp [hr, hs, hr', hs', hv] at ha <;> omega
  have eq (a b) (hab : Cross t a b) : P a ↔ P b := by
    have h₁ := (he _ _).mpr hab.1
    have h₂ := (he _ _).mpr hab.2.1
    have h₃ := (he _ _).mpr hab.2.2
    have ea := both a true
    have eb := both b true
    unfold P I at *
    omega
  obtain ⟨⟨a, b⟩, ha⟩ := e.surjective r
  obtain ⟨⟨c, d⟩, hc⟩ := e.surjective s
  have hp : P a := (both a b).mpr (by rw [ha]; exact ⟨le_rfl, hrs⟩)
  have hq := (both c d).mp (ht P eq a c hp)
  rw [hc] at hq
  exact lt_irrefl _ hq.2

end TDCSG.Tensor.CrossingPower.CutSynthesis.RankGaps
