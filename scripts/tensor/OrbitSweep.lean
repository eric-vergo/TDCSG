/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

open Set TDCSG.Tensor TDCSG.Tensor.CrossingPower TDCSG.Tensor.CrossingPower.CutSynthesis

namespace OrbitSweepChecks

/-- At each fixed positive length the universal assertion is sharp.
A real multiplier preserves the vertical line through the centre. -/
theorem universal_iff (u c : ℂ) (n : ℕ) (hn : 0 < n) :
    (∀ S : Set ℂ, S.Infinite →
      ∃ (p : Fin n × Bool → ℂ) (a h : Fin n → ℝ), Sweep p a h ∧
        ∀ i, p i ∈ S ∪ (fun x ↦ c + u * (x - c)) '' S) ↔ u.im ≠ 0 := by
  refine ⟨fun hall hu ↦ ?_, fun hu _ hS ↦ OrbitSweep.exists_sweep hS hu n⟩
  let S := {x : ℂ | x.re = c.re}
  have hS : S.Infinite := by
    have hi : Function.Injective (fun r : ℝ ↦ (⟨c.re, r⟩ : ℂ)) :=
      fun _ _ h ↦ congrArg Complex.im h
    exact (infinite_range_of_injective hi).mono (by rintro _ ⟨_, rfl⟩; rfl)
  obtain ⟨p, a, h, hs, hp⟩ := hall S hS
  have he (i) : (p i).re = c.re := by
    rcases hp i with hi | ⟨x, hx, hx'⟩
    · exact hi
    · change x.re = c.re at hx
      rw [← hx']
      simp [hx, hu]
  simpa only [he, lt_self_iff_false] using hs.right ⟨0, hn⟩

/-- A single placement on the two nonnegative integer axes supports every
labelling, including those with repeated rows. -/
theorem axes {m : ℕ} (hm : 0 < m) :
    ∃ p : Fin (2 * m) × Bool → ℂ, Function.Injective p ∧
      (∀ i, ∃ j : ℕ, p i = j ∨ p i = Complex.I * j) ∧
      ∀ (e : Fin m × Bool ≃ Fin (2 * m)) (v : Word m),
        MovableTable (p ∘ linkLabel e v) (fun i ↦ walk e v i.val) := by
  have hS : (range fun j : ℕ ↦ (j : ℂ)).Infinite :=
    infinite_range_of_injective Nat.cast_injective
  obtain ⟨p, a, h, hs, hp⟩ := OrbitSweep.exists_sweep (u := Complex.I) (c := 0)
    hS (by simp) (2 * m)
  refine ⟨p, hs.injective, fun i ↦ ?_, hs.movable hm⟩
  rcases hp i with ⟨j, hj⟩ | ⟨_, ⟨j, rfl⟩, hj⟩
  · exact ⟨j, Or.inl hj.symm⟩
  · exact ⟨j, Or.inr (by simpa using hj.symm)⟩

/-- An infinite colour range can already obstruct four indices. -/
theorem unbounded_colours :
    ¬ ∃ (g : Fin 4 → ℕ) (a : ℕ), StrictMono g ∧ ∀ i j k, i < j → j < k → g k = a := by
  rintro ⟨g, a, hg, h⟩
  exact (hg (show (2 : Fin 4) < 3 by decide)).ne
    ((h 0 1 2 (by decide) (by decide)).trans (h 0 1 3 (by decide) (by decide)).symm)

#print axioms SweepRamsey.triples
#print axioms OrbitSweep.exists_sweep
#print axioms universal_iff
#print axioms axes
#print axioms unbounded_colours

end OrbitSweepChecks
