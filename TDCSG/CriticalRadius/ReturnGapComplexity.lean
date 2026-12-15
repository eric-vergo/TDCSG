/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.CriticalRadius.ReturnGap

/-!
# Centre-word complexity on active frame rays
-/

@[expose] public noncomputable section

open Metric Set TDCSG.Supercritical

namespace TDCSG.CriticalRadius.ProjectionHeight.ActiveFrameRay

open ActiveTriple

variable {m n : ℕ} {p : ℂ} {R : ℝ} (a : ActiveFrameRay m n p R)

/-- The factors of length `b` that occur anywhere on the ray. -/
noncomputable def centerWords (b : ℕ) : Finset (Fin b → Bool) := by
  classical
  exact Finset.univ.filter (· ∈ range (centerWord a b))

private theorem mem_centerWords {b : ℕ} {w : Fin b → Bool} :
    w ∈ centerWords a b ↔ w ∈ range (centerWord a b) := by
  classical
  simp [centerWords]

theorem observedWords_le_card_centerWords (b s L : ℕ) :
    observedWords a b s L ≤ (centerWords a b).card := by
  classical
  apply Finset.card_le_card
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  exact (a.mem_centerWords).2 (mem_range_self (s + i))

/-- The cardinality of the ray's own language bounds the squared gap. -/
theorem one_le_mul_card_centerWords_pow (h : Admissible m n) (k : ℕ) :
    1 ≤ (R ^ 2 - threshold m n k ^ 2) *
      ((m.lcm n : ℝ) * ((centerWords a (k + 1)).card : ℝ)) ^ (2 * ((m.lcm n).totient / 2 - 1)) := by
  have hg := a.one_le_mul_lag_pow_of_observedWords h (s := 0) (k := k)
    (Nat.mul_le_mul_left (m.lcm n) (a.observedWords_le_card_centerWords (k + 1) 0 _))
  simpa only [Nat.cast_mul] using hg

/-- Each observed word contributes one closed set of bounded diameter to a cover
of the closure of the physical sites. -/
theorem exists_closed_cover_centerWords (h : Admissible m n) (k : ℕ) :
    ∃ A : (centerWords a (k + 1)) → Set ℂ, (∀ w, IsClosed (A w)) ∧
      closure (range (site a)) ⊆ ⋃ w, A w ∧
      ∀ w, ediam (A w) ≤ ENNReal.ofReal (2 * √(R ^ 2 - threshold m n k ^ 2)) := by
  let A₀ (w : centerWords a (k + 1)) := (site a) '' {i | centerWord a (k + 1) i = w.val}
  refine ⟨fun w ↦ closure (A₀ w), fun _ ↦ isClosed_closure, ?_, ?_⟩
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
    rintro z ⟨i, rfl⟩
    let w : centerWords a (k + 1) := ⟨centerWord a (k + 1) i,
      (a.mem_centerWords).2 (mem_range_self i)⟩
    exact mem_iUnion.mpr ⟨w, subset_closure ⟨i, rfl, rfl⟩⟩
  · intro w
    rw [ediam_closure, ediam_le_iff]
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [edist_dist]
    have he : centerWord a (k + 1) i = centerWord a (k + 1) j := hi.trans hj.symm
    exact ENNReal.ofReal_le_ofReal (site_bound h a a fun l hl ↦
      a.center_eq_of_centerWord_eq he ⟨l, Nat.lt_succ_of_le hl⟩)

end TDCSG.CriticalRadius.ProjectionHeight.ActiveFrameRay

end
