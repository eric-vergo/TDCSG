/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6
-/
module

public import TDCSG.Physics.SurplusMemorySpin
public import TDCSG.Physics.RouteOverlapRecovery
import Mathlib.Tactic

/-!
# Two hidden motions of a single survivor alphabet

Use a fixed cut. Every lost slot contains the same marker. The surviving
word is constant in one of two other names, so its two possibilities have
different sets of names. Pack these two orthogonal words by their symbols.
-/

@[expose] public noncomputable section

open TDCSG.Physics.SpinMask TDCSG.Physics.RouteOverlap TDCSG.Supercritical
open TDCSG.Walls.MixedSpelling
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.SurplusMemory

/-- In the second experiment the second motion exchanges the surviving names. -/
def reading (exchange route j : Bool) : Bool :=
  if exchange && route then !j else j

theorem reading_bijective (exchange route : Bool) :
    Function.Bijective (reading exchange route) := by
  exact Function.Involutive.bijective (by intro j; cases exchange <;> cases route <;>
    cases j <;> rfl)

/-- Use disjoint labels for the erased marker and the two occupied survivor
words. The marker moves to a different site on the second route. -/
def destination (exchange route : Bool) : Option Bool ↪ Bool ⊕ Bool where
  toFun := fun j ↦ j.elim (.inl route) (fun x ↦ .inr (reading exchange route x))
  inj' := by
    rintro (_ | i) (_ | j) h
    · rfl
    · contradiction
    · contradiction
    exact congrArg some ((reading_bijective exchange route).injective (Sum.inr.inj h))

/-- The two experiments can be performed in the same patch with a common
finite cap. Within a route one word works on every register and input. -/
theorem reading_words {m n : ℕ} {r : ℝ} {z : ℂ}
    (h : Admissible m n) (he : Even m) (hf : Even n) (hr : 128 ≤ r)
    (X : Option Bool ↪ sites m n (1 / 10) z) (Y : Bool ⊕ Bool ↪ sites m n (1 / 10) z) :
    ∃ B : ℕ, ∀ e b : Bool, ∃ w : Word, w.length ≤ B ∧
      ∀ j v, (eval m n r w).2 (frame (X j) v) = frame (Y (destination e b j)) v := by
  choose w hw using fun t : Bool × Bool ↦
    even_matching h he hf hr X ((destination t.1 t.2).trans Y)
  exact ⟨Finset.univ.sup (fun t ↦ (w t).length), fun e b ↦ ⟨w (e, b),
    Finset.le_sup (f := fun t ↦ (w t).length) (Finset.mem_univ _), hw (e, b)⟩⟩

/-- One decoder retains all matrix units across the two survivor alphabets
when the two motions agree on those alphabets. -/
theorem reading_recovers :
    ∃ decode : Unit → Matrix Bool Bool ℂ, (∑ d, (decode d)ᴴ * decode d = 1) ∧
      ∀ a : Bool → ℂ, (∑ r, a r * conj (a r)) = 1 →
        Exact (reading false) a (fun _ : Unit ↦ 1) decode := by
  refine ⟨fun _ ↦ 1, by simp, ?_⟩
  intro a ha i j u v
  have he (r : Bool) : write (reading false r) = 1 := by
    ext x y
    simp [write_apply, reading, Matrix.one_apply, eq_comm]
  simp only [he, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hij : i = j <;> by_cases huv : u = v <;> simp [hij, huv]
  simpa using ha

/-- The same two packed output symbols cannot carry a qubit when one
motion exchanges them. This includes mixed encoders. -/
theorem reading_bound {I P D : Type*} [Fintype I] [DecidableEq I] [Fintype P] [Fintype D]
    (a : Bool → ℂ) (ha : ∀ r, a r ≠ 0) (encode : P → Matrix Bool I ℂ)
    (present : ∃ p, encode p ≠ 0) (decode : D → Matrix I Bool ℂ)
    (complete : (∑ d, (decode d)ᴴ * decode d) = 1) (h : Exact (reading true) a encode decode) :
    Fintype.card I ≤ 1 := by
  have hc := card_lt_of_nonscalar _ (fun b ↦ (reading_bijective true b).injective) a ha
    encode present decode complete h
    (nonscalar_of_collision _ (show false ≠ true by decide) rfl)
  simpa using hc

end TDCSG.Physics.SurplusMemory
