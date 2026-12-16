/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SwitchTable
public import TDCSG.Tiling.DistanceRecovery
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Amplitudes on a binary switch walk -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

/-- The table contains the computational support, with no extra index register. -/
def Supported (T : Fin (2 * m) → Word m) (V : Fin k → Word m → ℂ) : Prop :=
  ∀ i w, V i w ≠ 0 → ∃ t, T t = w

/-- Both values of each site occur on the actual support. -/
def Active (V : Fin k → Word m → ℂ) : Prop :=
  ∀ t b, ∃ i w, V i w ≠ 0 ∧ w t = b

/-- Every edge of the binary cube among the listed words in direction `t` is local. -/
def Local (T : Fin (2 * m) → Word m) (t : Fin m) : Prop :=
  ∀ x y, T x t ≠ T y t → (∀ j, j ≠ t → T x j = T y j) →
    next x = y ∨ next y = x

/-- The entire amplitude row at a position on the walk. -/
def amp (T : Fin (2 * m) → Word m) (V : Fin k → Word m → ℂ)
    (x : Fin (2 * m)) (i : Fin k) : ℂ :=
  V i (T x)

theorem next_injective : Function.Injective (next (m := m)) := by
  intro x y h
  simp only [next, Fin.ext_iff] at h
  split_ifs at h <;> simp only at h <;> omega

theorem before (h : Directed T e) (t : Fin m) (b : Bool) : T (e (t, b)) t = b :=
  ((h _ t b).mp rfl).1

theorem after (h : Directed T e) (t : Fin m) (b : Bool) : T (next (e (t, b))) t = !b := by
  have hn := ((h _ t b).mp rfl).2
  rw [before h] at hn
  cases b <;> grind

theorem unchanged (h : Directed T e) (t : Fin m) (b : Bool) (j : Fin m) (hj : j ≠ t) :
    T (e (t, b)) j = T (next (e (t, b))) j := by
  by_contra hn
  obtain ⟨c, hc⟩ := (h.change_iff _ _).mp hn
  exact hj (congrArg Prod.fst (e.injective hc))

/-- A nonempty side of a correctable bit has a nonzero scalar compression. -/
theorem Active.side (ha : Active V) {t : Fin m} (hd : Detects V {t}) (b : Bool) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i j,
      (∑ w, if w t = b then conj (V i w) * V j w else 0) = if i = j then c else 0 := by
  obtain ⟨c, hc⟩ := hd.cylinder (fun _ ↦ b)
  simp only [cylinder, Finset.mem_singleton, forall_eq] at hc
  refine ⟨c, ?_, hc⟩
  obtain ⟨i, w, hi, hw⟩ := ha t b
  have hp : 0 < ∑ y, if y t = b then Complex.normSq (V i y) else 0 := by
    apply Finset.sum_pos'
    · intro y _
      split
      · exact Complex.normSq_nonneg _
      · exact le_rfl
    · exact ⟨w, Finset.mem_univ _, by rw [ite_eq_left hw]; exact Complex.normSq_pos.mpr hi⟩
  have hs := hc i i
  rw [ite_eq_left rfl] at hs
  have he (z : ℂ) : conj z * z = (Complex.normSq z : ℂ) := by rw [mul_comm, Complex.mul_conj]
  rw [← hs]
  simpa only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero, he]
    using Complex.ofReal_ne_zero.mpr hp.ne'

/-- Pull the scalar compression back along a table with no repeated words. -/
theorem Supported.side (hs : Supported T V) (hi : Function.Injective T) (ha : Active V)
    {t : Fin m} (hd : Detects V {t}) (b : Bool) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i j,
      (∑ x, if T x t = b then conj (amp T V x i) * amp T V x j else 0) =
        if i = j then c else 0 := by
  obtain ⟨c, hn, hc⟩ := ha.side hd b
  refine ⟨c, hn, fun i j ↦ ?_⟩
  rw [← hc]
  refine Fintype.sum_of_injective T hi _ _ ?_ (fun x ↦ rfl)
  intro w hw
  have hz : V j w = 0 := by_contra fun h ↦ hw (hs _ _ h)
  simp [hz]

theorem Supported.total (hs : Supported T V) (hi : Function.Injective T) (hc : IsCode V)
    (i j : Fin k) :
    ∑ x, conj (amp T V x i) * amp T V x j = if i = j then 1 else 0 := by
  rw [← hc i j, overlap]
  refine Fintype.sum_of_injective T hi _ _ ?_ (fun x ↦ rfl)
  intro w hw
  have hz : V j w = 0 := by_contra fun h ↦ hw (hs _ _ h)
  simp [hz]

end TDCSG.Tiling.SwitchCode
