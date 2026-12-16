/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.SwitchCodeBasic

/-! # Closed chains and affine functions of the bits -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance TDCSG.Tensor.CrossingPower
open TDCSG.Walls.SwitchTable

namespace TDCSG.Tiling.SwitchCode

variable {m k : ℕ} {T : Fin (2 * m) → Word m} {e : Fin m × Bool ≃ Fin (2 * m)}
  {V : Fin k → Word m → ℂ}

/-- From a row just before a switch to the row just after the opposite switch. -/
def turn (e : Fin m × Bool ≃ Fin (2 * m)) (x : Fin (2 * m)) :=
  next (e ((e.symm x).1, !(e.symm x).2))

theorem turn_apply (e : Fin m × Bool ≃ Fin (2 * m)) (t : Fin m) (b : Bool) :
    turn e (e (t, b)) = next (e (t, !b)) := by simp [turn]

theorem turn_injective (e : Fin m × Bool ≃ Fin (2 * m)) : Function.Injective (turn e) := by
  intro x y h
  have he := e.injective (next_injective h)
  apply e.symm.injective
  simp only [Prod.mk.injEq] at he
  exact Prod.ext he.1 (by simpa using congrArg Bool.not he.2)

private theorem constant_of_next (hm : 0 < m) (g : Fin (2 * m) → ℂ)
    (hg : ∀ x, g (next x) = g x) :
    ∃ c, ∀ x, g x = c := by
  refine ⟨g ⟨0, by omega⟩, ?_⟩
  rintro ⟨n, hn⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    let x : Fin (2 * m) := ⟨n, by omega⟩
    rw [← show next x = ⟨n + 1, hn⟩ by simp [x, next, hn], hg]
    exact ih x.isLt

/-- A function constant along the turns has opposite jumps on the two
occurrences of each bit. Hence it is affine in the bits on these rows. -/
theorem affine_of_turn (h : Directed T e) (hm : 0 < m) (f : Fin (2 * m) → ℂ)
    (hf : ∀ x, f (turn e x) = f x) :
    ∃ (c : ℂ) (d : Fin m → ℂ), ∀ x, f x = c + ∑ t, if T x t then d t else 0 := by
  let d := fun t ↦ f (next (e (t, false))) - f (e (t, false))
  let g := fun x ↦ ∑ t, if T x t then d t else 0
  have he (x) : g (next x) - g x = f (next x) - f x := by
    obtain ⟨⟨t, b⟩, rfl⟩ := e.surjective x
    unfold g
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single t]
    · rw [before h, after h]
      have h₀ := hf (e (t, false))
      have h₁ := hf (e (t, true))
      simp only [turn_apply, Bool.not_false, Bool.not_true] at h₀ h₁
      cases b
      · simp [d]
      · simp [d, h₀, h₁]
    · intro j _ hj
      rw [unchanged h t b j hj, sub_self]
    · simp
  obtain ⟨c, hc⟩ := constant_of_next hm (fun x ↦ f x - g x) (fun x ↦ by
    linear_combination -(he x))
  exact ⟨c, d, fun x ↦ sub_eq_iff_eq_add.mp (hc x)⟩

private theorem weighted_scalar (hs : Supported T V) (hi : Function.Injective T)
    (ha : Active V) (hc : IsCode V) (hd : ∀ t, Detects V {t})
    (c : ℂ) (d : Fin m → ℂ) :
    Scalar fun i j ↦ ∑ x, (c + ∑ t, if T x t then d t else 0) *
      (conj (amp T V x i) * amp T V x j) := by
  choose p _ hp using fun t ↦ hs.side hi ha (hd t) true
  refine ⟨c + ∑ t, d t * p t, fun i j ↦ ?_⟩
  let W := fun x ↦ conj (amp T V x i) * amp T V x j
  have hterm (x : Fin (2 * m)) (t : Fin m) :
      (if T x t then d t else 0) * W x = d t * (if T x t then W x else 0) := by
    split <;> simp
  change ∑ x, (c + ∑ t, if T x t then d t else 0) * W x = _
  simp_rw [add_mul, Finset.sum_mul, hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm
    (f := fun x t ↦ d t * (if T x t then W x else 0))]
  simp_rw [← Finset.mul_sum]
  unfold W
  rw [hs.total hi hc]
  simp_rw [hp]
  split <;> simp

/-- A set of rows closed under turns has scalar compression, with no
assumption about the number or connectivity of the components. -/
theorem closed_scalar (h : Directed T e) (hs : Supported T V) (hi : Function.Injective T)
    (ha : Active V) (hc : IsCode V) (hd : ∀ t, Detects V {t})
    (s : Finset (Fin (2 * m))) (hn : s.Nonempty) (hclosed : ∀ x ∈ s, turn e x ∈ s) :
    Scalar fun i j ↦ ∑ x ∈ s, conj (amp T V x i) * amp T V x j := by
  have he : s.image (turn e) = s := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr hclosed
    · rw [Finset.card_image_of_injective _ (turn_injective e)]
  have hm : 0 < m := by obtain ⟨x, _⟩ := hn; have := x.isLt; omega
  let f := fun x ↦ if x ∈ s then (1 : ℂ) else 0
  have hf (x) : f (turn e x) = f x := by
    have hx : turn e x ∈ s ↔ x ∈ s := by
      conv_lhs => rw [← he]
      exact ⟨fun ha ↦ by
        obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp ha
        exact (turn_injective e hy') ▸ hy, Finset.mem_image_of_mem _⟩
    simp only [f, hx]
  obtain ⟨c, d, hd'⟩ := affine_of_turn h hm f hf
  have hw := weighted_scalar hs hi ha hc hd c d
  simp_rw [← hd'] at hw
  simpa only [f, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] using hw

end TDCSG.Tiling.SwitchCode
