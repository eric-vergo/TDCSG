/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Finite exponential tests for complete multiplication

A coefficient sequence with finitely many nonzero complex frequencies has a finite test for
complete multiplication. If it passes, every frequency with nonzero coefficient has finite order.
-/

@[expose] public section

namespace TDCSG.Continuation.MultiplicativeSpectrum

open Finset

/-- The sequence of moments of a finite frequency table. -/
noncomputable def moment (s : Finset ℂ) (c : ℂ → ℂ) (n : ℕ) : ℂ :=
  ∑ z ∈ s, c z * z ^ n

/-- Complete multiplication, with normalization at one, on the positive integers. -/
def Complete (a : ℕ → ℂ) : Prop :=
  a 1 = 1 ∧ ∀ m n : ℕ, a ((m + 1) * (n + 1)) = a (m + 1) * a (n + 1)

variable {s t : Finset ℂ} {c d : ℂ → ℂ}

/-- The first `s.card` positive moments determine the coefficients at nonzero frequencies. -/
theorem coeff_eq_zero (hs : 0 ∉ s) (h : ∀ n < s.card, moment s c (n + 1) = 0) :
    ∀ z ∈ s, c z = 0 := by
  classical
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have he : Function.Injective (fun j ↦ ((e j : s) : ℂ)) :=
    Subtype.val_injective.comp e.injective
  have H : (fun j ↦ c (e j) * ((e j : s) : ℂ)) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero he fun i ↦ by
      rw [← h i i.isLt, moment, ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [pow_succ', mul_assoc]
  intro z hz
  have hz' : z ≠ 0 := fun hz' ↦ hs (hz' ▸ hz)
  have H' := congrFun H (e.symm ⟨z, hz⟩)
  simpa [hz'] using H'

/-- Group frequencies after raising them to a fixed power. -/
noncomputable def grouped (s : Finset ℂ) (c : ℂ → ℂ) (b : ℕ) (z : ℂ) : ℂ := by
  classical exact ∑ x ∈ s with x ^ b = z, c x

theorem moment_pow (s : Finset ℂ) (c : ℂ → ℂ) (b n : ℕ) :
    moment (s.image fun z ↦ z ^ b) (grouped s c b) n = moment s c (b * n) := by
  classical
  unfold moment grouped
  simp only [sum_mul]
  simp_rw [pow_mul]
  rw [← sum_fiberwise_of_maps_to (g := fun z : ℂ ↦ z ^ b)
    (fun z hz ↦ mem_image_of_mem _ hz) (fun z ↦ c z * (z ^ b) ^ n)]
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun x hx ↦ ?_
  rw [(mem_filter.mp hx).2]

/-- Subtract two tables on the union of their supports. -/
private theorem moment_sub (s t : Finset ℂ) (c d : ℂ → ℂ) (n : ℕ) :
    moment (s ∪ t) (fun z ↦ (if z ∈ s then c z else 0) - (if z ∈ t then d z else 0)) n =
      moment s c n - moment t d n := by
  classical
  unfold moment
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul]
  rw [← sum_filter, ← sum_filter]
  congr 1 <;> congr 1 <;> ext z <;> simp

/-- Two tables giving equal positive moments have the same coefficients with zero padding. -/
theorem coeff_eq_of_moment_eq (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ n, moment s c (n + 1) = moment t d (n + 1)) (z : ℂ) :
    (if z ∈ s then c z else 0) = (if z ∈ t then d z else 0) := by
  classical
  by_cases hz : z ∈ s ∪ t
  · exact sub_eq_zero.mp <| coeff_eq_zero (by simpa using And.intro hs ht)
      (fun n _ ↦ by rw [moment_sub, h, sub_self]) z hz
  · simp_all

/-- Complete multiplication is tested by the first twice as many positive indices as frequencies. -/
theorem complete_iff (hs : 0 ∉ s) :
    Complete (moment s c) ↔ moment s c 1 = 1 ∧
      ∀ m < 2 * s.card, ∀ n < 2 * s.card,
        moment s c ((m + 1) * (n + 1)) = moment s c (m + 1) * moment s c (n + 1) := by
  classical
  refine ⟨fun ⟨h₁, h⟩ ↦ ⟨h₁, fun m _ n _ ↦ h m n⟩, fun ⟨h₁, h⟩ ↦ ⟨h₁, ?_⟩⟩
  have extend (m : ℕ) (hm : ∀ n < 2 * s.card,
      moment s c ((m + 1) * (n + 1)) = moment s c (m + 1) * moment s c (n + 1)) (n : ℕ) :
      moment s c ((m + 1) * (n + 1)) = moment s c (m + 1) * moment s c (n + 1) := by
    let t := s.image fun z ↦ z ^ (m + 1)
    let d := grouped s c (m + 1)
    let f := fun z ↦ moment s c (m + 1) * c z
    let g := fun z ↦ (if z ∈ t then d z else 0) - (if z ∈ s then f z else 0)
    have key (k : ℕ) : moment (t ∪ s) g k =
        moment s c ((m + 1) * k) - moment s c (m + 1) * moment s c k := by
      rw [show g = _ from rfl, moment_sub, show moment t d k = _ from moment_pow ..]
      congr 1
      simp only [moment, f, mul_sum, mul_assoc]
    have ht : 0 ∉ t := by simpa [t, mem_image, pow_eq_zero_iff'] using hs
    have hcard : (t ∪ s).card ≤ 2 * s.card := calc
      _ ≤ t.card + s.card := card_union_le _ _
      _ ≤ 2 * s.card := by rw [two_mul]; exact Nat.add_le_add_right card_image_le _
    have hg := coeff_eq_zero (s := t ∪ s) (c := g) (by simpa using And.intro ht hs)
      (fun k hk ↦ by rw [key, hm k (hk.trans_le hcard), sub_self])
    apply sub_eq_zero.mp
    rw [← key]
    exact sum_eq_zero fun z hz ↦ by rw [hg z hz, zero_mul]
  intro m n
  apply extend m (fun k hk ↦ ?_) n
  simpa only [Nat.mul_comm (m + 1), mul_comm (moment s c (m + 1))] using
    extend k (h k hk) m

end TDCSG.Continuation.MultiplicativeSpectrum
