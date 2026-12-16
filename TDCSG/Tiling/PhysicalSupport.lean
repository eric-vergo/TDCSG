/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.PhysicalSupportGeometry
public import Mathlib.Analysis.Real.Sqrt

/-!
# Repeated parity support in a physical orbit

Addresses and common shifts belong to the same orbit of zero. Tests are
membership of their physical differences in that orbit. The selected shifts
give the support of the encoder. They do not prescribe its amplitudes.
-/

@[expose] public noncomputable section

open TDCSG.Tiling.TripleCode
open scoped Real

namespace TDCSG.Tiling.PhysicalSupport

variable {m n c a : ℕ} {r : ℝ}

/-- The eight selected shifts read the entire repeated parity support.
With at least two copies, the unrestricted set of shifts reads more. -/
structure Realizes (m n c : ℕ) (r : ℝ) (u : Addr c → ℂ) (x : (Fin 3 → Bool) → ℂ) : Prop where
  addresses : Function.Injective u
  shifts : Function.Injective x
  address_mem : ∀ j, u j ∈ orbit m n r r 0
  shift_mem : ∀ p, x p ∈ orbit m n r r 0
  test : ∀ p j, u j - x p ∈ orbit m n r r 0 ↔ p j.1 = true
  support : ∀ y : Addr c → Bool, (∃ i, encode c i y ≠ 0) ↔
    ∃ p, ∀ j, u j - x p ∈ orbit m n r r 0 ↔ y j = true
  extra : 2 ≤ c → ∃ z ∈ orbit m n r r 0, ∃ i j : Addr c,
    i.1 = j.1 ∧ u i - z ∈ orbit m n r r 0 ∧ u j - z ∉ orbit m n r r 0

/-- Every pair of distinct addresses in a bounded orbit gives distinct
readings on some common shift from that orbit. -/
theorem distinguish (hr : 1 ≤ r) {u : Addr c → ℂ} (hi : Function.Injective u)
    (hu : ∀ j, u j ∈ orbit m n r r 0) {i j : Addr c} (hne : i ≠ j) :
    ∃ z ∈ orbit m n r r 0, ¬ (u i - z ∈ orbit m n r r 0 ↔ u j - z ∈ orbit m n r r 0) :=
  separates (fun _ hz ↦ norm_le hr hz) (mem_orbit_self ..) (hu i) (hi.ne hne)

/-- Distinct addresses with the prescribed tests already force injectivity
of the shifts, exact support, and the extra row when there are two copies. -/
theorem Realizes.of_positions (hc : 0 < c) (hr : 1 ≤ r)
    {u : Addr c → ℂ} {x : (Fin 3 → Bool) → ℂ} (hi : Function.Injective u)
    (hu : ∀ j, u j ∈ orbit m n r r 0) (hx : ∀ p, x p ∈ orbit m n r r 0)
    (ht : ∀ p j, u j - x p ∈ orbit m n r r 0 ↔ p j.1 = true) : Realizes m n c r u x := by
  have : NeZero c := ⟨hc.ne'⟩
  refine ⟨hi, ?_, hu, hx, ht, ?_, ?_⟩
  · intro p q he
    funext k
    apply Bool.eq_iff_iff.mpr
    exact (ht p (k, 0)).symm.trans (by rw [he]; exact ht q (k, 0))
  · intro y
    rw [support_encode_iff]
    refine exists_congr fun p ↦ forall_congr' fun j ↦ ?_
    rw [ht, Bool.eq_iff_iff]
    exact iff_comm
  · intro h
    let i : Addr c := (0, ⟨0, hc⟩)
    let j : Addr c := (0, ⟨1, h⟩)
    obtain ⟨z, hz, he⟩ := distinguish hr hi hu
      (i := i) (j := j) (by simp [i, j])
    by_cases hzi : u i - z ∈ orbit m n r r 0
    · exact ⟨z, hz, i, j, rfl, hzi, fun hzj ↦ he (iff_of_true hzi hzj)⟩
    · exact ⟨z, hz, j, i, rfl, by_contra fun hzj ↦ he (iff_of_false hzi hzj), hzi⟩

/-- Sufficient radius for up to a square number of copies per bit,
uniformly for all pairs of orders at least three. -/
theorem exists_realization (hm : 3 ≤ m) (hn : 3 ≤ n) (hc : 0 < c) (ha : c ≤ (a + 1) ^ 2)
    (hr : 520 + 160 * (a : ℝ) ≤ r) :
    ∃ u x, Realizes m n c r u x := by
  obtain ⟨u, x, hi, hu, hx, ht⟩ := positions hm hn ha hr
  exact ⟨u, x, Realizes.of_positions hc (by linarith [Nat.cast_nonneg (α := ℝ) a]) hi hu hx ht⟩

/-- A radius growing as the square root of the copy count suffices. -/
theorem sqrt_copies (hm : 3 ≤ m) (hn : 3 ≤ n) (hc : 0 < c)
    (hr : 520 + 160 * √(c : ℝ) ≤ r) : ∃ u x, Realizes m n c r u x := by
  let a := ⌊√(c : ℝ)⌋₊
  have ha : c ≤ (a + 1) ^ 2 := by
    have h : √(c : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have h' : (c : ℝ) ≤ ((a : ℝ) + 1) ^ 2 := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg c)]
      gcongr
    exact_mod_cast h'
  exact exists_realization hm hn hc ha
    ((add_le_add_right (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg _))
      (by norm_num : (0 : ℝ) ≤ 160)) 520).trans hr)

/-- Nine physical addresses suffice for the three-copy encoder. -/
theorem nine (hm : 3 ≤ m) (hn : 3 ≤ n) (hr : 680 ≤ r) :
    ∃ u x, Realizes m n 3 r u x :=
  exists_realization hm hn (by decide) (a := 1) (by decide) (by norm_num; exact hr)

/-- Some orbit reading has zero amplitude in both columns. -/
theorem Realizes.outside_support {u : Addr c → ℂ} {x : (Fin 3 → Bool) → ℂ}
    (h : Realizes m n c r u x) (hc : 2 ≤ c) :
    ∃ z ∈ orbit m n r r 0, ∃ y : Addr c → Bool,
      (∀ j, u j - z ∈ orbit m n r r 0 ↔ y j = true) ∧ ∀ i, encode c i y = 0 := by
  classical
  obtain ⟨z, hz, i, j, hij, hi, hj⟩ := h.extra hc
  let y (k : Addr c) := decide (u k - z ∈ orbit m n r r 0)
  have hy (k) : u k - z ∈ orbit m n r r 0 ↔ y k = true := by simp [y]
  refine ⟨z, hz, y, hy, fun b ↦ ?_⟩
  by_contra hb
  obtain ⟨p, hp⟩ := (h.support y).mp ⟨b, hb⟩
  have hbit := (h.test p i).mp ((hp i).mpr ((hy i).mp hi))
  rw [hij] at hbit
  exact hj ((hy j).mpr ((hp j).mp ((h.test p j).mpr hbit)))

end TDCSG.Tiling.PhysicalSupport
