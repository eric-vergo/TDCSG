/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SparsePower
public import TDCSG.Walls.SparsePowerLower

/-!
# Least natural powers for sparse integer taps

At fixed coefficients, the highest multiplicity on the unit circle
determines the answer. Uniformly in the coefficients, the number of
prescribed slots determines it.
-/

open Polynomial

namespace TDCSG.Walls.SparsePower

variable {P : ℂ[X]} {m : ℕ}

/-- The unit circle divisibility test also handles power zero and the zero mask. -/
public theorem fixed_iff :
    (∃ K : ℝ, 0 < K ∧ Estimate m K P) ↔ ∀ z : ℂ, ‖z‖ = 1 → ¬ (X - C z) ^ m ∣ P := by
  constructor
  · rintro ⟨K, hK, he⟩ z hz hd
    obtain ⟨c, ε, _, hs, hm, hr, h⟩ := unit_counterexample hz one_ne_zero hd le_rfl hK
    exact h.not_ge (by simpa only [one_pow, mul_one] using he 1 one_ne_zero c 1 ε hs hm hr 0)
  · intro h
    have hm : 0 < m := Nat.pos_of_ne_zero fun e ↦ h 1 norm_one (by simp [e])
    exact fixed_upper hm h

/-- For a nonzero mask the least power is one plus the largest unit circle
root multiplicity, counting nonroots with multiplicity zero. -/
public theorem fixed_isLeast (hP : P ≠ 0) :
    IsLeast {m : ℕ | ∃ K : ℝ, 0 < K ∧ Estimate m K P}
      ((⨆ z : {z : ℂ // ‖z‖ = 1}, P.rootMultiplicity z.val) + 1) := by
  let f (z : {z : ℂ // ‖z‖ = 1}) := P.rootMultiplicity z.val
  have hb : BddAbove (Set.range f) := by
    refine ⟨P.support.card, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hz : z.val ≠ 0 := norm_ne_zero_iff.mp (z.property.trans_ne one_ne_zero)
    exact (lt_of_not_ge fun h ↦ no_power hP (Finset.Subset.refl _) hz
      ((le_rootMultiplicity_iff hP).mp h)).le
  refine ⟨fixed_iff.mpr ?_, ?_⟩
  · intro z hz hd
    exact (Nat.lt_succ_of_le (le_ciSup hb ⟨z, hz⟩)).not_ge ((le_rootMultiplicity_iff hP).mpr hd)
  · intro m hm
    have h (z : {z : ℂ // ‖z‖ = 1}) : f z < m :=
      lt_of_not_ge fun e ↦ fixed_iff.mp hm z.val z.property ((le_rootMultiplicity_iff hP).mp e)
    have : Nonempty {z : ℂ // ‖z‖ = 1} := ⟨⟨1, norm_one⟩⟩
    have hle : iSup f ≤ m - 1 := ciSup_le fun z ↦ Nat.le_sub_one_of_lt (h z)
    change iSup f + 1 ≤ m
    have := h ⟨1, norm_one⟩
    omega

/-- On a single affine copy, at any one designated node, the number of
slots is the least natural exponent uniform in the weights. -/
public theorem isLeast {s : Finset ℕ} {b : ℕ} (hb : b ∈ s) {a d : ℂ} (hd : d ≠ 0) :
    IsLeast {p : ℕ | ∃ K : ℝ, 0 < K ∧ MaskPower.Control
      (s.image fun j : ℕ ↦ a + j * d) (a + b * d) p K} s.card := by
  obtain ⟨K, hK, h⟩ := bound s
  refine ⟨⟨K, hK, h b hb a d hd⟩, ?_⟩
  rintro p ⟨L, hL, he⟩
  exact le_of_not_gt fun hp ↦ lower_affine hb hd hp hL he

/-- The same power is optimal when one constant has to work at all
designated nodes and on all nondegenerate affine copies at once. -/
public theorem uniform_isLeast (s : Finset ℕ) :
    IsLeast {p : ℕ | ∃ K : ℝ, 0 < K ∧ ∀ b ∈ s, ∀ a d : ℂ, d ≠ 0 →
      MaskPower.Control (s.image fun j : ℕ ↦ a + j * d) (a + b * d) p K} s.card := by
  refine ⟨bound s, ?_⟩
  rintro p ⟨K, hK, h⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simp
  exact (isLeast (a := 0) hb one_ne_zero).2 ⟨K, hK, h b hb 0 1 one_ne_zero⟩

end TDCSG.Walls.SparsePower
