/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.TupleTorus
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Angular curves in a closed forward orbit

Rational linear algebra gives a continuous displacement that rotates one
coordinate while preserving any chosen set of coordinates whose turns,
together with one, do not span the moving turn over the rationals.
-/

public section

open Set UnitAddTorus

namespace TDCSG.Smoothing

variable {ι : Type*}

/-- An angular direction can move a coordinate while fixing selected
coordinates if their turns and one do not rationally span its turn. -/
theorem exists_direction_of_notMem_turn_span [Fintype ι] (a : ι → ℝ) (S : Set ι) (i : ι)
    (hi : a i ∉ Submodule.span ℚ (insert 1 (a '' S))) :
    ∃ v : ι → ℝ, v i = 1 ∧ (∀ j ∈ S, v j = 0) ∧
      ∀ k : ι → ℤ, (∃ m : ℤ, ∑ j, (k j : ℝ) * a j = m) → ∑ j, (k j : ℝ) * v j = 0 := by
  let L := Submodule.span ℚ (insert 1 (a '' S))
  have hq : L.mkQ (a i) ≠ 0 := by
    rwa [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hq
  let p := φ.comp L.mkQ
  have hp {x : ℝ} (hx : x ∈ L) : p x = 0 := by
    change φ (L.mkQ x) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx, map_zero]
  refine ⟨fun j ↦ (p (a j) : ℝ), ?_, ?_, ?_⟩
  · change (φ (L.mkQ (a i)) : ℝ) = 1
    rw [hφ, Rat.cast_one]
  · intro j hj
    change (p (a j) : ℝ) = 0
    rw [hp (Submodule.subset_span (mem_insert_of_mem _ (mem_image_of_mem a hj))), Rat.cast_zero]
  · intro k hk
    obtain ⟨m, hm⟩ := hk
    have hone : (1 : ℝ) ∈ L := Submodule.subset_span (mem_insert _ _)
    have hmL : (m : ℝ) ∈ L := by simpa [Rat.smul_def] using L.smul_mem (m : ℚ) hone
    have he := congrArg p hm
    simp only [← zsmul_eq_mul, map_sum, map_zsmul, hp hmL] at he
    simp only [zsmul_eq_mul] at he
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] using
      congrArg ((↑) : ℚ → ℝ) he

/-- A repeated twist admits a continuous curve of endpoints in its orbit
closure with all angles at coordinate `i` and with the coordinates in `S`
fixed. The rational span condition concerns the turns at the original tuple. -/
theorem exists_twist_orbit_curve_of_notMem_turn_span [Finite ι] (c : ℂ) (f : ℝ → ℝ)
    (z : ι → ℂ) (S : Set ι) (i : ι)
    (hi : f ‖z i - c‖ ∉ Submodule.span ℚ (insert 1 ((fun j ↦ f ‖z j - c‖) '' S))) :
    ∃ w : ℝ → ι → ℂ, Continuous w ∧ w 0 = z ∧
      (∀ s, w s ∈ closure (range (fun (n : ℕ) j ↦ (twist c f)^[n] (z j)))) ∧
      (∀ s, w s i = c + phase s * (z i - c)) ∧ (∀ s j, j ∈ S → w s j = z j) := by
  let := Fintype.ofFinite ι
  let a : ι → ℝ := fun j ↦ f ‖z j - c‖
  obtain ⟨v, hvi, hvS, hv⟩ := exists_direction_of_notMem_turn_span a S i hi
  refine ⟨fun s j ↦ c + phase (s * v j) * (z j - c), ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_pi fun j ↦ continuous_const.add
      ((continuous_phase.comp (continuous_id.mul continuous_const)).mul continuous_const)
  · ext j
    simp
  · intro s
    rw [closure_range_iterate_twist]
    refine ⟨fun j ↦ ((s * v j : ℝ) : AddCircle (1 : ℝ)), ?_, ?_⟩
    · intro k hk
      exact (mem_closure_range_nsmul_iff _ _).mp
        (smul_coe_real_mem_closure_range_nsmul a v hv s) k
        ((mFourier_coe_real_eq_one_iff k a).mpr hk)
    · funext j
      simp [rotation, AddCircle.toCircle_apply_mk, phase]
  · intro s
    simp only [hvi, mul_one]
  · intro s j hj
    simp only [hvS j hj, mul_zero, phase_zero, one_mul, add_sub_cancel]

/-- Any irrational turn gives a continuously lifted angular displacement
in that coordinate inside the forward closure of a single twist. -/
theorem exists_twist_orbit_curve_of_irrational_turn [Finite ι] (c : ℂ) (f : ℝ → ℝ)
    (z : ι → ℂ) (i : ι) (hi : Irrational (f ‖z i - c‖)) :
    ∃ w : ℝ → ι → ℂ, Continuous w ∧ w 0 = z ∧
      (∀ s, w s ∈ closure (range (fun (n : ℕ) j ↦ (twist c f)^[n] (z j)))) ∧
      (∀ s, w s i = c + phase s * (z i - c)) := by
  have hspan :
      f ‖z i - c‖ ∉ Submodule.span ℚ (insert 1 ((fun j ↦ f ‖z j - c‖) '' (∅ : Set ι))) := by
    simp only [image_empty, insert_empty_eq]
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
    exact hi ⟨q, by simpa [Rat.smul_def] using hq⟩
  obtain ⟨w, hw, hw₀, hmem, hi', _⟩ := exists_twist_orbit_curve_of_notMem_turn_span c f z ∅ i hspan
  exact ⟨w, hw, hw₀, hmem, hi'⟩

/-- The inverse simultaneous twist can be approximated with forward powers
of the same letter. The rates may be rational or resonant. -/
theorem twist_neg_mem_closure_range_iterate_twist [Finite ι] (c : ℂ) (f : ℝ → ℝ)
    (z : ι → ℂ) :
    (fun i ↦ twist c (-f) (z i)) ∈ closure (range (fun (n : ℕ) i ↦ (twist c f)^[n] (z i))) := by
  let := Fintype.ofFinite ι
  let a : ι → ℝ := fun i ↦ f ‖z i - c‖
  rw [closure_range_iterate_twist]
  refine ⟨fun i ↦ ((-a i : ℝ) : AddCircle (1 : ℝ)), ?_, ?_⟩
  · intro k hk
    apply (mFourier_coe_real_eq_one_iff k (-a)).mpr
    obtain ⟨m, hm⟩ := hk
    refine ⟨-m, ?_⟩
    simpa only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, Int.cast_neg] using
      congrArg Neg.neg hm
  · funext i
    change rotation c (AddCircle.toCircle ((-a i : ℝ) : AddCircle (1 : ℝ))) (z i) =
      twist c (-f) (z i)
    rw [rotation, twist, Pi.neg_apply, AddCircle.toCircle_apply_mk, div_one, phase]

/-- On finite tuples, any closed set preserved by the simultaneous twist
is also preserved by its inverse. -/
theorem mapsTo_twist_neg_of_isClosed [Finite ι] (c : ℂ) (f : ℝ → ℝ) {K : Set (ι → ℂ)}
    (hK : IsClosed K) (hF : MapsTo (fun z i ↦ twist c f (z i)) K K) :
    MapsTo (fun z i ↦ twist c (-f) (z i)) K K := by
  intro z hz
  refine closure_minimal (range_subset_iff.mpr fun n ↦ ?_) hK
    (twist_neg_mem_closure_range_iterate_twist c f z)
  induction n with
  | zero => exact hz
  | succ n ih => simpa only [Function.iterate_succ_apply'] using hF ih

end TDCSG.Smoothing
