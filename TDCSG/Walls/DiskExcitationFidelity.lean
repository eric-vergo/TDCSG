/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DiskExcitation

/-!
# Sharp one-erasure fidelity under independent disk words

A surviving excitation is decoded with a common environment. Only erasure
of the excited register gives the failure flag. This holds for every fixed
tuple of disk permutations, using one decoder independent of that tuple.
-/

@[expose] public noncomputable section

open scoped lp InnerProductSpace
open TDCSG.Supercritical TDCSG.InfiniteErasure.SingleExcitation

namespace TDCSG.InfiniteErasure.DiskExcitation

variable {m n N : ℕ} {r : ℝ}
variable (P : Placement m n r) (g : Fin N → GG m n r r)

/-- Enrich a success tag by the tuple of vacuum images. -/
def liftTag (i : Fin N) : SingleExcitation.Tag N → Tag N
  | .inl k => .inl (k, syndrome P g i)
  | .inr x => .inr (physical P x)

theorem liftTag_injective (i : Fin N) : Function.Injective (liftTag P g i) := by
  rintro (k | x) (l | y) h
  · exact congrArg Sum.inl (congrArg Prod.fst (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (physical_injective P (Sum.inr.inj h))

/-- The common environment vector for successful recovery. -/
def success (i : Fin N) : Ancilla N :=
  relabel _ (liftTag_injective P g i) (SingleExcitation.success i)

/-- The failure vector keeps the vacuum images at each surviving position. -/
def failure (i : Fin N) : Ancilla N := scale N • ket (.inr (syndrome P g i) : Tag N)

theorem success_eq (i : Fin N) : success P g i =
    scale N • ∑ k ∈ Finset.univ.erase i, ket (.inl (k, syndrome P g i) : Tag N) := by
  simp only [success, SingleExcitation.success, map_smul, map_sum, relabel_ket, liftTag]

theorem norm_success_sq (i : Fin N) : ‖success P g i‖ ^ 2 = 1 - 1 / (N : ℝ) := by
  rw [success, LinearIsometry.norm_map, SingleExcitation.norm_success_sq]

theorem norm_failure_sq (i : Fin N) : ‖failure P g i‖ ^ 2 = 1 / (N : ℝ) := by
  rw [failure, norm_smul, mul_pow, scale_sq, ket, lp.norm_single (by simp), norm_one]
  simp

/-- Conditional decoder output in each erased-label branch. The success
branch stores the image of the vacuum at the erased site. -/
theorem decode_error (hN : 0 < N) (i : Fin N) (j : ℕ) (a : ℂ) :
    Decoder.decode (decoder P N) i (columns ((error g).comp (encoder P hN)) j) a =
      (if (g i).val (P.site none) = a then lp.single 2 (some j) (success P g i) else 0) +
      (if (g i).val (P.site (some j)) = a then lp.single 2 none (failure P g i) else 0) := by
  rw [Decoder.decode_apply, columns_error, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    map_smul, map_add, map_sum, map_smul, map_add, map_sum, smul_add]
  congr 1
  · have he : (∑ k ∈ Finset.univ.erase i,
        decoder P N i (Decoder.slice i a (ket (excited P g k j)))) =
        ∑ k ∈ Finset.univ.erase i,
          if (g i).val (P.site none) = a then
            tagged (some j, .inl (k, syndrome P g i)) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      have hki := (Finset.mem_erase.mp hk).1
      have hx : excited P g k j i = (g i).val (P.site none) := by
        simp [excited, permute, physical, spot, Ne.symm hki]
      rw [slice_ket, hx]
      split
      · exact decoder_ket_survives P g i k hki j
      · rw [map_zero]
    rw [he]
    by_cases ha : (g i).val (P.site none) = a
    · simp only [ha, ite_true, success_eq, tagged]
      rw [lp.single_smul]
      congr 1
      exact (map_sum (lp.lsingle (𝕜 := ℂ) (E := fun _ ↦ Ancilla N) 2 (some j))
        (fun k ↦ ket (.inl (k, syndrome P g i) : Tag N)) (Finset.univ.erase i)).symm
    · simp [ha]
  · have hx : excited P g i j i = (g i).val (P.site (some j)) := by
      simp [excited, permute, physical]
    rw [slice_ket, hx]
    split
    · change scale N • decoder P N i (ket (surviving P g i i j)) = _
      rw [decoder_ket_lost, failure, lp.single_smul]
      rfl
    · rw [map_zero, smul_zero]

/-- The environment on success carries no logical information. -/
theorem amplitude_eq (hN : 0 < N) (i : Fin N) (j : ℕ) :
    Decoder.amplitude (decoder P N) (columns ((error g).comp (encoder P hN))) i j =
      lp.single 2 ((g i).val (P.site none)) (success P g i) := by
  apply lp.ext
  funext a
  change Decoder.decode (decoder P N) i (columns ((error g).comp (encoder P hN)) j)
    a (some j) = _
  rw [decode_error]
  by_cases ha : (g i).val (P.site none) = a
  · subst a
    simp
  · by_cases hb : (g i).val (P.site (some j)) = a
    · simp [ha, hb, Ne.symm ha]
    · simp [ha, hb, Ne.symm ha]

/-- Every position and every finite reference attain the sharp probability
under any tuple of disk permutations. -/
theorem projected_eq (hN : 0 < N) (i : Fin N) (p : Reference) :
    ‖Decoder.projected (decoder P N)
      (columns ((error g).comp (encoder P hN))) i p‖ ^ 2 = 1 - 1 / (N : ℝ) := by
  rw [← Decoder.fidelity_eq_norm_projected_sq, funext (amplitude_eq P g hN i),
    fidelity_const, lp.norm_single (by simp), norm_success_sq]

/-- The placement and both isometries are chosen before the disk words, erased
position and reference. All physical input labels lie in the open union. -/
theorem exists_code (h : Admissible m n) (hr : 0 < r) (ht : r < superRadius m n)
    (hN : 0 < N) :
    ∃ P : Placement m n r, (∀ a, P.site a ∈ openUnion r) ∧
      ∀ (g : Fin N → GG m n r r) (i : Fin N) (p : Reference),
        ‖Decoder.projected (decoder P N)
          (columns ((error g).comp (encoder P hN))) i p‖ ^ 2 = 1 - 1 / (N : ℝ) := by
  obtain ⟨P, hp⟩ := exists_placement h hr ht
  exact ⟨P, hp, fun g i p ↦ projected_eq P g hN i p⟩

end TDCSG.InfiniteErasure.DiskExcitation
