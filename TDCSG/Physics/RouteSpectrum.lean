/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RouteSpectrumTurns
public import TDCSG.Physics.RouteSpectrumSlots
public import TDCSG.Physics.RouteSpectrumEquality
public import TDCSG.Physics.RouteSpectrumMajority

/-! # The number of shortest routes needed to realize every spin lift -/

@[expose] public section

namespace TDCSG.Physics.RouteSpectrum

open HingeSpin LiftSpan SpinMask

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ} {R : ℝ}

/-- Two transported columns agree only at the indicated input. Consecutive blocks
on different disks have this property at the label passing through the joint. -/
def Switch (vs : List (ι → ZMod 2)) (i : ι) : Prop :=
  ∃ u ∈ vs, ∃ v ∈ vs, u + v = 1 - Pi.single i 1

private theorem switch_color {vs : List (ι → ZMod 2)} {c : ι → ZMod 2}
    (hc : Compatible vs c) (i : ι) (h : Switch vs i) : c i = ∑ k, c k := by
  obtain ⟨u, hu, v, hv, he⟩ := h
  have hz : ∑ k, (u + v) k * c k = 0 := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hc u hu, hc v hv, add_zero]
  rw [he] at hz
  change ∑ k, (1 - (Pi.single i 1 : ι → ZMod 2) k) * c k = 0 at hz
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, sub_eq_zero] at hz
  rw [hz]
  simp [Pi.single_apply]

/-- For two even orders, switches through every label outside `D` suffice to realize
every even sign pattern constant on `D`, on full spin fibres. -/
theorem switches_suffice (P : Register ι N M R) (hN : Even N) (hM : Even M)
    (w : Word) (D : Finset ι) (hs : ∀ i ∉ D, Switch (columns N M R P.site w) i)
    (S : Finset ι) (he : Even S.card) (hu : D ⊆ S ∨ Disjoint D S) :
    ∃ v, Edited N M v w ∧ P.relativeSign v w S := by
  rw [coloring_iff]
  intro c hc
  have hsum (T : Finset ι) (h : ∀ i ∈ T, i ∉ D) :
      ∑ i ∈ T, c i = (T.card : ZMod 2) * ∑ k, c k := by
    calc
      _ = ∑ _i ∈ T, ∑ k, c k :=
        Finset.sum_congr rfl fun i hi ↦ switch_color hc i (hs i (h i hi))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rcases hu with hu | hu
  · have ho := odd_size P (not_or.mpr ⟨Nat.not_odd_iff_even.mpr hN, Nat.not_odd_iff_even.mpr hM⟩)
    have hodd : Odd Sᶜ.card := by
      rw [Finset.card_compl, Nat.odd_iff]
      rw [Nat.odd_iff] at ho
      have ht := Finset.card_le_univ S
      rw [Nat.even_iff] at he
      omega
    have hone : (Sᶜ.card : ZMod 2) = 1 := by
      have hn : (Sᶜ.card : ZMod 2) ≠ 0 := by
        rwa [ne_eq, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact (by decide +kernel : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hn
    have ht := Finset.sum_add_sum_compl S c
    rw [hsum Sᶜ (fun _ hi hd ↦ Finset.mem_compl.mp hi (hu hd)), hone, one_mul] at ht
    exact add_right_cancel (ht.trans (zero_add _).symm)
  rw [hsum S (fun _ hi ↦ Finset.disjoint_left.mp hu.symm hi),
    (ZMod.natCast_eq_zero_iff _ _).mpr (even_iff_two_dvd.mp he), zero_mul]

end TDCSG.Physics.RouteSpectrum
end
