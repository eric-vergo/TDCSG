/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PrimeTensorCut
public import Mathlib.Algebra.Field.ZMod

/-!
# A two-site cut in a prime circulant

Every nonzero displacement generates the sites. A smallest nontrivial cut
meets an overlapping translate in one point and loses one point to it.
-/

@[expose] public section

noncomputable section

namespace TDCSG.Physics.PrimeTensor

open Finset Matrix
open scoped ComplexConjugate

variable {n : ℕ}

/-- Circulant in the Fourier Gram convention. -/
def circ (F : ZMod n → ℂ) : Matrix (ZMod n) (ZMod n) ℂ := fun i j => F (i - j)

variable [Fact n.Prime] {F : ZMod n → ℂ} {s t : Finset (ZMod n)}

/-- A rank-one cut precludes a scalar matrix. -/
theorem nonzero_band (h : (cut (circ F) s).rank = 1) : ∃ a, a ≠ 0 ∧ F a ≠ 0 := by
  by_contra! he
  have hz : cut (circ F) s = 0 := by
    ext i j
    exact he (i - j) (sub_ne_zero.mpr (fun e => mem_compl.mp i.property (e ▸ j.property)))
  rw [hz, rank_zero] at h
  contradiction

private theorem escapes {a : ZMod n} (ha : a ≠ 0) (hs : 0 < s.card) (hc : 0 < sᶜ.card) :
    ∃ j ∈ s, j + a ∉ s := by
  obtain ⟨i, hi⟩ := card_pos.mp hs
  obtain ⟨k, hk⟩ := card_pos.mp hc
  by_contra! he
  have all (m : ℕ) : i + m * a ∈ s := by
    induction m with
    | zero => simpa
    | succ m ih => simpa [add_mul, add_assoc] using he _ ih
  apply mem_compl.mp hk
  simpa [div_mul_cancel₀ _ ha] using all ((k - i) / a).val

/-- Every nonempty proper subset sees a nonzero band. -/
theorem cut_pos (hf : ∃ a, a ≠ 0 ∧ F a ≠ 0) (hs : 0 < s.card) (hc : 0 < sᶜ.card) :
    0 < (cut (circ F) s).rank := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨j, hj, hja⟩ := escapes ha hs hc
  exact rank_pos hja hj (by simpa [circ] using hfa)

private theorem translate (a : ZMod n) (hst : ∀ x, x ∈ s ↔ x + a ∈ t) :
    (cut (circ F) s).rank = (cut (circ F) t).rank := by
  let e : ↥(sᶜ : Finset (ZMod n)) ≃ ↥(tᶜ : Finset (ZMod n)) :=
    (Equiv.addRight a).subtypeEquiv (fun x => by simp [hst])
  let f : s ≃ t := (Equiv.addRight a).subtypeEquiv hst
  rw [← rank_submatrix (cut (circ F) t) e f]
  congr 1
  ext i j
  exact congrArg F (add_sub_add_right_eq_sub (i : ZMod n) j a).symm

private theorem inter_one (hs : (cut (circ F) s).rank = 1) (ht : (cut (circ F) t).rank = 1)
    (hi : 0 < (s ∩ t).card) (hu : 0 < (s ∪ t)ᶜ.card) : (cut (circ F) (s ∩ t)).rank = 1 := by
  have hle : (s ∩ t).card ≤ (s ∪ t).card := card_le_card inter_subset_union
  have hi' := cut_pos (nonzero_band hs) hi (by rw [card_compl] at hu ⊢; omega)
  have hp := cut_pos (nonzero_band hs) (show 0 < (s ∪ t).card by omega) hu
  have := cut_submodular (circ F) s t
  omega

/-- A nontrivial rank-one cut of a prime Hermitian circulant forces a two-site
cut at zero. No assumption is needed on the diagonal or on the signs of the eigenvalues. -/
theorem pair_of_cut (hF : ∀ i, F (-i) = conj (F i)) (hs : 2 ≤ s.card) (hc : 2 ≤ sᶜ.card)
    (hr : (cut (circ F) s).rank = 1) : ∃ a, a ≠ 0 ∧ (cut (circ F) {0, a}).rank = 1 := by
  classical
  let P (u : Finset (ZMod n)) := 2 ≤ u.card ∧ 2 ≤ uᶜ.card ∧ (cut (circ F) u).rank = 1
  have hH (i j : ZMod n) : circ F i j = star (circ F j i) := by
    simpa [circ] using hF (j - i)
  obtain ⟨u, hu, hm⟩ := exists_min_image (univ.filter P) card
    ⟨s, mem_filter.mpr ⟨mem_univ _, hs, hc, hr⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := (mem_filter.mp hu).2
  have hmin (v) (hv : P v) : u.card ≤ v.card := hm v (mem_filter.mpr ⟨mem_univ _, hv⟩)
  have hsmall := hmin uᶜ ⟨h₂, by simpa, (cut_compl hH u).trans h₃⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h₁
  let d := y - x
  let v := u.map (Equiv.addRight d).toEmbedding
  have hv (z : ZMod n) : z ∈ u ↔ z + d ∈ v := by
    change z ∈ u ↔ (Equiv.addRight d).toEmbedding z ∈ u.map _
    simp
  have hv' := translate (F := F) d hv
  have he : v.card = u.card := card_map _
  have hi : 0 < (u ∩ v).card :=
    card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, by simpa [d] using (hv x).mp hx⟩⟩
  obtain ⟨z, hz, hz'⟩ := escapes (sub_ne_zero.mpr hxy.symm) (by omega : 0 < u.card)
    (by omega : 0 < uᶜ.card)
  have hd : 0 < (v \ u).card := card_pos.mpr ⟨z + d, mem_sdiff.mpr ⟨(hv z).mp hz, hz'⟩⟩
  have := card_inter_add_card_sdiff v u
  rw [inter_comm] at this
  have := card_inter_add_card_sdiff u v
  have := card_inter_add_card_union u v
  have hd' : 0 < (u ∩ vᶜ).card := by rw [← sdiff_eq_inter_compl]; omega
  have he' : (u ∩ v).card + (u ∩ vᶜ).card = u.card := by
    rw [← sdiff_eq_inter_compl, card_inter_add_card_sdiff]
  have hvr := hv'.symm.trans h₃
  have hvc := (cut_compl hH v).trans hvr
  have hi₁ := inter_one h₃ hvr hi (by rw [card_compl] at hsmall ⊢; omega)
  have hi₂ := inter_one h₃ hvc hd' (by
    have := card_inter_add_card_union u vᶜ
    rw [card_compl] at this ⊢
    have := card_le_univ v
    omega)
  have small (w : Finset (ZMod n)) (hw : w.card < u.card)
      (hrw : (cut (circ F) w).rank = 1) : w.card ≤ 1 := by
    by_contra! h
    exact hw.not_ge (hmin w ⟨h, by rw [card_compl] at h₂ ⊢; omega, hrw⟩)
  have := small _ (by omega) hi₁
  have := small _ (by omega) hi₂
  obtain ⟨a, b, hab, hu'⟩ := card_eq_two.mp (show u.card = 2 by omega)
  refine ⟨b - a, sub_ne_zero.mpr hab.symm, (translate a ?_).trans h₃⟩
  intro z
  simp [hu', eq_sub_iff_add_eq]

end TDCSG.Physics.PrimeTensor
