/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.PhaseDistanceTransfer

/-!
# Equality at the base-512 sample distance
-/

@[expose] public section

open Polynomial Finset

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
namespace PhaseDistance

noncomputable section

private def numerator (p : ℂ[X]) (t : ℕ) : ℂ :=
  ∑ n ∈ range 9, p.coeff n * node 512 n ^ t

private theorem numerator_zero_iff {p : ℂ[X]} (hp : Valid 8 p) (t : ℕ) :
    numerator p t = 0 ↔ sample 512 p t = 0 := by
  have hlog : (↑(Real.log 512) : ℂ) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using log_ne_zero (by decide : 2 ≤ 512)
  rw [sample_at_cap hp, div_eq_zero_iff, or_iff_left hlog]
  rfl

private theorem node_two_power (v t : ℕ) :
    node 512 (2 ^ v) ^ t = root 2 9 t ^ v := by
  have hv : node 512 (2 ^ v) = node 512 2 ^ v := term_pow 2 v (mode 512 1)
  have ht : node 512 2 ^ t = root 2 9 t := by
    simpa only [node, root, zero_add, show term 2 (mode 512 0) = 1 by simp [term, mode],
      one_mul, show (2 ^ 9 : ℕ) = 512 by decide] using (term_mode_add 512 2 0 t).symm
  rw [hv, ← pow_mul, Nat.mul_comm v, pow_mul, ht]

private theorem numerator_sub (p : ℂ[X]) (hp : p.coeff 0 = 0) {t u : ℕ}
    (h : t % 9 = u % 9) :
    numerator p t - numerator p u =
      ∑ j : Fin 4, (frequency j ^ t - frequency j ^ u) * p.coeff (oddIndices j) := by
  have hr : root 2 9 t = root 2 9 u := by
    rw [← root_mod (by decide) (by decide) t, ← root_mod (by decide) (by decide) u, h]
  have h1 : node 512 1 ^ t = node 512 1 ^ u := by simp [node, term]
  have h2 : node 512 2 ^ t = node 512 2 ^ u := by
    simpa only [pow_one] using
      (node_two_power 1 t).trans ((congrArg (· ^ (1 : ℕ)) hr).trans (node_two_power 1 u).symm)
  have h4 : node 512 4 ^ t = node 512 4 ^ u :=
    (node_two_power 2 t).trans ((congrArg (· ^ (2 : ℕ)) hr).trans (node_two_power 2 u).symm)
  have h8 : node 512 8 ^ t = node 512 8 ^ u :=
    (node_two_power 3 t).trans ((congrArg (· ^ (3 : ℕ)) hr).trans (node_two_power 3 u).symm)
  simp only [numerator, sum_range_succ, range_zero, sum_empty, zero_add, hp, zero_mul,
    h1, h2, h4, h8, Fin.sum_univ_four, frequency, oddIndices,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem coeffs_zero_of_four {p : ℂ[X]} (hp : Valid 8 p)
    {a b c d : Fin 36} (hab : a < b) (hbc : b < c) (hcd : c < d) (h : GoodEdges a b c d)
    (hz : ∀ i : Fin 4, sample 512 p (pairTimes (![a, b, c, d] i)).1.val = 0 ∧
      sample 512 p (pairTimes (![a, b, c, d] i)).2.val = 0) :
    ∀ j, p.coeff (oddIndices j) = 0 := by
  let A := exactMatrix ![a, b, c, d]
  let c' : Fin 4 → ℂ := fun j ↦ p.coeff (oddIndices j)
  have hA : A.det ≠ 0 := by
    intro hz'
    have hd := exact_determinant_bound hab hbc hcd h
    change 1 / 2000 < ‖A.det‖ at hd
    rw [hz', norm_zero] at hd
    norm_num at hd
  have hmul : A.mulVec c' = 0 := by
    funext i
    let e := (![a, b, c, d] : Fin 4 → Fin 36) i
    let t := (pairTimes e).2.val
    let u := (pairTimes e).1.val
    have hm : t % 9 = u % 9 := (pairTimes_mod e).2.trans (pairTimes_mod e).1.symm
    change (∑ j, (frequency j ^ t - frequency j ^ u) * p.coeff (oddIndices j)) = 0
    rw [← numerator_sub p hp.1 hm, (numerator_zero_iff hp _).mpr (hz i).2,
      (numerator_zero_iff hp _).mpr (hz i).1, sub_zero]
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))
  exact fun j ↦ congrFun (hinj (hmul.trans (Matrix.mulVec_zero _).symm)) j

/-- Near agreement with zero on the endpoints of four certified pairs bounds
the four nonperiodic coefficients in the original sample units. -/
theorem nonperiodic_coeff_bound {p : ℂ[X]} (hp : Valid 8 p)
    {a b c d : Fin 36} (hab : a < b) (hbc : b < c) (hcd : c < d) (h : GoodEdges a b c d)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : ∀ i : Fin 4, ‖sample 512 p (pairTimes (![a, b, c, d] i)).1.val‖ ≤ δ ∧
      ‖sample 512 p (pairTimes (![a, b, c, d] i)).2.val‖ ≤ δ) (j : Fin 4) :
    ‖p.coeff (oddIndices j)‖ ≤ 768000 * Real.log 512 * δ := by
  let A := exactMatrix ![a, b, c, d]
  let v : Fin 4 → ℂ := fun k ↦ p.coeff (oddIndices k)
  have hl : 0 ≤ Real.log 512 := Real.log_nonneg (by norm_num)
  have hlog : (↑(Real.log 512) : ℂ) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using log_ne_zero (by decide : 2 ≤ 512)
  have hscale (t : ℕ) : numerator p t = sample 512 p t * Real.log 512 := by
    rw [sample_at_cap hp, div_mul_cancel₀ _ hlog]
    rfl
  have hv (i : Fin 4) : ‖A.mulVec v i‖ ≤ 2 * Real.log 512 * δ := by
    let e := (![a, b, c, d] : Fin 4 → Fin 36) i
    let t := (pairTimes e).2.val
    let u := (pairTimes e).1.val
    have hm : t % 9 = u % 9 := (pairTimes_mod e).2.trans (pairTimes_mod e).1.symm
    change ‖∑ k, (frequency k ^ t - frequency k ^ u) * p.coeff (oddIndices k)‖ ≤ _
    rw [← numerator_sub p hp.1 hm, hscale t, hscale u, ← sub_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
    have hb := (norm_sub_le (sample 512 p t) (sample 512 p u)).trans
      (add_le_add (hsmall i).2 (hsmall i).1)
    exact (mul_le_mul_of_nonneg_right hb hl).trans (by ring_nf; exact le_rfl)
  calc
    _ ≤ 384000 * (2 * Real.log 512 * δ) :=
      exactMatrix_coeff_bound hab hbc hcd h v (by positivity) hv j
    _ = 768000 * Real.log 512 * δ := by ring

private theorem mapped_sub_valid {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q) :
    Valid 8 (mapped (p - q)) := by
  refine ⟨by simp [hp.1, hq.1], ?_⟩
  exact natDegree_map_le.trans ((natDegree_sub_le _ _).trans (max_le hp.2 hq.2))

/-- Any ten survivors meeting both phase classes determine the valid polynomial. -/
theorem recover_of_ten_mixed {S : Finset ℕ} (hS : S ⊆ times) (hc : 10 ≤ S.card)
    (h₁ : ∃ t ∈ S, t % 3 = 1) (h₂ : ∃ t ∈ S, t % 3 = 2)
    {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q)
    (hagree : ∀ t ∈ S, sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ)) :
    p = q := by
  classical
  have hrecover (s : ℕ) (hs : s ∈ starts)
      (hrow : ∀ j : Fin 4, sample 512 (mapped p) (s + 9 * (j : ℕ)) =
        sample 512 (mapped q) (s + 9 * (j : ℕ))) : p = q := by
    obtain ⟨t, ht, hm⟩ : ∃ t ∈ S, t % 3 ≠ s % 3 := by
      by_cases he : s % 3 = 1
      · obtain ⟨t, ht, ht₂⟩ := h₂
        exact ⟨t, ht, by rw [ht₂, he]; decide⟩
      · obtain ⟨t, ht, ht₁⟩ := h₁
        exact ⟨t, ht, fun h ↦ he (h.symm.trans ht₁)⟩
    exact (totals_at_cap_iff hp hq).mp
      (recover_of_row_and_opposite_sample hp hq hs hm hrow (hagree t ht))
  let T : Finset (Fin 36) := univ.filter fun t ↦ t.val ∈ S
  have hTS : T.image Fin.val = S := by
    ext t
    simp only [mem_image, mem_filter, mem_univ, true_and, T]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro ht
      have hl := mem_range.mp (mem_filter.mp (hS ht)).1
      exact ⟨⟨t, hl⟩, ht, rfl⟩
  have htcard : 10 ≤ T.card := by
    rw [← hTS] at hc
    exact hc.trans card_image_le
  have hvalid (t : Fin 36) (ht : t ∈ T) : t.val ∈ times := hS (mem_filter.mp ht).2
  have hz (t : Fin 36) (ht : t ∈ T) : sample 512 (mapped (p - q)) t.val = 0 :=
    (difference_eq_zero_iff p q _).mpr (hagree _ (mem_filter.mp ht).2)
  by_cases hrow : ∃ s ∈ starts, ∀ k : Fin 4, ∃ v ∈ T, v.val = s + 9 * k.val
  · obtain ⟨s, hs, hwhole⟩ := hrow
    apply hrecover s hs
    intro j
    obtain ⟨v, hv, he⟩ := hwhole j
    have hag := hagree _ (mem_filter.mp hv).2
    rw [he] at hag
    exact_mod_cast hag
  push Not at hrow
  have hnr (s) (hs : s ∈ starts) : ¬ ∀ k : Fin 4, ∃ v ∈ T, v.val = s + 9 * k.val := by
    intro hw
    obtain ⟨k, hk⟩ := hrow s hs
    obtain ⟨v, hv, he⟩ := hw k
    exact hk v hv he
  obtain ⟨a, b, c, d, hab, hbc, hcd, hgood, hmem⟩ := exists_four_good_edges hvalid htcard hnr
  have hv := mapped_sub_valid hp hq
  have hcoeff := coeffs_zero_of_four hv hab hbc hcd hgood
    (fun i ↦ ⟨hz _ (hmem i).1, hz _ (hmem i).2⟩)
  obtain ⟨t, ht, _⟩ := h₁
  let s := t % 9
  have hs : s ∈ starts := by
    have ht' := hS ht
    have hlen := mem_range.mp (mem_filter.mp ht').1
    exact (by decide : ∀ v : Fin 36, v.val ∈ times → v.val % 9 ∈ starts) ⟨t, hlen⟩ ht'
  apply hrecover s hs
  intro j
  apply (difference_eq_zero_iff p q _).mp
  apply (numerator_zero_iff hv _).mp
  have hm : (s + 9 * (j : ℕ)) % 9 = t % 9 := by dsimp [s]; omega
  have hsub := numerator_sub (mapped (p - q)) hv.1 hm
  have hzero := (numerator_zero_iff hv t).mpr ((difference_eq_zero_iff p q t).mpr (hagree t ht))
  simpa only [hcoeff, hzero, mul_zero, sum_const_zero, sub_zero] using hsub

/-- The twelve mode positions in the residue class of `s` modulo three. -/
def phaseClass (s : ℕ) : Finset ℕ := times.filter fun t ↦ t % 3 = s % 3

private theorem row_in_class {s : ℕ} (hs : s ∈ ({1, 2} : Finset ℕ)) (j : Fin 4) :
    s + 9 * j.val ∈ phaseClass s :=
  (by decide : ∀ s ∈ ({1, 2} : Finset ℕ), ∀ j : Fin 4, s + 9 * j.val ∈ phaseClass s) s hs j

private theorem class_card {s : ℕ} (hs : s ∈ ({1, 2} : Finset ℕ)) :
    (phaseClass s).card = 12 :=
  (by decide : ∀ s ∈ ({1, 2} : Finset ℕ), (phaseClass s).card = 12) s hs

private theorem eq_class_or_mixed {S : Finset ℕ} (hS : S ⊆ times) (hc : S.card = 12) :
    (∃ s ∈ ({1, 2} : Finset ℕ), S = phaseClass s) ∨
      (∃ t ∈ S, t % 3 = 1) ∧ (∃ t ∈ S, t % 3 = 2) := by
  by_cases h₁ : ∃ t ∈ S, t % 3 = 1
  · by_cases h₂ : ∃ t ∈ S, t % 3 = 2
    · exact Or.inr ⟨h₁, h₂⟩
    · have hs : 1 ∈ ({1, 2} : Finset ℕ) := by decide
      apply Or.inl
      refine ⟨1, hs, eq_of_subset_of_card_le ?_ (by rw [hc, class_card hs])⟩
      intro t ht
      have hm := (mem_filter.mp (hS ht)).2
      have hn : t % 3 ≠ 2 := fun h ↦ h₂ ⟨t, ht, h⟩
      exact mem_filter.mpr ⟨hS ht, by omega⟩
  · have hs : 2 ∈ ({1, 2} : Finset ℕ) := by decide
    apply Or.inl
    refine ⟨2, hs, eq_of_subset_of_card_le ?_ (by rw [hc, class_card hs])⟩
    intro t ht
    have hm := (mem_filter.mp (hS ht)).2
    have hn : t % 3 ≠ 1 := fun h ↦ h₁ ⟨t, ht, h⟩
    exact mem_filter.mpr ⟨hS ht, by omega⟩

/-- Among twelve-survivor sets, exactly the two phase classes admit a collision. -/
theorem twelve_survivors_ambiguous_iff {S : Finset ℕ} (hS : S ⊆ times) (hc : S.card = 12) :
    (∃ p q : E[X], Valid 8 p ∧ Valid 8 q ∧
      totals 512 (mapped p) ≠ totals 512 (mapped q) ∧
      ∀ t ∈ S, sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ)) ↔
      ∃ s ∈ ({1, 2} : Finset ℕ), S = phaseClass s := by
  constructor
  · rintro ⟨p, q, hp, hq, hne, hagree⟩
    rcases eq_class_or_mixed hS hc with hclass | ⟨h₁, h₂⟩
    · exact hclass
    · exact (hne ((totals_at_cap_iff hp hq).mpr
        (recover_of_ten_mixed hS (by omega) h₁ h₂ hp hq hagree))).elim
  · rintro ⟨s, hs, rfl⟩
    have hs' : s ∈ starts := (by decide : ({1, 2} : Finset ℕ) ⊆ starts) hs
    have hp := valid_pencil (1 : E) s
    have hq : Valid 8 (0 : E[X]) := by simp [Valid]
    refine ⟨C 1 * pencil s, 0, hp, hq, ?_, ?_⟩
    · rw [ne_eq, totals_at_cap_iff hp hq]
      intro he
      have hd := pencil_distance hs' (by simp : (1 : E) ≠ 0)
      rw [he] at hd
      simp [sampleDistance] at hd
    · intro t ht
      have hz := (pencil_zero_iff (by simp : (1 : E) ≠ 0)).mpr (mem_filter.mp ht).2
      simpa [sample] using hz

/-- Nonzero scalar multiples of the two phase pencils exhaust minimum-distance differences. -/
theorem sample_distance_eq_twelve_iff {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q) :
    sampleDistance p q = 12 ↔
      ∃ s ∈ ({1, 2} : Finset ℕ), ∃ c : E, c ≠ 0 ∧ p - q = C c * pencil s := by
  classical
  constructor
  · intro hd
    have hne : p ≠ q := by
      rintro rfl
      simp [sampleDistance] at hd
    let S := times.filter fun t : ℕ ↦ sample 512 (mapped p) t = sample 512 (mapped q) t
    have hc : S.card = 12 := by
      have he := card_filter_add_card_filter_not
        (s := times) (fun t : ℕ ↦ sample 512 (mapped p) t = sample 512 (mapped q) t)
      change S.card + sampleDistance p q = times.card at he
      rw [hd, show times.card = 24 by decide] at he
      omega
    have hagree (t) (ht : t ∈ S) :
        sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ) := (mem_filter.mp ht).2
    obtain ⟨s, hs, he⟩ := (twelve_survivors_ambiguous_iff (filter_subset _ _) hc).mp
      ⟨p, q, hp, hq, (totals_at_cap_iff hp hq).not.mpr hne, hagree⟩
    have hs' : s ∈ starts := (by decide : ({1, 2} : Finset ℕ) ⊆ starts) hs
    obtain ⟨c, hpoly, _⟩ := whole_row_dichotomy hp hq hs' (fun j ↦ by
      have hm := row_in_class hs j
      rw [← he] at hm
      exact_mod_cast hagree _ hm)
    refine ⟨s, hs, c, ?_, hpoly⟩
    intro hz
    exact hne (sub_eq_zero.mp (by simpa [hz] using hpoly))
  · rintro ⟨s, hs, c, hne, hpoly⟩
    have hs' : s ∈ starts := (by decide : ({1, 2} : Finset ℕ) ⊆ starts) hs
    have hrow (j : Fin 4) : sample 512 (mapped p) (s + 9 * (j : ℕ)) =
        sample 512 (mapped q) (s + 9 * (j : ℕ)) := by
      apply (difference_eq_zero_iff p q _).mp
      rw [hpoly, pencil_zero_iff hne]
      exact (mem_filter.mp (row_in_class hs j)).2
    obtain ⟨a, ha, hd⟩ := whole_row_dichotomy hp hq hs' hrow
    have ha' : a ≠ 0 := by
      intro hz
      have he := hpoly.symm.trans ha
      have hd := pencil_distance hs' hne
      rw [hz, map_zero, zero_mul] at he
      rw [he] at hd
      simp [sampleDistance] at hd
    simpa [ha'] using hd

/-- A mixed ten-survivor pattern can fail over the full complex coefficient field. -/
theorem ten_mixed_complex_collision :
    ∃ S ⊆ times, S.card = 10 ∧ (∃ t ∈ S, t % 3 = 1) ∧ (∃ t ∈ S, t % 3 = 2) ∧
      ∃ p : ℂ[X], Valid 8 p ∧ p ≠ 0 ∧ ∀ t ∈ S, sample 512 p (t : ℤ) = 0 := by
  let S : Finset ℕ := {1, 10, 19, 28, 2, 11, 20, 29, 4, 13}
  let x := root 2 9 1
  let y := root 2 9 2
  let z' := root 2 9 4
  let p : ℂ[X] := X ^ 8 - C (x + y + z') * X ^ 4 +
    C (x * y + x * z' + y * z') * X ^ 2 - C (x * y * z') * X
  have hp : Valid 8 p := by
    constructor
    · simp [p, coeff_X_pow, coeff_X]
    · dsimp only [p]
      compute_degree
  have hne : p ≠ 0 := by
    intro h
    have h8 := congrArg (fun f : ℂ[X] ↦ f.coeff 8) h
    simp only [p, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_zero] at h8
    norm_num at h8
  refine ⟨S, by decide, by decide, ⟨1, by decide, by decide⟩,
    ⟨2, by decide, by decide⟩, p, hp, hne, ?_⟩
  intro t ht
  apply (numerator_zero_iff hp t).mp
  have h1 : node 512 1 ^ t = 1 := by simp [node, term]
  have h2 : node 512 2 ^ t = root 2 9 t := by simpa using node_two_power 1 t
  have h4 : node 512 4 ^ t = root 2 9 t ^ 2 := node_two_power 2 t
  have h8 : node 512 8 ^ t = root 2 9 t ^ 3 := node_two_power 3 t
  have hval : numerator p t = (root 2 9 t - x) * (root 2 9 t - y) * (root 2 9 t - z') := by
    simp only [numerator, sum_range_succ, range_zero, sum_empty, zero_add, p,
      coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, h1, h2, h4, h8]
    norm_num
    ring
  have hs : ∀ t ∈ S, t % 9 = 1 ∨ t % 9 = 2 ∨ t % 9 = 4 := by decide
  rw [hval, ← root_mod (by decide) (by decide) t]
  rcases hs t ht with hm | hm | hm
  · simp [hm, x]
  · simp [hm, y]
  · simp [hm, z']

end

end PhaseDistance
end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
