/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.SampleDistance
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrices for seven single-sample agreements at base 512
-/

@[expose] public section

namespace TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512

/-- The four indices whose stride-three frequencies are not third roots of unity. -/
def oddIndices : Fin 4 → ℕ := ![3, 5, 6, 7]

/-- The surviving frequencies after subtracting two readings in the same stride-nine row. -/
noncomputable def oddNodes (i : Fin 4) : ℂ := node 512 (oddIndices i) ^ 3

/-- The members of a zero pattern from one stride-nine row. -/
def patternRow (S : Finset (Fin 12)) (t : Fin 12) : Finset (Fin 12) :=
  S.filter fun (k : Fin 12) ↦ (k : ℕ) % 3 = (t : ℕ) % 3

/-- In each occupied row, use the earliest zero sample for subtraction. -/
def anchor (S : Finset (Fin 12)) (t : Fin 12) : Fin 12 :=
  if h : (patternRow S t).Nonempty then (patternRow S t).min' h else 0

/-- The samples left after choosing the three anchors. -/
def differences (S : Finset (Fin 12)) : Finset (Fin 12) :=
  S.filter fun t ↦ t ≠ anchor S t

/-- Seven zeros distributed so that no stride-nine row vanishes in full. -/
def SevenPattern (S : Finset (Fin 12)) : Prop :=
  S.card = 7 ∧ ∀ t : Fin 12, (patternRow S t).card ≤ 3

/-- The matrix of the four within-row subtractions. -/
noncomputable def differenceMatrix (S : Finset (Fin 12)) (h : (differences S).card = 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j ↦
    let t := (differences S).orderEmbOfFin h i
    oddNodes j ^ (t : ℕ) - oddNodes j ^ (anchor S t : ℕ)

/-- The finite determinant test for the specified nodes. -/
def DifferenceCertificate : Prop :=
  ∀ (S : Finset (Fin 12)), SevenPattern S → ∀ h : (differences S).card = 4,
    (differenceMatrix S h).det ≠ 0

instance (S : Finset (Fin 12)) : Decidable (SevenPattern S) :=
  inferInstanceAs (Decidable (S.card = 7 ∧ ∀ t : Fin 12, (patternRow S t).card ≤ 3))

private theorem anchor_in_row {S : Finset (Fin 12)} {t : Fin 12} (ht : t ∈ S) :
    anchor S t ∈ patternRow S t := by
  have h : (patternRow S t).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
  rw [anchor, dite_eq_left h]
  exact Finset.min'_mem _ h

private theorem patternRow_union (S : Finset (Fin 12)) :
    patternRow S 0 ∪ patternRow S 1 ∪ patternRow S 2 = S := by
  ext t
  simp only [Finset.mem_union, patternRow, Finset.mem_filter]
  change ((t ∈ S ∧ (t : ℕ) % 3 = 0) ∨ (t ∈ S ∧ (t : ℕ) % 3 = 1)) ∨
    (t ∈ S ∧ (t : ℕ) % 3 = 2) ↔ t ∈ S
  by_cases ht : t ∈ S
  · simp only [ht, true_and, iff_true]
    omega
  · simp [ht]

private theorem anchors_nonempty {S : Finset (Fin 12)} (hS : SevenPattern S) :
    (patternRow S 0).Nonempty ∧ (patternRow S 1).Nonempty ∧ (patternRow S 2).Nonempty := by
  have hc := (Finset.card_union_le (patternRow S 0 ∪ patternRow S 1) (patternRow S 2)).trans
    (Nat.add_le_add_right (Finset.card_union_le (patternRow S 0) (patternRow S 1)) _)
  rw [patternRow_union, hS.1] at hc
  have h0 := hS.2 (0 : Fin 12)
  have h1 := hS.2 (1 : Fin 12)
  have h2 := hS.2 (2 : Fin 12)
  simp only [← Finset.card_pos]
  omega

private theorem anchor_mem {S : Finset (Fin 12)} {t : Fin 12} (h : (patternRow S t).Nonempty) :
    anchor S t ∈ patternRow S t := by
  rw [anchor, dite_eq_left h]
  exact Finset.min'_mem _ h

/-- Seven zeros meeting each row in at most three places give exactly four differences. -/
theorem SevenPattern.card_differences {S : Finset (Fin 12)} (hS : SevenPattern S) :
    (differences S).card = 4 := by
  obtain ⟨h0, h1, h2⟩ := anchors_nonempty hS
  obtain ⟨hm0, hr0⟩ := Finset.mem_filter.mp (anchor_mem h0)
  obtain ⟨hm1, hr1⟩ := Finset.mem_filter.mp (anchor_mem h1)
  obtain ⟨hm2, hr2⟩ := Finset.mem_filter.mp (anchor_mem h2)
  change (anchor S 0 : ℕ) % 3 = 0 at hr0
  change (anchor S 1 : ℕ) % 3 = 1 at hr1
  change (anchor S 2 : ℕ) % 3 = 2 at hr2
  let A : Finset (Fin 12) := {anchor S 0, anchor S 1, anchor S 2}
  have hA : A ⊆ S := by
    intro t ht
    rcases (by simpa [A, or_assoc] using ht : t = anchor S 0 ∨ t = anchor S 1 ∨
        t = anchor S 2) with rfl | rfl | rfl
    · exact hm0
    · exact hm1
    · exact hm2
  have h01 : anchor S 0 ≠ anchor S 1 := by intro h; rw [h, hr1] at hr0; contradiction
  have h02 : anchor S 0 ≠ anchor S 2 := by intro h; rw [h, hr2] at hr0; contradiction
  have h12 : anchor S 1 ≠ anchor S 2 := by intro h; rw [h, hr2] at hr1; contradiction
  have hcard : A.card = 3 := by simp [A, Finset.card_insert_of_notMem, h01, h02, h12]
  have heq : differences S = S \ A := by
    ext t
    simp only [differences, Finset.mem_filter, Finset.mem_sdiff]
    apply and_congr_right
    intro ht
    have hh : ∀ u : Fin 12, (t : ℕ) % 3 = (u : ℕ) % 3 → anchor S t = anchor S u := by
      intro u hu
      have hrow : patternRow S t = patternRow S u := by simp [patternRow, hu]
      exact congrArg (fun T : Finset (Fin 12) ↦ if h : T.Nonempty then T.min' h else 0) hrow
    have hr : (t : ℕ) % 3 = 0 ∨ (t : ℕ) % 3 = 1 ∨ (t : ℕ) % 3 = 2 := by omega
    rcases hr with h | h | h
    · rw [hh 0 h]
      simp [A, show t ≠ anchor S 1 from by intro e; rw [e, hr1] at h; contradiction,
        show t ≠ anchor S 2 from by intro e; rw [e, hr2] at h; contradiction]
    · rw [hh 1 h]
      simp [A, show t ≠ anchor S 0 from by intro e; rw [e, hr0] at h; contradiction,
        show t ≠ anchor S 2 from by intro e; rw [e, hr2] at h; contradiction]
    · rw [hh 2 h]
      simp [A, show t ≠ anchor S 0 from by intro e; rw [e, hr0] at h; contradiction,
        show t ≠ anchor S 1 from by intro e; rw [e, hr1] at h; contradiction]
  rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hA, hcard, hS.1]

open Polynomial Finset

noncomputable section

private def numerator (p : ℂ[X]) (t : ℕ) : ℂ :=
  ∑ n ∈ range 9, p.coeff n * node 512 n ^ t

private theorem numerator_zero_iff {p : ℂ[X]} (hp : Valid 8 p) (t : ℕ) :
    numerator p t = 0 ↔ sample 512 p t = 0 := by
  rw [sample_at_cap hp, div_eq_zero_iff,
    or_iff_left (by exact log_ne_zero (show 2 ≤ 512 by decide))]
  rfl

private theorem power_of_two_term (v t : ℕ) :
    node 512 (2 ^ v) ^ t = root 2 9 t ^ v := by
  have hv : node 512 (2 ^ v) = node 512 2 ^ v := term_pow 2 v (mode 512 1)
  have ht : node 512 2 ^ t = root 2 9 t := by
    simpa only [node, root, zero_add, show term 2 (mode 512 0) = 1 by simp [term, mode],
      one_mul, show (2 ^ 9 : ℕ) = 512 by decide] using (term_mode_add 512 2 0 t).symm
  rw [hv, ← pow_mul, Nat.mul_comm v, pow_mul, ht]

private theorem same_phase {u t : ℕ} (h : u % 9 = t % 9) : root 2 9 u = root 2 9 t := by
  rw [← root_mod (by decide) (by decide) u, ← root_mod (by decide) (by decide) t, h]

private theorem odd_power (n u t : ℕ) :
    node 512 n ^ (u + 3 * t) = node 512 n ^ u * (node 512 n ^ 3) ^ t := by
  rw [pow_add, pow_mul]

private theorem numerator_difference (p : ℂ[X]) (hp : p.coeff 0 = 0) {u v t : ℕ}
    (h : t % 3 = v % 3) :
    numerator p (u + 3 * t) - numerator p (u + 3 * v) =
      ∑ j : Fin 4, (oddNodes j ^ t - oddNodes j ^ v) *
        (p.coeff (oddIndices j) * node 512 (oddIndices j) ^ u) := by
  have he := same_phase (u := u + 3 * t) (t := u + 3 * v) (by omega)
  have h1 : node 512 1 ^ (u + 3 * t) = node 512 1 ^ (u + 3 * v) := by
    have hn : node 512 1 = 1 := by simp [node, term]
    simp [hn]
  have h2 : node 512 2 ^ (u + 3 * t) = node 512 2 ^ (u + 3 * v) := by
    have hh (k : ℕ) : node 512 2 ^ k = root 2 9 k := by
      simpa only [pow_one] using power_of_two_term 1 k
    rw [hh, hh, he]
  have h4 : node 512 4 ^ (u + 3 * t) = node 512 4 ^ (u + 3 * v) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, power_of_two_term, power_of_two_term, he]
  have h8 : node 512 8 ^ (u + 3 * t) = node 512 8 ^ (u + 3 * v) := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, power_of_two_term, power_of_two_term, he]
  simp only [numerator, sum_range_succ, range_zero, sum_empty, zero_add, hp, zero_mul,
    h1, h2, h4, h8, Fin.sum_univ_four, oddNodes, oddIndices,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [odd_power 3 u t, odd_power 3 u v, odd_power 5 u t, odd_power 5 u v,
    odd_power 6 u t, odd_power 6 u v, odd_power 7 u t, odd_power 7 u v]
  ring

private theorem numerator_constant {p : ℂ[X]} (hp : p.coeff 0 = 0)
    (hz : ∀ j, p.coeff (oddIndices j) = 0) {u t v : ℕ} (he : t % 3 = v % 3) :
    numerator p (u + 3 * t) = numerator p (u + 3 * v) := by
  apply sub_eq_zero.mp
  simp [numerator_difference p hp he, hz]

/-- A nonsingular difference matrix forces all four nonperiodic coefficients to vanish. -/
theorem odd_coeffs_eq_zero (hcert : DifferenceCertificate) {p : ℂ[X]} (hp : Valid 8 p)
    {S : Finset (Fin 12)} (hS : SevenPattern S) (u : ℕ)
    (hz : ∀ t ∈ S, sample 512 p (u + 3 * (t : ℕ)) = 0) :
    ∀ j, p.coeff (oddIndices j) = 0 := by
  let A := differenceMatrix S hS.card_differences
  let c : Fin 4 → ℂ := fun j ↦ p.coeff (oddIndices j) * node 512 (oddIndices j) ^ u
  have hA : A.det ≠ 0 := hcert S hS _
  have he : A.mulVec c = 0 := by
    funext i
    let t := (differences S).orderEmbOfFin hS.card_differences i
    have ht : t ∈ S := (Finset.mem_filter.mp (orderEmbOfFin_mem _ _ _)).1
    obtain ⟨hv, hr⟩ := Finset.mem_filter.mp (anchor_in_row ht)
    change (∑ j, (oddNodes j ^ (t : ℕ) - oddNodes j ^ (anchor S t : ℕ)) * c j) = 0
    rw [← numerator_difference p hp.1 hr.symm,
      (numerator_zero_iff hp _).mpr (hz t ht),
      (numerator_zero_iff hp _).mpr (hz _ hv), sub_zero]
  have hi : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA))
  have hc : c = 0 := hi (he.trans (Matrix.mulVec_zero _).symm)
  intro j
  exact (mul_eq_zero.mp (congrFun hc j)).resolve_right
    (pow_ne_zero _ (term_ne_zero _ _))

/-- With seven zeros in a stride-three block, any one zero extends to its entire
stride-nine row when the certificate applies. -/
theorem whole_row_of_seven (hcert : DifferenceCertificate) {p : ℂ[X]} (hp : Valid 8 p)
    {S : Finset (Fin 12)} (hS : SevenPattern S) (u : ℕ)
    (hz : ∀ t ∈ S, sample 512 p (u + 3 * (t : ℕ)) = 0)
    {t : Fin 12} (ht : t ∈ S) (v : ℕ) (hv : v % 3 = (t : ℕ) % 3) :
    sample 512 p (u + 3 * v) = 0 := by
  apply (numerator_zero_iff hp _).mp
  rw [numerator_constant hp.1 (odd_coeffs_eq_zero hcert hp hS u hz) hv]
  exact (numerator_zero_iff hp _).mpr (hz t ht)

private def timesInGroup (u : ℕ) (k : Fin 12) := u + 3 * (k : ℕ)

private def zerosInGroup (p : ℂ[X]) (u : ℕ) : Finset (Fin 12) := by
  classical
  exact univ.filter fun k : Fin 12 ↦ sample 512 p (timesInGroup u k) = 0

private theorem mem_zerosInGroup {p : ℂ[X]} {u : ℕ} {k : Fin 12} :
    k ∈ zerosInGroup p u ↔ sample 512 p (u + 3 * (k : ℕ)) = 0 := by
  classical
  simp [zerosInGroup, timesInGroup]

private def NoWholeRow (p : ℂ[X]) : Prop :=
  ∀ s ∈ starts, ¬ ∀ j : Fin 4, sample 512 p (s + 9 * (j : ℕ)) = 0

private theorem group_start {u : ℕ} (hu : u = 1 ∨ u = 2) (t : Fin 12) :
    u + 3 * ((t : ℕ) % 3) ∈ starts := by
  have h : ∀ u ∈ ({1, 2} : Finset ℕ), ∀ t : Fin 12, u + 3 * ((t : ℕ) % 3) ∈ starts := by
    decide
  exact h u (by simpa using hu) t

private theorem patternRow_bound {p : ℂ[X]} (hn : NoWholeRow p)
    {u : ℕ} (hu : u = 1 ∨ u = 2) (t : Fin 12) :
    (patternRow (zerosInGroup p u) t).card ≤ 3 := by
  let R := (univ : Finset (Fin 12)).filter fun (k : Fin 12) ↦ (k : ℕ) % 3 = (t : ℕ) % 3
  have hR : ∀ t : Fin 12,
      (patternRow univ t).card = 4 := by decide
  have hsub : patternRow (zerosInGroup p u) t ⊆ R :=
    filter_subset_filter _ (subset_univ _)
  by_contra! h
  have hall := eq_of_subset_of_card_le hsub ((hR t).trans_le h)
  apply hn _ (group_start hu t)
  intro j
  let k : Fin 12 := ⟨(t : ℕ) % 3 + 3 * (j : ℕ), by have := j.isLt; omega⟩
  have hk : k ∈ R := mem_filter.mpr ⟨mem_univ _, by dsimp [k]; omega⟩
  rw [← hall] at hk
  have hz := mem_zerosInGroup.mp (Finset.mem_filter.mp hk).1
  have he : u + 3 * (k : ℕ) = u + 3 * ((t : ℕ) % 3) + 9 * (j : ℕ) := by
    dsimp [k]
    omega
  change sample 512 p (↑(u + 3 * (k : ℕ)) : ℤ) = 0 at hz
  rw [he] at hz
  exact_mod_cast hz

private theorem group_count_le_six (hcert : DifferenceCertificate) {p : ℂ[X]} (hp : Valid 8 p)
    (hn : NoWholeRow p) {u : ℕ} (hu : u = 1 ∨ u = 2) : (zerosInGroup p u).card ≤ 6 := by
  by_contra! hg
  obtain ⟨S, hSg, hS⟩ := Finset.exists_subset_card_eq hg
  have hpattern : SevenPattern S :=
    ⟨hS, fun t ↦ (card_le_card (filter_subset_filter _ hSg)).trans (patternRow_bound hn hu t)⟩
  obtain ⟨t, ht⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  apply hn _ (group_start hu t)
  intro j
  have hz (k : Fin 12) (hk : k ∈ S) := mem_zerosInGroup.mp (hSg hk)
  have he := whole_row_of_seven hcert hp hpattern u hz ht
    ((t : ℕ) % 3 + 3 * (j : ℕ)) (by omega)
  have htime : u + 3 * ((t : ℕ) % 3 + 3 * (j : ℕ)) =
      u + 3 * ((t : ℕ) % 3) + 9 * (j : ℕ) := by omega
  change sample 512 p (↑(u + 3 * ((t : ℕ) % 3 + 3 * (j : ℕ))) : ℤ) = 0 at he
  rw [htime] at he
  exact_mod_cast he

private def agreements (p q : E[X]) : Finset ℕ := by
  classical
  exact times.filter fun t ↦ sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ)

private theorem agreement_counts (p q : E[X]) :
    (agreements p q).card ≤ (zerosInGroup (mapped (p - q)) 1).card +
      (zerosInGroup (mapped (p - q)) 2).card := by
  classical
  have hr : times = univ.image (timesInGroup 1) ∪ univ.image (timesInGroup 2) := by decide
  have h : agreements p q = (zerosInGroup (mapped (p - q)) 1).image (timesInGroup 1) ∪
      (zerosInGroup (mapped (p - q)) 2).image (timesInGroup 2) := by
    rw [agreements, hr, filter_union]
    congr 1 <;>
      (ext t
       simp only [mem_filter, mem_image, mem_univ, true_and, mem_zerosInGroup]
       constructor
       · rintro ⟨⟨k, rfl⟩, hk⟩
         exact ⟨k, (difference_eq_zero_iff p q _).mpr hk, rfl⟩
       · rintro ⟨k, hk, rfl⟩
         exact ⟨⟨k, rfl⟩, (difference_eq_zero_iff p q _).mp hk⟩)
  rw [h]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

private theorem sampleDistance_add_agreements (p q : E[X]) :
    sampleDistance p q + (agreements p q).card = 24 := by
  classical
  have ht : times.card = 24 := by decide
  rw [sampleDistance, agreements, add_comm, ← ht]
  exact Finset.card_filter_add_card_filter_not _

/-- The certificate rules out thirteen agreements between distinct cap-eight inputs.
The pencil attains the resulting lower bound. -/
theorem sample_distance_least_of_certificate (hcert : DifferenceCertificate)
    {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q) (he : p ≠ q) :
    12 ≤ sampleDistance p q := by
  by_cases hn : NoWholeRow (mapped (p - q))
  · have hv : Valid 8 (mapped (p - q)) := by
      refine ⟨by simp [hp.1, hq.1], ?_⟩
      exact natDegree_map_le.trans ((natDegree_sub_le _ _).trans (max_le hp.2 hq.2))
    have h1 := group_count_le_six hcert hv hn (u := 1) (Or.inl rfl)
    have h2 := group_count_le_six hcert hv hn (u := 2) (Or.inr rfl)
    have ha := agreement_counts p q
    have hd := sampleDistance_add_agreements p q
    omega
  · classical
    unfold NoWholeRow at hn
    push Not at hn
    obtain ⟨s, hs, hrow⟩ := hn
    obtain ⟨c, hc, hd⟩ := whole_row_dichotomy hp hq hs
      (fun j ↦ (difference_eq_zero_iff p q _).mp (hrow j))
    have hc0 : c ≠ 0 := by
      intro hz
      exact he (sub_eq_zero.mp (by simpa [hz] using hc))
    simp [hd, hc0]

private theorem group_count_le_nine {p : ℂ[X]} (hn : NoWholeRow p)
    {u : ℕ} (hu : u = 1 ∨ u = 2) : (zerosInGroup p u).card ≤ 9 := by
  let S := zerosInGroup p u
  have hc := (Finset.card_union_le (patternRow S 0 ∪ patternRow S 1) (patternRow S 2)).trans
    (Nat.add_le_add_right (Finset.card_union_le (patternRow S 0) (patternRow S 1)) _)
  rw [patternRow_union] at hc
  have h0 : (patternRow S 0).card ≤ 3 := patternRow_bound hn hu 0
  have h1 : (patternRow S 1).card ≤ 3 := patternRow_bound hn hu 1
  have h2 : (patternRow S 2).card ≤ 3 := patternRow_bound hn hu 2
  exact hc.trans (by omega)

/-- Distinct cap-eight inputs always differ in at least six individual samples. -/
theorem sample_distance_ge_six {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q) (he : p ≠ q) :
    6 ≤ sampleDistance p q := by
  by_cases hn : NoWholeRow (mapped (p - q))
  · have h1 := group_count_le_nine hn (u := 1) (Or.inl rfl)
    have h2 := group_count_le_nine hn (u := 2) (Or.inr rfl)
    have ha := agreement_counts p q
    have hd := sampleDistance_add_agreements p q
    omega
  · classical
    unfold NoWholeRow at hn
    push Not at hn
    obtain ⟨s, hs, hrow⟩ := hn
    obtain ⟨c, hc, hd⟩ := whole_row_dichotomy hp hq hs
      (fun j ↦ (difference_eq_zero_iff p q _).mp (hrow j))
    have hc0 : c ≠ 0 := by
      intro hz
      exact he (sub_eq_zero.mp (by simpa [hz] using hc))
    rw [hd, ite_eq_right hc0]
    decide

/-- Conditional on the finite determinant certificate, erasing any eleven readings
still allows exact recovery of the chain totals. -/
theorem recover_of_thirteen_survivors (hcert : DifferenceCertificate)
    {p q : E[X]} (hp : Valid 8 p) (hq : Valid 8 q) {T : Finset ℕ} (hT : T ⊆ times)
    (hc : 13 ≤ T.card)
    (he : ∀ t ∈ T, sample 512 (mapped p) (t : ℤ) = sample 512 (mapped q) (t : ℤ)) :
    totals 512 (mapped p) = totals 512 (mapped q) := by
  classical
  rw [totals_at_cap_iff hp hq]
  by_contra hn
  have hsub : T ⊆ agreements p q := fun t ht ↦ mem_filter.mpr ⟨hT ht, he t ht⟩
  have hcard := card_le_card hsub
  have hd := sampleDistance_add_agreements p q
  have hmin := sample_distance_least_of_certificate hcert hp hq hn
  omega

end

end TDCSG.Continuation.Mahler.Poles.Stride.Phase.Relative.RowDistance.Base512
