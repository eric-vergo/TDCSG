/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/

import TDCSG.Tiling.CirclePatterns
import TDCSG.Physics.ObservationMenu

open TDCSG TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Physics.Code
open TDCSG.Tiling.Distance TDCSG.Tiling.CirclePatterns
open TDCSG.Walls.OrbitMeter TDCSG.Walls.StarModel TDCSG.Walls.OrbitRow

namespace CirclePatternsCheck

example (c : Fin 8 → ℂ) (r : ℝ) : (family c r).card ≤ 249 := card_eight_le c r

example (c : Fin 8 → ℂ) {r : ℝ} (hr : r < 1) : (family c r).card ≤ 241 := by
  simpa using card_family_le_of_lt_one c hr

/-- At the common tangency of eight coincident pairs every weak word is feasible. -/
example (p : Finset (Fin 8)) : (0 : ℂ) ∈ Weak (fun a ↦ if a.2 then 1 else -1) 1 p := by
  intro i
  simp [gap]

/-- The same actual closed records include all the ties and can only be constant. -/
example : record (fun _ : Fin 8 ↦ 0) 1 0 = Finset.univ ∧
    ∀ p ∈ family (fun _ : Fin 8 ↦ 0) 1, p = Finset.univ ∨ p = ∅ := by
  constructor
  · ext i
    simp [mem_record, diskUnion, leftDisk, leftCenter]
  intro p hp
  obtain ⟨x, rfl⟩ := mem_family.mp hp
  by_cases h : 0 - x ∈ diskUnion 1 1
  · exact .inl (by ext; simp only [mem_record, h, Finset.mem_univ])
  · exact .inr (by ext; simp only [mem_record, h, Finset.notMem_empty])

noncomputable def repeatCode (b : Bool) := ket (fun _ : Fin 8 ↦ b)

theorem isCode_repeat : IsCode repeatCode := by
  intro i j
  rw [repeatCode, repeatCode, overlap_ket]
  simp [funext_iff]

/-- Distinct internal addresses carry both words, even at the necklace threshold.
The seeds are the two centers, with the same chart index. -/
theorem sample_support (r : ℝ) (hr : necklaceRadius 5 ≤ r) :
    ∃ z : Fin 8 ↪ ℂ, ∀ b y, repeatCode b y ≠ 0 → ∃ x, seedThreshold 5 x ≤ r ∧
      ∀ i, y i = true ↔ z i ∈ sample x 0 r := by
  have ht := criticalRadius_five_lt_necklaceRadius.trans_le hr
  have hr₀ : 0 ≤ r := by linarith [two_lt_necklaceRadius_five]
  have hd := relativelyDense_sdiff ht le_rfl
    (show (r, (1 : ℂ)) ≠ (r, -1) by norm_num)
  have hi : (row r 1 \ row r (-1)).Infinite :=
    fun hf ↦ not_relativelyDense_of_bounded hf.isBounded hd
  let e : Fin 8 ↪ ↥(row r 1 \ row r (-1)) := Fin.valEmbedding.trans (hi.natEmbedding _)
  refine ⟨e.trans (Function.Embedding.subtype _), ?_⟩
  intro b y hy
  have he : y = fun _ ↦ b := by
    by_contra hn
    simp [repeatCode, ket, hn] at hy
  subst y
  have hwin := (closedSublevel_eq_closedUnion_iff ht.le).mpr hr
  cases b
  · have hx : (1 : ℂ) ∈ closedSublevel r := by
      rw [hwin]
      exact Or.inr (Metric.mem_closedBall_self hr₀)
    refine ⟨1, hx, fun i ↦ ?_⟩
    rw [sample_eq_row ht hx, endpoint_zero_index]
    simpa using (e i).property.2
  · have hx : (-1 : ℂ) ∈ closedSublevel r := by
      rw [hwin]
      exact Or.inl (Metric.mem_closedBall_self hr₀)
    refine ⟨-1, hx, fun i ↦ ?_⟩
    rw [sample_eq_row ht hx, endpoint_zero_index]
    simpa using (e i).property.1

example : distance repeatCode ≤ 7 := by
  obtain ⟨z, hz⟩ := sample_support (necklaceRadius 5) le_rfl
  apply distance_le_seven_of_sample isCode_repeat z le_rfl
  intro b y hy
  obtain ⟨x, hx, he⟩ := hz b y hy
  exact ⟨x, 0, hx, he⟩

#print axioms card_family_le
#print axioms card_family_le_of_lt_one
#print axioms card_eight_le
#print axioms vcDim_le_seven
#print axioms distance_le_seven
#print axioms distance_le_seven_of_row
#print axioms distance_le_seven_of_sample
#print axioms sample_support

open Set MeasureTheory TDCSG.Five TDCSG.Five.Label
open TDCSG.Physics.DiffuseWindow TDCSG.Physics.ObservationMenu

variable {n : ℕ} {ι : Type} [Fintype ι] {r : ι → ℝ} {z : Fin n → Label}
  {C : Code r} {d : (Fin n → Bool) → ι}

/-- Actual occupation bit strings in one sector obey the same quadratic bound. -/
theorem bits_card (z : Fin n → Label) {s : ℝ} (hs : necklaceRadius 5 ≤ s) :
    (range (bits z s)).ncard ≤ 1 + n + 2 * n * (2 * n - 1) := by
  let c := fun i ↦ 2 * proj (z i)
  have hwin := (closedSublevel_eq_closedUnion_iff
    (criticalRadius_five_lt_necklaceRadius.le.trans hs)).mpr hs
  have h : (range (bits z s)).ncard ≤ (family c s : Set (Finset (Fin n))).ncard := by
    refine ncard_le_ncard_of_injOn occupied ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine mem_family.mpr ⟨x, ?_⟩
      ext i
      simp [mem_occupied, bits, hwin, mem_record, c, closedUnion]
    · intro a _ b _ he
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [← mem_occupied, ← mem_occupied, he]
  rw [ncard_coe_finset] at h
  simpa using h.trans (card_family_le c s)

private theorem representatives (C : Code r) (i : ι) :
    ∃ x : ι → ℂ, ∀ k, C.amp k i (x k) ≠ 0 := by
  have h (k : ι) : ∃ x, C.amp k i x ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne_zero_of_integral_ne_zero
      ((C.mass k i).trans_ne (C.positive i).ne')
    exact ⟨x, fun h ↦ hx (by simp [h])⟩
  exact Classical.axiomOfChoice h

/-- Every sector must realize at least one distinct word per letter. -/
theorem decoder_card (h : Decodes C z d) (i : ι) :
    Fintype.card ι ≤ (range (bits z (r i))).ncard := by
  obtain ⟨x, hx⟩ := representatives C i
  have hd : Function.LeftInverse d (bits z (r i) ∘ x) :=
    fun k ↦ h k i (x k) (subset_tsupport _ (hx k))
  rw [← Nat.card_eq_fintype_card, ← ncard_range_of_injective hd.injective]
  exact ncard_le_ncard (range_comp_subset_range ..)

/-- The colliding offsets have nonzero amplitudes in the same sector. -/
theorem collision (C : Code r) (z : Fin n → Label) (i : ι)
    (hi : necklaceRadius 5 ≤ r i) (hn : 1 + n + 2 * n * (2 * n - 1) < Fintype.card ι) :
    ∃ k l, k ≠ l ∧ ∃ x y, C.amp k i x ≠ 0 ∧ C.amp l i y ≠ 0 ∧
      bits z (r i) x = bits z (r i) y := by
  obtain ⟨x, hx⟩ := representatives C i
  have hninj : ¬ Function.Injective (bits z (r i) ∘ x) := by
    intro he
    apply hn.not_ge
    rw [← Nat.card_eq_fintype_card, ← ncard_range_of_injective he]
    exact (ncard_le_ncard (range_comp_subset_range ..)).trans (bits_card z hi)
  unfold Function.Injective at hninj
  push Not at hninj
  obtain ⟨k, l, h, hne⟩ := hninj
  exact ⟨k, l, hne, x k, x l, hx k, hx l, h⟩

/-- At 392 letters a finite decoder exists even after any allowed erasure.
No decoder uses ten or fewer fixed sites, although 1024 strings fit two per letter. -/
theorem ten_fail :
    ∃ r : Fin 392 → ℝ, ∃ C : Code r, (∀ i, necklaceRadius 5 ≤ r i) ∧
      (∀ E : Set ℂ, ¬ RelativelyDense E →
        ∃ m : ℕ, ∃ w : Fin m → Label, Outside w E ∧ ∃ g, Decodes C w g) ∧
      ∀ m ≤ 10, ∀ z : Fin m → Label, ∀ d, ¬ Decodes C z d := by
  let r : Fin 392 → ℝ := fun i ↦ necklaceRadius 5 + i.val
  have hr (i) : necklaceRadius 5 ≤ r i := le_add_of_nonneg_right (by positivity)
  have hinj : Function.Injective r := fun i j h ↦
    Fin.ext (Nat.cast_injective (R := ℝ) (add_left_cancel h))
  obtain ⟨C⟩ := exists_code r hinj fun i ↦ criticalRadius_five_lt_necklaceRadius.trans_le (hr i)
  refine ⟨r, C, hr, fun _ hE ↦ exists_decoder C hE, ?_⟩
  intro m hm z d h
  have := (decoder_card h 0).trans (bits_card z (hr 0))
  rw [Fintype.card_fin] at this
  have hprod : 2 * m * (2 * m - 1) ≤ 20 * 19 := Nat.mul_le_mul (by omega) (by omega)
  omega

#print axioms bits_card
#print axioms decoder_card
#print axioms collision
#print axioms ten_fail

end CirclePatternsCheck
