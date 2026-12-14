/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ErasureDecoderBound

/-!
# A single excitation attains the one-erasure bound
-/

@[expose] public noncomputable section

open scoped lp InnerProductSpace

namespace TDCSG.InfiniteErasure.SingleExcitation

/-- Use `none` for vacuum and `some j` for a register excited with label `j`. -/
abbrev Label := Option ℕ

/-- Ancilla tags for the surviving position and for all other configurations.
The latter are stored intact in the failure branch. -/
abbrev Tag (N : ℕ) := Fin N ⊕ (Fin N → Label)

abbrev Ancilla (N : ℕ) := ℓ²(Tag N, ℂ)

variable {N : ℕ} {ι : Type*} [DecidableEq ι]

/-- Unit vector of a discrete basis. -/
def ket (x : ι) : ℓ²(ι, ℂ) := lp.single 2 x 1

@[simp] theorem ket_self (x : ι) : ket x x = 1 := by simp [ket]

theorem ket_ne {x y : ι} (h : y ≠ x) : ket x y = 0 := lp.single_apply_ne _ _ _ h

theorem inner_ket (x y : ι) : ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  unfold ket
  rw [lp.inner_single_left]
  by_cases h : x = y
  · simp [h]
  · rw [lp.single_apply_ne _ _ _ h, inner_zero_right, ite_eq_right_iff.mpr (by simp [h])]

/-- An excitation at a single position. -/
def spot (k : ι) (j : ℕ) : ι → Label := fun l ↦ if l = k then some j else none

@[simp] theorem spot_self (k : ι) (j : ℕ) : spot k j k = some j := by simp [spot]

theorem spot_eq_iff {k l : ι} {j t : ℕ} : spot k j = spot l t ↔ k = l ∧ j = t := by
  constructor
  · intro h
    have hk := congrFun h k
    by_cases he : k = l
    · exact ⟨he, by simpa only [he, spot_self, Option.some.injEq] using hk⟩
    · simp [spot, he] at hk
  · rintro ⟨rfl, rfl⟩
    rfl

theorem spot_ne_vacuum (k : ι) (j : ℕ) : spot k j ≠ fun _ ↦ none := by
  intro h
  simpa using congrFun h k

/-- The real amplitude common to the `N` locations. -/
def scale (N : ℕ) : ℂ := ((Real.sqrt N : ℝ) : ℂ)⁻¹

/-- A coherent uniform superposition over the position of the one excitation. -/
def encode (N : ℕ) (j : ℕ) : ℓ²(Fin N → Label, ℂ) :=
  scale N • ∑ k : Fin N, ket (spot k j)

theorem scale_sq (N : ℕ) : ‖scale N‖ ^ 2 = 1 / (N : ℝ) := by
  rw [scale, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by positivity), one_div]

theorem orthonormal (hN : 0 < N) : Orthonormal ℂ (encode N) := by
  rw [orthonormal_iff_ite]
  intro j t
  rw [encode, encode, inner_smul_left, inner_smul_right, ← mul_assoc, sum_inner]
  have hs : (starRingEnd ℂ) (scale N) * scale N = (1 : ℂ) / N := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, scale_sq]
    push_cast
    rfl
  rw [hs]
  by_cases h : j = t
  · subst t
    simp [inner_sum, inner_ket, spot_eq_iff, one_div, hN.ne']
  · simp [inner_sum, inner_ket, spot_eq_iff, h]

/-- Extend the orthonormal columns to the entire logical Hilbert space. -/
def encoder (hN : 0 < N) : ℓ²(ℕ, ℂ) →ₗᵢ[ℂ] ℓ²(Fin N → Label, ℂ) :=
  (orthonormal hN).orthogonalFamily.linearIsometry

theorem columns_encoder (hN : 0 < N) : columns (encoder hN) = encode N := by
  funext j
  rw [columns, encoder, OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply, one_smul]

/-- On the one-excitation subspace, return its logical label and location.
On its orthogonal complement, flag failure and retain the tuple. -/
def readout (i : Fin N) (y : Survivors i Label) : Option ℕ × Tag N := by
  classical
  exact if h : ∃ a : {k : Fin N // k ≠ i} × ℕ, y = spot a.1 a.2 then
    (some h.choose.2, .inl h.choose.1.val)
  else (none, .inr (Decoder.insert i none y))

@[simp] theorem readout_spot (i : Fin N) (k : {k : Fin N // k ≠ i}) (j : ℕ) :
    readout i (spot k j) = (some j, .inl k.val) := by
  classical
  have h : ∃ a : {k : Fin N // k ≠ i} × ℕ, spot k j = spot a.1 a.2 := ⟨(k, j), rfl⟩
  have he := spot_eq_iff.mp h.choose_spec
  rw [readout, dite_eq_left h, ← he.1, ← he.2]

theorem readout_injective (i : Fin N) : Function.Injective (readout i) := by
  classical
  intro x y he
  unfold readout at he
  split at he <;> rename_i hx <;> split at he <;> rename_i hy
  · simp only [Prod.mk.injEq, Option.some.injEq, Sum.inl.injEq] at he
    rw [hx.choose_spec, hy.choose_spec]
    exact spot_eq_iff.mpr ⟨Subtype.ext he.2, he.1⟩
  · simp at he
  · simp at he
  · exact Decoder.insert_injective i none (by simpa using he)

/-- Output basis state recording the result and the ancillary tag. -/
def tagged (z : Option ℕ × Tag N) : ℓ²(Option ℕ, Ancilla N) :=
  lp.single 2 z.1 (ket z.2)

theorem tagged_orthonormal (N : ℕ) : Orthonormal ℂ (tagged (N := N)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨j, a⟩ ⟨t, b⟩
  by_cases h : j = t
  · subst t
    simp [tagged, lp.inner_single_left, inner_ket]
  · simp [tagged, lp.inner_single_left, h]

/-- A fixed coherent decoder on all survivor inputs, including invalid words. -/
def decoder (N : ℕ) : Decoder N Label (Ancilla N) := fun i ↦
  ((tagged_orthonormal N).comp (readout i) (readout_injective i)).orthogonalFamily.linearIsometry

theorem decoder_ket (i : Fin N) (y : Survivors i Label) :
    decoder N i (ket y) = tagged (readout i y) := by
  rw [ket, decoder, OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply, one_smul]
  rfl

/-- The all-vacuum input is flagged as a failure. -/
@[simp] theorem readout_vacuum (i : Fin N) :
    readout i (fun _ ↦ none) = (none, .inr (fun _ ↦ none)) := by
  classical
  have h : ¬ ∃ a : {k : Fin N // k ≠ i} × ℕ, (fun _ ↦ none) = spot a.1 a.2 := by
    rintro ⟨a, he⟩
    exact spot_ne_vacuum _ _ he.symm
  rw [readout, dite_eq_right h]
  have he : Decoder.insert i (none : Label) (fun _ ↦ none) = fun _ ↦ none := by
    funext k
    simp [Decoder.insert]
  rw [he]

theorem slice_ket {L : Type*} [DecidableEq L] (i : Fin N) (a : L) (x : Fin N → L) :
    Decoder.slice i a (ket x) = if x i = a then ket (fun k ↦ x k.val) else 0 := by
  apply lp.ext
  funext y
  rw [Decoder.slice_apply]
  by_cases hi : x i = a
  · rw [ite_eq_left hi]
    have he : Decoder.insert i a (fun k ↦ x k.val) = x := by
      funext k
      by_cases h : k = i
      · simp [h, hi]
      · simp [Decoder.insert, h]
    by_cases hy : y = fun k ↦ x k.val
    · rw [hy, he, ket_self, ket_self]
    · have hn : Decoder.insert i a y ≠ x :=
        fun h ↦ hy (Decoder.insert_injective i a (h.trans he.symm))
      rw [ket_ne hn, ket_ne hy]
  · rw [ite_eq_right hi, ket_ne]
    · rfl
    · intro h
      exact hi (by rw [← h, Decoder.insert_self])

theorem slice_spot_survives (i k : Fin N) (hk : k ≠ i) (a : Label) (j : ℕ) :
    Decoder.slice i a (ket (spot k j)) =
      if none = a then ket (spot (⟨k, hk⟩ : {l : Fin N // l ≠ i}) j) else 0 := by
  have he : (fun l : {l : Fin N // l ≠ i} ↦ spot k j l.val) = spot ⟨k, hk⟩ j := by
    funext l
    simp [spot, Subtype.ext_iff]
  rw [slice_ket, he, show spot k j i = none by simp [spot, Ne.symm hk]]

theorem slice_spot_lost (i : Fin N) (a : Label) (j : ℕ) :
    Decoder.slice i a (ket (spot i j)) =
      if some j = a then ket (fun _ ↦ none) else 0 := by
  have he : (fun l : {l : Fin N // l ≠ i} ↦ spot i j l.val) = fun _ ↦ none := by
    funext l
    simp [spot, l.property]
  rw [slice_ket, he, spot_self]

/-- The tag vector on success is independent of the input logical label. -/
def success (i : Fin N) : Ancilla N :=
  scale N • ∑ k ∈ Finset.univ.erase i, ket (.inl k : Tag N)

/-- Failure leaves the ancillary vacuum tag. -/
def failure (N : ℕ) : Ancilla N := scale N • ket (.inr (fun _ ↦ none) : Tag N)

/-- The erased vacuum branch has the correct label and a common environment.
When the excitation itself is erased, the output flag is `none`. -/
theorem decode_encode (i : Fin N) (j : ℕ) (a : Label) :
    Decoder.decode (decoder N) i (encode N j) a =
      (if none = a then lp.single 2 (some j) (success i) else 0) +
      (if some j = a then lp.single 2 none (failure N) else 0) := by
  rw [Decoder.decode_apply, encode, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    map_smul, map_add, map_sum, map_smul, map_add, map_sum, smul_add]
  congr 1
  · have he : (∑ k ∈ Finset.univ.erase i,
        decoder N i (Decoder.slice i a (ket (spot k j)))) =
        ∑ k ∈ Finset.univ.erase i,
          if none = a then tagged (some j, .inl k) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [slice_spot_survives i k (Finset.mem_erase.mp hk).1]
      split
      · rw [decoder_ket, readout_spot]
      · rw [map_zero]
    rw [he]
    by_cases ha : none = a
    · simp only [ha, ite_true, success, tagged]
      rw [lp.single_smul]
      congr 1
      exact (map_sum (lp.lsingle (𝕜 := ℂ) (E := fun _ ↦ Ancilla N) 2 (some j))
        (fun k ↦ ket (.inl k : Tag N)) (Finset.univ.erase i)).symm
    · simp [ha]
  · rw [slice_spot_lost]
    split
    · rw [decoder_ket, readout_vacuum, failure, lp.single_smul]
      rfl
    · rw [map_zero, smul_zero]

theorem norm_failure_sq (N : ℕ) : ‖failure N‖ ^ 2 = 1 / (N : ℝ) := by
  rw [failure, norm_smul, mul_pow, scale_sq, ket, lp.norm_single (by simp), norm_one]
  simp

theorem norm_success_sq (i : Fin N) : ‖success i‖ ^ 2 = 1 - 1 / (N : ℝ) := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have ht (s : Finset (Fin N)) :
      ‖∑ k ∈ s, ket (.inl k : Tag N)‖ ^ 2 = (s.card : ℝ) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    have he (k : Fin N) (hk : k ∈ s) :
        ⟪ket (.inl k : Tag N), ∑ l ∈ s, ket (.inl l : Tag N)⟫_ℂ = 1 := by
      simp [inner_sum, inner_ket, hk]
    rw [Finset.sum_congr rfl he]
    simp
  rw [success, norm_smul, mul_pow, scale_sq, ht,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hN, Nat.cast_one]
  field_simp

/-- The environment on successful decoding is independent of the logical label. -/
theorem amplitude_eq (i : Fin N) (j : ℕ) :
    Decoder.amplitude (decoder N) (encode N) i j = lp.single 2 none (success i) := by
  apply lp.ext
  funext a
  change Decoder.decode (decoder N) i (encode N j) a (some j) = _
  rw [decode_encode]
  cases a with
  | none => simp
  | some t =>
    by_cases h : j = t
    · simp [h]
    · simp [h]

/-- The success probability is the entanglement fidelity for every reference. -/
theorem fidelity_eq (i : Fin N) (p : Reference) :
    fidelity (Decoder.amplitude (decoder N) (encode N) i) p = 1 - 1 / (N : ℝ) := by
  rw [funext (amplitude_eq i), fidelity_const, lp.norm_single (by simp), norm_success_sq]

/-- A single encoder and one fixed decoder per position simultaneously attain
the upper bound, including the case of one register. -/
theorem projected_eq (hN : 0 < N) (i : Fin N) (p : Reference) :
    ‖Decoder.projected (decoder N) (columns (encoder hN)) i p‖ ^ 2 = 1 - 1 / (N : ℝ) := by
  rw [← Decoder.fidelity_eq_norm_projected_sq, columns_encoder, fidelity_eq]

/-- The infimum over finite references agrees exactly with the upper bound at
every position. -/
theorem worst_projected_eq (hN : 0 < N) (i : Fin N) :
    (⨅ p : Reference, ‖Decoder.projected (decoder N) (columns (encoder hN)) i p‖ ^ 2) =
      1 - 1 / (N : ℝ) := by
  let : Nonempty Reference := ⟨⟨{0}, fun _ ↦ 1, by simp, by simp⟩⟩
  simp_rw [projected_eq, ciInf_const]

end TDCSG.InfiniteErasure.SingleExcitation
