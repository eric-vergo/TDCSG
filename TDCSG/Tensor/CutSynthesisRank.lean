/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.CutSynthesisBasic

/-! # Sharp single-term recovery on the affine prefix and suffix cuts -/

@[expose] public section

namespace TDCSG.Tensor.CrossingPower.CutSynthesis

open Laminar.CrossingExample (reading)
open SeparatedMasks (prefixWord alternating alternating_mismatches mismatches_prefix_step)
open Tiling.PatternSynthesis (row)

variable {m : ℕ} {z : Fin m × Site → ℂ}

/-- Directions and thresholds giving a permitted split in every copy. -/
abbrev Admissible (z : Fin m × Site → ℂ) :=
  {p : ℝ × ℝ // ∃ v b, above z p.1 p.2 = oriented v b}

/-- The selected sites of the actual half-plane, with the observed orientation. -/
def physical (z : Fin m × Site → ℂ) (p : Admissible z) : Set (Fin m × Site) :=
  above z p.val.1 p.val.2

/-- Swapping sides transposes the flattening up to relabelling the double complement. -/
theorem reading_compl {F : Type*} [Fintype F] (T : (F → Bool) → ℂ) (U : Set F) :
    reading T Uᶜ = reading T U := by
  classical
  let c : (↥(Uᶜ)ᶜ → Bool) ≃ (U → Bool) :=
    { toFun := fun a x ↦ a ⟨x, not_not.mpr x.2⟩
      invFun := fun a x ↦ a ⟨x, not_not.mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he : flatten T Uᶜ = (flatten T U).transpose.submatrix (Equiv.refl _) c := by
    ext a b
    simp only [flatten, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
    congr 1
    funext x
    by_cases h : x ∈ U <;> simp [merge, c, h]
  let : DecidablePred (· ∈ Uᶜ) := fun _ ↦ Classical.propDecidable _
  unfold reading
  rw [he, Matrix.rank_submatrix]
  clear this
  exact Matrix.rank_transpose _

/-- Local side reversals preserve rank for any product of four-site tensors. -/
theorem rank_oriented (T : Fin m → (Site → Bool) → ℂ) (v b : Word m) :
    reading (tensorProduct T) (oriented v b) = reading (tensorProduct T) (mask v) := by
  rw [oriented, mask, rank_tensorProduct, rank_tensorProduct]
  apply Finset.prod_congr rfl
  intro j _
  split
  · apply reading_compl
  · rfl

/-- The target and every summand have the same ranks for every orientation of a row. -/
theorem ranks (v b : Word m) :
    reading (target m) (oriented v b) = 4 ^ m ∧
    ∀ w, reading (term w) (oriented v b) = 4 ^ mismatches w v :=
  ⟨(rank_oriented _ _ _).trans (target_rank v),
    fun w ↦ (rank_oriented _ _ _).trans (term_rank w v)⟩

private theorem prefix_row (hm : 0 < m) (k : Fin (m + 1)) :
    row (m := m) ⟨k.val, by omega⟩ = prefixWord k := by
  funext j
  simp [row, prefixWord, show k.val ≤ j.val + m by omega]

private theorem suffix_row (k : Fin m) :
    row (m := m) ⟨m + k.val, by omega⟩ = fun j ↦ !prefixWord k.castSucc j := by
  funext j
  apply Bool.eq_iff_iff.mpr
  simp [prefixWord, show j.val < m + k.val by omega]
  omega

/-- The two halves of the table pair each prefix with its bitwise complement. -/
theorem forall_row_iff (hm : 0 < m) (P : Word m → Prop) :
    (∀ i : Fin (2 * m), P (row i)) ↔
      ∀ k : Fin (m + 1), P (prefixWord k) ∧ P (fun j ↦ !prefixWord k j) := by
  constructor
  · intro h k
    refine ⟨by rw [← prefix_row hm]; apply h, ?_⟩
    by_cases hk : k.val < m
    · have he := suffix_row (⟨k.val, hk⟩ : Fin m)
      exact (congrArg P he).mp (h _)
    · have he : (fun j ↦ !prefixWord k j) = row (m := m) ⟨0, by omega⟩ := by
        funext j
        simp [prefixWord, row, show j.val < k.val by omega]
      rw [he]
      apply h
  · intro h i
    by_cases hi : i.val ≤ m
    · rw [prefix_row hm ⟨i.val, by omega⟩]
      exact (h _).1
    · let k : Fin m := ⟨i.val - m, by omega⟩
      have he : i = ⟨m + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [he, suffix_row]
      exact (h _).2

theorem mismatches_flip (w v : Word m) :
    mismatches w v + mismatches w (fun j ↦ !v j) = m := by
  have he : Finset.univ.filter (fun i ↦ w i ≠ !v i) =
      Finset.univ.filter (fun i ↦ ¬w i ≠ v i) := by
    apply Finset.filter_congr
    intro i _
    cases w i <;> cases v i <;> simp
  rw [mismatches, mismatches, he, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fin]

/-- A common mismatch floor is exactly confinement of the prefix distances to a strip. -/
theorem row_floor_iff (hm : 0 < m) (w : Word m) (d : ℕ) :
    (∀ i : Fin (2 * m), d ≤ mismatches w (row i)) ↔
      ∀ k : Fin (m + 1), d ≤ mismatches w (prefixWord k) ∧
        mismatches w (prefixWord k) + d ≤ m := by
  rw [forall_row_iff hm (fun v ↦ d ≤ mismatches w v)]
  exact forall_congr' fun k ↦ by
    have := mismatches_flip w (prefixWord k)
    omega

/-- Every step changes the prefix distance by one. Even the first step forces slack. -/
theorem exists_close_row (hm : 0 < m) (w : Word m) :
    ∃ i : Fin (2 * m), mismatches w (row i) ≤ (m - 1) / 2 := by
  by_contra! h
  have hs := (row_floor_iff hm w ((m - 1) / 2 + 1)).mp h
  let j : Fin m := ⟨0, hm⟩
  have h₁ := hs j.castSucc
  have h₂ := hs j.succ
  have hstep := mismatches_prefix_step w j
  split at hstep <;> omega

/-- The same alternating word attains the bound across all prefixes and suffixes. -/
theorem alternating_floor (hm : 0 < m) (i : Fin (2 * m)) :
    (m - 1) / 2 ≤ mismatches (alternating m) (row i) := by
  refine (row_floor_iff hm _ _).mpr (fun k ↦ ?_) i
  rw [alternating_mismatches]
  omega

/-- The Hamming covering radius of the ordered table. -/
theorem maximin_iff (hm : 0 < m) (d : ℕ) :
    (∃ w : Word m, ∀ i : Fin (2 * m), d ≤ mismatches w (row i)) ↔ d ≤ (m - 1) / 2 := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨i, hi⟩ := exists_close_row hm w
    exact (hw i).trans hi
  · exact fun h ↦ ⟨alternating m, fun i ↦ h.trans (alternating_floor hm i)⟩


/-- Every test of the target and term ranks on the physical cuts reduces exactly to the
same test on the ordered table. No orientation has to be prescribed in advance. -/
theorem ExactMenu.forall_ranks_iff (hz : ExactMenu z) (P : ℕ → (Word m → ℕ) → Prop) :
    (∀ p : Admissible z, P (reading (target m) (physical z p))
      (fun w ↦ reading (term w) (physical z p))) ↔
    ∀ i : Fin (2 * m), P (4 ^ m) (fun w ↦ 4 ^ mismatches w (row i)) := by
  have he (v b : Word m) : P (reading (target m) (oriented v b))
      (fun w ↦ reading (term w) (oriented v b)) ↔ P (4 ^ m) (fun w ↦ 4 ^ mismatches w v) := by
    rw [(ranks v b).1, funext (ranks v b).2]
  constructor
  · intro h i
    obtain ⟨θ, t, b, hb⟩ := (hz _).mpr ⟨i, rfl⟩
    apply (he _ b).mp
    rw [← hb]
    exact h ⟨(θ, t), _, b, hb⟩
  · intro h p
    obtain ⟨v, b, hb⟩ := p.property
    obtain ⟨i, rfl⟩ := (hz v).mp ⟨_, _, b, hb⟩
    rw [physical, hb]
    exact (he _ _).mpr (h i)

/-- The ranks on the physical cuts distinguish all summands. -/
theorem ExactMenu.profile_injective (hz : ExactMenu z) (hm : 0 < m) :
    Function.Injective fun w : Word m ↦
      fun p : Admissible z ↦ reading (term w) (physical z p) := by
  intro w u he
  have h := (hz.forall_ranks_iff (fun _ r ↦ r w = r u)).mp (congrFun he)
  apply SeparatedMasks.prefix_rank_profile_injective m
  funext k
  dsimp only
  rw [term_rank, term_rank, ← prefix_row hm]
  apply h


/-- A test increasing in the term rank has a sharp single-term guarantee.
The reverse implication always uses the alternating term. -/
theorem ExactMenu.rank_test_iff (hz : ExactMenu z) (hm : 0 < m) (P : ℕ → ℕ → Prop)
    (hP : ∀ n a b, a ≤ b → P n a → P n b) :
    (∃ w : Word m, ∀ p : Admissible z,
      P (reading (target m) (physical z p)) (reading (term w) (physical z p))) ↔
    P (4 ^ m) (4 ^ ((m - 1) / 2)) := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨i, hi⟩ := exists_close_row hm w
    exact hP _ _ _ (Nat.pow_le_pow_right (by decide) hi)
      ((hz.forall_ranks_iff (fun n f ↦ P n (f w))).mp hw i)
  · intro h
    refine ⟨alternating m, (hz.forall_ranks_iff (fun n f ↦ P n (f (alternating m)))).mpr ?_⟩
    exact fun i ↦ hP _ _ _ (Nat.pow_le_pow_right (by decide) (alternating_floor hm i)) h

/-- The greatest simultaneous term rank on all admissible half-planes. -/
theorem ExactMenu.rank_floor_iff (hz : ExactMenu z) (hm : 0 < m) (r : ℕ) :
    (∃ w : Word m, ∀ p : Admissible z, r ≤ reading (term w) (physical z p)) ↔
      r ≤ 4 ^ ((m - 1) / 2) :=
  hz.rank_test_iff hm (fun _ a ↦ r ≤ a) (fun _ _ _ h hr ↦ hr.trans h)

theorem ExactMenu.weighted_iff (hz : ExactMenu z) (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a) (ρ : ℝ) :
    (∃ w : Word m, ∀ p : Admissible z, ρ * reading (target m) (physical z p) ≤
      a * reading (term w) (physical z p)) ↔ ρ ≤ a / 4 ^ (m / 2 + 1) := by
  have h := hz.rank_test_iff hm (fun n r ↦ ρ * n ≤ a * r)
    (fun _ _ _ h hr ↦ hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) ha))
  rw [h, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have he : (4 : ℝ) ^ m = 4 ^ (m / 2 + 1) * 4 ^ ((m - 1) / 2) := by
    rw [← pow_add, show m / 2 + 1 + (m - 1) / 2 = m by omega]
  rw [he, ← mul_assoc, mul_le_mul_iff_left₀ (by positivity), le_div_iff₀ (by positivity)]

/-- The sharp fraction of the target rank retained by one term on all admissible cuts. -/
theorem ExactMenu.raw_iff (hz : ExactMenu z) (hm : 0 < m) (ρ : ℝ) :
    (∃ w : Word m, ∀ p : Admissible z, ρ * reading (target m) (physical z p) ≤
      reading (term w) (physical z p)) ↔ ρ ≤ ((4 : ℝ) ^ (m / 2 + 1))⁻¹ := by
  simpa only [one_mul, one_div] using hz.weighted_iff hm (a := 1) zero_le_one ρ

/-- Sharp recovery on the actual half-planes, normalized by the number of summands. -/
theorem ExactMenu.recovery_iff (hz : ExactMenu z) (hm : 0 < m) (ρ : ℝ) :
    Laminar.Recovery (target m) term (physical z) ρ ↔
      ρ ≤ if m % 2 = 0 then 1 / 4 else 1 / 2 := by
  classical
  change (∃ w : Word m, ∀ p : Admissible z, ρ * reading (target m) (physical z p) ≤
    (Fintype.card (Word m) : ℝ) * reading (term w) (physical z p)) ↔ _
  have hc : (Fintype.card (Word m) : ℝ) = (2 : ℝ) ^ m := by simp
  rw [hc, hz.weighted_iff hm (by positivity)]
  have he : (4 : ℝ) ^ (m / 2 + 1) = 2 ^ m * 2 ^ (2 - m % 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [he, div_mul_eq_div_div, div_self (by positivity)]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> norm_num [h]

end TDCSG.Tensor.CrossingPower.CutSynthesis
