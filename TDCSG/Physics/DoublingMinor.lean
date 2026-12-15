/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Finset.Powerset

/-!
# Minors of two directed incidence matrices side by side

Split each row into its two incidence contributions. A nonzero determinant
term uses as many left rows as there are left columns. Every term is itself
a minor of a directed incidence matrix.
-/

@[expose] public section

namespace TDCSG.Physics.DoublingMinor

open Matrix Finset

variable {α : Type*} [DecidableEq α] {r : ℕ}

/-- A loop contributes zero. Either endpoint may be absent among the selected columns. -/
def inc (a b x : α) : ℤ := (if x = a then 1 else 0) - (if x = b then 1 else 0)

/-- Select columns by an embedding and permit repeated edges. -/
def incidence (a b : Fin r → α) (x : Fin r ↪ α) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => inc (a i) (b i) (x j)

private theorem endpoint (x : Fin r ↪ α) (a : α) (w : Fin r → ℤ)
    (hw : ∀ j, |w j| ≤ 1) :
    |∑ j, w j * (if x j = a then 1 else 0)| ≤ 1 := by
  by_cases ha : ∃ j, x j = a
  · obtain ⟨j, rfl⟩ := ha
    simpa [EmbeddingLike.apply_eq_iff_eq, mul_ite] using hw j
  · push Not at ha
    simp [ha]

/-- Every square directed incidence minor has determinant of magnitude at most one. -/
theorem incidence_bound (a b : Fin r → α) (x : Fin r ↪ α) :
    |(incidence a b x).det| ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases h : ∀ i, (∃ j, x j = a i) ∧ ∃ j, x j = b i
    · have hv : incidence a b x *ᵥ (1 : Fin (r + 1) → ℤ) = 0 := by
        funext i
        obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := h i
        simp [mulVec, dotProduct, incidence, inc, ← hj, ← hk, sum_sub_distrib]
      rw [det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv (i := 0) (by simp)]
      simp
    · push Not at h
      obtain ⟨i, hi⟩ := h
      let w (j : Fin (r + 1)) := (-1 : ℤ) ^ (i.val + j.val) *
        ((incidence a b x).submatrix i.succAbove j.succAbove).det
      have hw (j) : |w j| ≤ 1 := by
        unfold w
        rw [abs_mul, abs_pow]
        simp only [abs_neg, abs_one, one_pow, one_mul]
        exact ih (a ∘ i.succAbove) (b ∘ i.succAbove)
          ((⟨j.succAbove, Fin.succAbove_right_injective⟩ : Fin r ↪ Fin (r + 1)).trans x)
      have he : (incidence a b x).det =
          (∑ j, w j * (if x j = a i then 1 else 0)) -
            ∑ j, w j * (if x j = b i then 1 else 0) := by
        rw [det_succ_row _ i, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        rw [← mul_sub, mul_right_comm]
        rfl
      rw [he]
      by_cases ha : ∃ j, x j = a i
      · simp only [hi ha, ↓reduceIte, mul_zero, sum_const_zero, sub_zero]
        exact endpoint x (a i) w hw
      · push Not at ha
        simp only [ha, ↓reduceIte, mul_zero, sum_const_zero, zero_sub, abs_neg]
        exact endpoint x (b i) w hw

private theorem balanced (M : Matrix (Fin r) (Fin r) ℤ) (s t : Finset (Fin r))
    (h : ∀ i j, M i j ≠ 0 → (i ∈ t ↔ j ∈ s)) (hne : t.card ≠ s.card) :
    M.det = 0 := by
  rw [det_apply']
  apply sum_eq_zero
  intro σ _
  have hz : ∃ j, M (σ j) j = 0 := by
    by_contra! hσ
    have he : s.map σ.toEmbedding = t := by
      ext i
      obtain ⟨j, rfl⟩ := σ.surjective i
      simpa using (h (σ j) j (hσ j)).symm
    exact hne (he ▸ card_map _)
  obtain ⟨j, hj⟩ := hz
  rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ j) hj, mul_zero]

private theorem pieces (a b c d : Fin r → α) (x : Fin r ↪ α) :
    (incidence a b x + incidence c d x).det =
      ∑ t : Finset (Fin r), (incidence (t.piecewise a c) (t.piecewise b d) x).det := by
  have hm := detRowAlternating.toMultilinearMap.map_add_univ
    (incidence a b x) (incidence c d x)
  refine hm.trans ?_
  apply sum_congr rfl
  intro t _
  have he : t.piecewise (incidence a b x) (incidence c d x) =
      incidence (t.piecewise a c) (t.piecewise b d) x := by
    funext i j
    by_cases hi : i ∈ t <;> simp [Finset.piecewise, incidence, hi]
  rw [he]
  rfl

/-- Bound in terms of the actual number of selected columns from the first block. -/
theorem mixed_bound (a b c d : Fin r → α) (x : Fin r ↪ α) (s : Finset (Fin r))
    (hl : ∀ i j, inc (a i) (b i) (x j) ≠ 0 → j ∈ s)
    (hr : ∀ i j, inc (c i) (d i) (x j) ≠ 0 → j ∉ s) :
    |(incidence a b x + incidence c d x).det| ≤ (Nat.choose r s.card : ℤ) := by
  let f (t : Finset (Fin r)) := (incidence (t.piecewise a c) (t.piecewise b d) x).det
  have hs : (∑ t ∈ powersetCard s.card univ, f t) = ∑ t, f t := by
    apply sum_subset (subset_univ _)
    intro t _ ht
    have hne : t.card ≠ s.card := by simpa [mem_powersetCard] using ht
    apply balanced _ s t _ hne
    intro i j h
    by_cases hi : i ∈ t
    · simp only [incidence, of_apply, piecewise_eq_of_mem _ _ _ hi] at h
      simp [hi, hl i j h]
    · simp only [incidence, of_apply, piecewise_eq_of_notMem _ _ _ hi] at h
      simp [hi, hr i j h]
  rw [pieces, ← hs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ powersetCard s.card (univ : Finset (Fin r)), (1 : ℤ) :=
      sum_le_sum fun _ _ => incidence_bound _ _ _
    _ = _ := by simp [card_powersetCard]

variable {β ι : Type*} [DecidableEq β]

/-- Directed incidences in two disjoint blocks of columns. -/
def paired (a b : ι → α) (c d : ι → β) : Matrix ι (α ⊕ β) ℤ :=
  Matrix.of fun i j => inc (.inl (a i)) (.inl (b i)) j + inc (.inr (c i)) (.inr (d i)) j

/-- Every square minor is bounded by the middle binomial coefficient. -/
theorem minor_bound (a b : ι → α) (c d : ι → β) (u : Fin r → ι) (x : Fin r ↪ α ⊕ β) :
    |((paired a b c d).submatrix u x).det| ≤ (Nat.choose r (r / 2) : ℤ) := by
  refine le_trans ?_ (Int.ofNat_le.mpr
    (Nat.choose_le_middle (univ.filter fun j => (x j).isLeft).card r))
  refine mixed_bound (Sum.inl ∘ a ∘ u) (Sum.inl ∘ b ∘ u)
    (Sum.inr ∘ c ∘ u) (Sum.inr ∘ d ∘ u) x _ ?_ ?_
  · intro i j
    cases h : x j <;> simp [h, inc]
  · intro i j
    cases h : x j <;> simp [h, inc]

/-- A nonzero minor that vanishes modulo a positive integer `p` needs at least
`log₂ p` rows. No primality hypothesis is needed for this implication. -/
theorem divisor_bound (a b : ι → α) (c d : ι → β) (u : Fin r → ι) (x : Fin r ↪ α ⊕ β)
    {p : ℕ} (hn : ((paired a b c d).submatrix u x).det ≠ 0)
    (hp : (p : ℤ) ∣ ((paired a b c d).submatrix u x).det) :
    p ≤ Nat.choose r (r / 2) ∧ p ≤ 2 ^ r := by
  have hd : (p : ℤ) ∣ |((paired a b c d).submatrix u x).det| := by
    rcases le_total 0 ((paired a b c d).submatrix u x).det with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      exact dvd_neg.mpr hp
  have h := Int.le_of_dvd (abs_pos.mpr hn) hd
  have h' := Int.ofNat_le.mp (h.trans (minor_bound a b c d u x))
  exact ⟨h', h'.trans (Nat.choose_le_two_pow _ _)⟩

/-- At most four independent rows cannot witness a failure to lift modulo seven. -/
theorem four_rows (a b : ι → α) (c d : ι → β) (u : Fin r → ι) (x : Fin r ↪ α ⊕ β)
    (hr : r ≤ 4) : |((paired a b c d).submatrix u x).det| ≤ 6 := by
  have h : ∀ i : Fin 5, Nat.choose i.val (i.val / 2) ≤ 6 := by decide
  exact (minor_bound a b c d u x).trans (Int.ofNat_le.mpr (h ⟨r, by omega⟩))

private theorem delta_sum (x : Fin r ↪ α) (w : α → ℤ) (a : α)
    (h : w a ≠ 0 → ∃ j, x j = a) :
    ∑ j, (if x j = a then (1 : ℤ) else 0) * w (x j) = w a := by
  by_cases ha : ∃ j, x j = a
  · obtain ⟨j, rfl⟩ := ha
    simp [ite_mul]
  · have hz := not_ne_iff.mp (mt h ha)
    push Not at ha
    simp [ha, hz]

private theorem missing (a b : ι → α) (c d : ι → β) (u : Fin r → ι) (x : Fin r ↪ α ⊕ β)
    (hn : ((paired a b c d).submatrix u x).det ≠ 0)
    (l t : ℤ) (w : α ⊕ β → ℤ) (hl : ∀ i, w (.inl i) = l)
    (ht : ∀ i, w (.inr i) = t) {z : α ⊕ β} (hz : w z = 1) :
    ∃ y, w y ≠ 0 ∧ ∀ j, x j ≠ y := by
  by_contra! h
  obtain ⟨j, hj⟩ := h z (by rw [hz]; decide)
  apply hn
  apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := fun k => w (x k)) (i := j)
  · funext i
    simp only [mulVec, dotProduct, submatrix_apply, paired, of_apply, inc, add_mul, sub_mul,
      sum_add_distrib, sum_sub_distrib, fun y => delta_sum x w y (h y), hl, ht, sub_self,
      add_zero, Pi.zero_apply]
  · simp [hj, hz]

/-- A nonsingular minor omits a column on each side since each entire block
has zero column sum. -/
theorem two_missing [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (a b : ι → α) (c d : ι → β) (u : Fin r → ι) (x : Fin r ↪ α ⊕ β)
    (hn : ((paired a b c d).submatrix u x).det ≠ 0) :
    r + 2 ≤ Fintype.card α + Fintype.card β := by
  obtain ⟨i⟩ := ‹Nonempty α›
  obtain ⟨j⟩ := ‹Nonempty β›
  obtain ⟨p, hp, hp'⟩ := missing a b c d u x hn 1 0 (Sum.elim (fun _ => 1) (fun _ => 0))
    (fun _ => rfl) (fun _ => rfl) (z := .inl i) rfl
  obtain ⟨q, hq, hq'⟩ := missing a b c d u x hn 0 1 (Sum.elim (fun _ => 0) (fun _ => 1))
    (fun _ => rfl) (fun _ => rfl) (z := .inr j) rfl
  have hpq : p ≠ q := by
    rintro rfl
    cases p <;> simp_all
  have hp'' : p ∉ insert q (univ.map x) := by simp [hpq, hp']
  have hq'' : q ∉ univ.map x := by simp [hq']
  have hi := card_le_univ (insert p (insert q (univ.map x)))
  rw [card_insert_of_notMem hp'', card_insert_of_notMem hq'', card_map, card_univ,
    Fintype.card_fin, Fintype.card_sum] at hi
  exact hi

end TDCSG.Physics.DoublingMinor
