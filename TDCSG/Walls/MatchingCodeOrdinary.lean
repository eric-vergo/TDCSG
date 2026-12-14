/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MatchingCodeBasic

/-!
# Ordinary two-erasure compression on the matching code
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace TDCSG.MatchingCode

theorem odd_matching : ∀ x : Sheet, odd x = true → ∀ i : Color,
    read x.2 (1 - i - index x) = read x.1 i := by decide +kernel

theorem even_matching : ∀ x : Sheet, odd x = false → ∃ k : Color, ∀ i : Color,
    read x.2 (i + k) = read x.1 i := by decide +kernel

theorem read_bijective (r : Row) : Function.Bijective (read r) := by
  revert r
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem exists_row (π : Equiv.Perm Color) : ∃ s : Row, ∀ i, read s i = π i := by
  have h : ∀ a b c : Color, a ≠ b → a ≠ c → b ≠ c →
      ∃ s : Row, read s 0 = a ∧ read s 1 = b ∧ read s 2 = c := by decide +kernel
  obtain ⟨s, h₀, h₁, h₂⟩ := h (π 0) (π 1) (π 2) (by simp) (by simp) (by simp)
  exact ⟨s, by intro i; fin_cases i <;> assumption⟩

theorem read_ext : ∀ r s : Row, (∀ i, read r i = read s i) → r = s := by decide +kernel

theorem word_injective : Function.Injective word := by
  intro x y h
  exact Prod.ext (read_ext _ _ (fun i ↦ congrFun h (false, i)))
    (read_ext _ _ (fun i ↦ congrFun h (true, i)))

theorem omega_sum : ∑ i : Color, ω ^ i.val = 0 := by
  have h : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [Fin.sum_univ_three]
  change ω ^ 0 + ω ^ 1 + ω ^ 2 = 0
  unfold ω
  ring_nf
  rw [h, Complex.I_sq]
  ring

theorem omega_unit (k : ℕ) : conj (ω ^ k) * ω ^ k = 1 := by
  rw [map_pow, ← mul_pow]
  suffices conj ω * ω = 1 by rw [this, one_pow]
  have h : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [ω, map_ofNat]
  ring_nf
  rw [h, Complex.I_sq]
  ring

private def join (d : Bool) (x y : Row) : Sheet := if d then (y, x) else (x, y)

private theorem join_odd (d : Bool) (x y : Row) : odd (join d x y) = (x.1 != y.1) := by
  revert d x y
  decide +kernel

private theorem phase_cancel (d : Bool) (x : Row) (t : Bool) :
    ∑ i : Color, ω ^ (index (join d x (t, i))).val = 0 := by
  let g (w : Bool) (u : Row) (z : Bool) (i : Color) := index (join w u (z, i))
  have hg : ∀ w u z, Function.Bijective (g w u z) := by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide +kernel
  exact (Fintype.sum_equiv (Equiv.ofBijective _ (hg d x t)) _
    (fun j ↦ ω ^ j.val) (fun _ ↦ rfl)).trans omega_sum

private theorem phase_sum (d : Bool) (x y : Row) (t b c : Bool)
    (h : x.1 = y.1 → x = y) :
    (∑ i : Color, conj (amp b (join d x (t, i))) * amp c (join d y (t, i))) =
      if (x.1 != t) = b ∧ (y.1 != t) = c ∧ b = c then (3 : ℂ) else 0 := by
  by_cases hx : (x.1 != t) = b
  · by_cases hy : (y.1 != t) = c
    · rw [← hx, ← hy]
      by_cases he : x.1 = y.1
      · subst_vars
        rw [h he]
        simp only [amp, join_odd, ↓reduceIte, and_self]
        split <;> simp [omega_unit, Color, -map_pow]
      · have hn : (x.1 != t) ≠ (y.1 != t) := by
          revert he
          generalize x.1 = u
          generalize y.1 = v
          cases u <;> cases v <;> cases t <;> decide
        simp only [amp, join_odd, ↓reduceIte, hn, and_false]
        clear hx hy
        generalize h₁ : (x.1 != t) = u at *
        generalize h₂ : (y.1 != t) = v at *
        cases u <;> cases v <;> simp_all only [ne_eq, not_true_eq_false, ↓reduceIte,
          Bool.false_eq_true, map_one, one_mul, mul_one, ← map_sum, phase_cancel, map_zero]
    · simp [amp, join_odd, hy]
  · simp [amp, join_odd, hx]

private theorem trace_sum (d : Bool) (x y : Row) (b c : Bool)
    (h : x.1 = y.1 → x = y) :
    (∑ z, conj (amp b (join d x z)) * amp c (join d y z)) =
      if b = c ∧ x = y then (3 : ℂ) else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, phase_sum _ _ _ _ _ _ h,
    phase_sum _ _ _ _ _ _ h]
  have h' : x = y ↔ x.1 = y.1 := ⟨fun e ↦ congrArg Prod.fst e, h⟩
  simp only [h']
  generalize x.1 = u
  generalize y.1 = v
  cases u <;> cases v <;> cases b <;> cases c <;> simp

private theorem sum_join (d : Bool) (f : Sheet → ℂ) :
    ∑ x, f x = ∑ u, ∑ v, f (join d u v) := by
  cases d
  · exact Fintype.sum_prod_type _
  · rw [Fintype.sum_prod_type, sum_comm]
    rfl

private theorem one_side (d : Bool) (K : Sheet → Sheet → ℂ) (F : Row → Row → ℂ)
    (hk : ∀ x u y v, K (join d x u) (join d y v) = if u = v then F x y else 0)
    (hf : ∀ x y, F x y ≠ 0 → x.1 = y.1 → x = y) (b c : Bool) :
    entry K b c = if b = c then (∑ x, 3 * F x x) / 18 else 0 := by
  unfold entry
  rw [sum_join d]
  conv_lhs =>
    enter [1, 2, x, 2, u]
    rw [sum_join d]
  simp only [hk, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [← zero_div (18 : ℂ), ← ite_div]
  congr 1
  rw [← sum_const_zero (s := univ (α := Row)) (M := ℂ), ← sum_ite_irrel]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  trans ∑ y, if b = c ∧ x = y then 3 * F x y else 0
  · apply sum_congr rfl
    intro y _
    rw [← sum_mul]
    by_cases h : F x y = 0
    · simp [h]
    rw [trace_sum _ _ _ _ _ (hf x y h), ite_mul, zero_mul]
  · simp [ite_and]

/-- In the physical basis the two normalized columns have identity Gram matrix. -/
theorem isometry : Isometry := by
  intro b c
  have h := one_side false (fun x y ↦ if x = y then 1 else 0)
    (fun x y ↦ if x = y then 1 else 0)
    (by intro x u y v; by_cases h : u = v <;> simp [join, h])
    (by intro x y h _; by_contra hn; simp [hn] at h) b c
  rw [h]
  norm_num [Row, Color]

private theorem same_side (d : Bool) (i j : Color)
    (W : Color → Color → Color → Color → ℂ) :
    Scalar (kernel (d, i) (d, j) (Function.Embedding.refl Color) (.refl _) W) := by
  classical
  let F (x y : Row) := if ∀ k, k ≠ i → k ≠ j → read x k = read y k
    then W (read x i) (read x j) (read y i) (read y j) else 0
  refine ⟨_, one_side d _ F ?_ ?_⟩
  · intro x u y v
    have he : (∀ r : Slot, r ≠ (d, i) → r ≠ (d, j) →
        word (join d x u) r = word (join d y v) r) ↔
        u = v ∧ ∀ k, k ≠ i → k ≠ j → read x k = read y k := by
      constructor
      · intro h
        refine ⟨read_ext _ _ fun k ↦ ?_, fun k h₁ h₂ ↦ ?_⟩
        · cases d
          · exact h (true, k) (by simp) (by simp)
          · exact h (false, k) (by simp) (by simp)
        · have hk := h (d, k) (by simp [h₁]) (by simp [h₂])
          cases d <;> exact hk
      · rintro ⟨rfl, h⟩ ⟨s, k⟩
        cases d <;> cases s <;> simp only [word, join, ne_eq, Prod.mk.injEq, true_and,
          Bool.false_eq_true, Bool.true_eq_false, false_and, not_false_eq_true, ↓reduceIte,
          imp_self] <;> exact h k
    simp only [kernel, Function.Embedding.refl_apply, he, ite_and, F]
    cases d <;> rfl
  · intro x y h e
    have he : ∀ i j : Color, ∀ x y : Row,
        (∀ k, k ≠ i → k ≠ j → read x k = read y k) → x.1 = y.1 → x = y := by
      decide +kernel
    unfold F at h
    split at h
    · exact he i j _ _ ‹_› e
    contradiction

/-- Reverse one triple about the erased position, preserving the erased pair. -/
private def flip (i : Color) (x : Sheet) : Sheet :=
  ((!x.1.1, read x.1 (i + i)), x.2)

private theorem flip_flip : ∀ i x, flip i (flip i x) = x := by decide +kernel

private theorem flip_odd : ∀ i x, odd (flip i x) = !odd x := by decide +kernel

private theorem flip_read : ∀ i x, read (flip i x).1 i = read x.1 i := by decide +kernel

private theorem diagonal_amp (x : Sheet) (b c : Bool) :
    conj (amp b x) * amp c x = if b = c ∧ odd x = b then 1 else 0 := by
  unfold amp
  cases b <;> cases c <;> cases h : odd x <;> simp [omega_unit, -map_pow]

private theorem opposite (i j : Color) (W : Color → Color → Color → Color → ℂ) :
    Scalar (kernel (false, i) (true, j) (Function.Embedding.refl Color) (.refl _) W) := by
  classical
  let F (x : Sheet) := W (read x.1 i) (read x.2 j) (read x.1 i) (read x.2 j)
  have he : ∀ i j : Color, ∀ x y : Sheet, (∀ r : Slot, r ≠ (false, i) → r ≠ (true, j) →
      word x r = word y r) ↔ x = y := by
    have hr : ∀ i : Color, ∀ u v : Row, (∀ k, k ≠ i → read u k = read v k) → u = v := by
      decide +kernel
    intro i j x y
    exact ⟨fun h ↦ Prod.ext (hr i _ _ fun k hk ↦ h (false, k) (by simp [hk]) (by simp))
      (hr j _ _ fun k hk ↦ h (true, k) (by simp) (by simp [hk])), by rintro rfl; simp⟩
  have hd (b c : Bool) :
      entry (kernel (false, i) (true, j) (.refl Color) (.refl _) W) b c =
      (∑ x, if b = c ∧ odd x = b then F x else 0) / 18 := by
    simp only [entry, kernel, Function.Embedding.refl_apply, he, mul_ite, mul_zero, sum_ite_eq,
      mem_univ, ↓reduceIte, diagonal_amp, ite_mul, one_mul, zero_mul]
    rfl
  refine ⟨(∑ x, if odd x = false then F x else 0) / 18, fun b c ↦ ?_⟩
  rw [hd]
  by_cases h : b = c
  · subst c
    cases b
    · simp
    simp only [↓reduceIte, true_and]
    congr 1
    refine Fintype.sum_equiv (Equiv.ofBijective (flip i)
      (Function.Involutive.bijective (flip_flip i))) _ _ fun x ↦ ?_
    change _ = if odd (flip i x) = false then F (flip i x) else 0
    simp [flip_odd, F, flip_read, show (flip i x).2 = x.2 from rfl]
  · simp [h]

/-- Every two-slot matrix unit and all their linear combinations compress to scalars. -/
theorem ordinary (p q : Slot) (W : Color → Color → Color → Color → ℂ) :
    Scalar (kernel p q (.refl Color) (.refl _) W) := by
  rcases p with ⟨d, i⟩
  rcases q with ⟨e, j⟩
  cases d <;> cases e
  · exact same_side false i j W
  · exact opposite i j W
  · convert opposite j i (fun a b c d ↦ W b a d c) using 1
    funext x y
    unfold kernel
    congr 1
    exact propext ⟨fun h r h₁ h₂ ↦ h r h₂ h₁, fun h r h₁ h₂ ↦ h r h₂ h₁⟩
  · exact same_side true i j W

end TDCSG.MatchingCode
