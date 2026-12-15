/-
Released under Apache 2.0, see LICENSE at the repository root.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.RouteSpectrumGraph

/-! # Cyclic tests and the parity of the hinge register -/

@[expose] public section

namespace TDCSG.Physics.RouteSpectrum

open HingeSpin SpinMask LiftSpan

/-- Around an odd cycle every comparison is needed. An even cycle never covers. -/
theorem cycle_iff {n : ℕ} [NeZero n] (A : Finset (ZMod n)) :
    (∀ x : ZMod n → ZMod 2, ∃ j ∈ A, x j = x (j + 1)) ↔ Odd n ∧ A = Finset.univ := by
  let f : ZMod n → Module.Dual (ZMod 2) (ZMod n → ZMod 2) := fun j ↦ LinearMap.proj j
  let ℓ : ZMod n → Module.Dual (ZMod 2) (ZMod n → ZMod 2) :=
    fun j ↦ f j - f (j + 1)
  have he (x : ZMod n → ZMod 2) (j : ZMod n) : x j = x (j + 1) ↔ ℓ j x = 0 :=
    sub_eq_zero.symm
  have ho : Odd n ↔ (n : ZMod 2) = 1 := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
    exact (by decide +kernel : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1) _
  simp_rw [he]
  rw [cover_iff ℓ (fun _ ↦ 0)]
  constructor
  · rintro ⟨T, hT, hz, hs⟩
    have hnext (i : ZMod n) (hi : i ∈ T) : i + 1 ∈ T := by
      have h := LinearMap.congr_fun hz (Pi.single (i + 1) 1)
      by_contra hn
      simp [LinearMap.sum_apply, ℓ, f, Finset.sum_sub_distrib, Pi.single_apply, hi, hn] at h
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (show T ≠ ∅ from by
      rintro rfl
      simp at hs)
    have hall (k : ℕ) : i + k ∈ T := by
      induction k with
      | zero => simpa using hi
      | succ k ih => simpa only [Nat.cast_succ, ← add_assoc] using hnext _ ih
    have ht : T = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      simpa using hall (j - i).val
    refine ⟨ho.mpr ?_, Finset.eq_univ_of_forall fun j ↦ hT (ht ▸ Finset.mem_univ j)⟩
    simpa [ht, nsmul_eq_mul, ZMod.card] using hs
  rintro ⟨hn, rfl⟩
  refine ⟨Finset.univ, Finset.Subset.refl _, ?_, by simp [nsmul_eq_mul, ZMod.card, ho.mp hn]⟩
  change ∑ j, (f j - f (j + 1)) = 0
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) (fun j ↦ f (j + 1)) f (fun _ ↦ rfl)).symm

variable {ι J : Type*} [Fintype ι] {N M : ℕ} {R : ℝ}

theorem odd_size (P : Register ι N M R) (h : ¬(Odd N ∨ Odd M)) :
    Odd (Fintype.card ι) := by
  classical
  let U := fun b ↦ Finset.univ.filter (P.active b)
  have hc (b) : (U b).card = order N M b := by
    rw [← P.card_active, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have hu : U false ∪ U true = Finset.univ := by
    ext i
    simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact P.cover i
  have hi : U false ∩ U true = {P.joint} := by
    ext i
    simp only [U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact P.overlap i
  have he := Finset.card_union_add_card_inter (U false) (U true)
  simp only [hu, hi, hc, Finset.card_univ, Finset.card_singleton, order, Bool.false_eq_true,
    ite_false, ite_true] at he
  simp only [Nat.odd_iff] at h ⊢
  omega

/-- On a strict hinge the total parity restriction never changes the answer to a
family of equality tests. With two even orders complementing the entire assignment
switches parity and preserves every equality. -/
theorem equality_iff (P : Register ι N M R) (a b : J → ι) (A : Finset J) :
    (∀ x ∈ eligible N M ι, ∃ j ∈ A, x (a j) = x (b j)) ↔
      ∀ x : ι → ZMod 2, ∃ j ∈ A, x (a j) = x (b j) := by
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  by_cases ho : Odd N ∨ Odd M
  · exact h x (by rw [eligible, ite_eq_left ho]; trivial)
  have hc : (Fintype.card ι : ZMod 2) = 1 := by
    have hn : (Fintype.card ι : ZMod 2) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact odd_size P ho
    exact (by decide +kernel : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hn
  let s : ZMod 2 := ∑ i, x i
  have hy : (fun i ↦ x i - s) ∈ eligible N M ι := by
    rw [mem_eligible]
    exact .inr (.inr (by simp [Finset.sum_sub_distrib, nsmul_eq_mul, hc, s]))
  obtain ⟨j, hj, he⟩ := h _ hy
  exact ⟨j, hj, by simpa using he⟩

variable [DecidableEq ι]

/-- The odd girth price for actual hinge routes whenever each has exactly one
equality constraint on the eligible input masks. -/
theorem equality_price (P : Register ι N M R) (w : Word) (r : J → Word)
    (a b : J → ι) (A : Finset J) (hne : ∀ j ∈ A, a j ≠ b j)
    (h : ∀ j ∈ A, ∀ S : Finset ι, Odd N ∨ Odd M ∨ Even S.card →
      ((∃ u, Edited N M u (r j) ∧ P.relativeSign u w S) ↔ bits S (a j) = bits S (b j))) (k : ℕ) :
    (∃ B ⊆ A, B.card ≤ k ∧ Covers P w r B) ↔
      ∃ v, ∃ p : (graph a b A).Walk v v, p.IsCycle ∧ Odd p.length ∧ p.length ≤ k := by
  rw [← odd_girth_iff hne]
  refine exists_congr fun B ↦ and_congr_right fun hB ↦ and_congr_right fun _ ↦ ?_
  rw [← equality_iff P a b B]
  constructor
  · intro H x hx
    obtain ⟨S, rfl⟩ := bits_surjective x
    have hs := (bits_mem_eligible S).mp hx
    obtain ⟨j, hj, hu⟩ := H S hs
    exact ⟨j, hj, (h j (hB hj) S hs).mp hu⟩
  intro H S hs
  obtain ⟨j, hj, he⟩ := H (bits S) ((bits_mem_eligible _).mpr hs)
  exact ⟨j, hj, (h j (hB hj) S hs).mpr he⟩

end TDCSG.Physics.RouteSpectrum
end
