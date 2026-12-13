/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.ErasureCodeBasic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Complex.Order

/-!
# A register with two independent erasure branches

If the code contains at least two orthogonal columns, some erased position
gives two independent branches per column, and all those branches together
are independent. Only identity permutations enter this argument.
-/

@[expose] public section

open scoped ComplexConjugate

namespace TDCSG.Five

variable {n K : ℕ} {V : Fin K → (Fin (n + 1) → Bool) → ℂ}
    {r : ℝ} {A B : ℂ}

private theorem identity_collision (hAB : A ≠ B) (x y : Fin n → Bool) :
    (∀ j, (if x j then B else A) = (if y j then B else A)) ↔ x = y := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, by rintro rfl; exact fun _ ↦ rfl⟩
  have hj := h j
  cases hx : x j <;> cases hy : y j <;> simp [hx, hy, hAB, hAB.symm] at hj ⊢

/-- The two-by-two branch Gram matrix is the same for every logical
column. Different logical columns have orthogonal branch spaces. -/
theorem ErasureKL.branch_gram (h : ErasureKL r A B V) (hAB : A ≠ B)
    (i : Fin (n + 1)) (b d : Bool) :
    ∃ c : ℂ, ∀ k l, star (erasureSlice V i b k) ⬝ᵥ erasureSlice V i d l =
      if k = l then c else 0 := by
  obtain ⟨c, hc⟩ := h i b d 1 1
  refine ⟨c, fun k l ↦ ?_⟩
  rw [← hc]
  simp [erasureOverlap, identity_collision hAB, dotProduct]

/-- In any dependence, the coefficients at one logical column yield a
relation on the two branches that holds at every logical column. -/
private theorem branch_relation (h : ErasureKL r A B V) (hAB : A ≠ B)
    (i : Fin (n + 1)) (c : Fin K × Bool → ℂ)
    (hc : ∑ p, c p • erasureSlice V i p.2 p.1 = 0) (k l : Fin K) :
    ∑ b, c (k, b) • erasureSlice V i b l = 0 := by
  have he (d : Bool) :
      star (erasureSlice V i d l) ⬝ᵥ (∑ b, c (k, b) • erasureSlice V i b l) = 0 := by
    choose α hα using h.branch_gram hAB i d
    have ht := congrArg (fun f ↦ star (erasureSlice V i d k) ⬝ᵥ f) hc
    rw [Fintype.sum_prod_type, Finset.sum_comm] at ht
    simpa [dotProduct_sum, dotProduct_smul, hα, mul_ite] using ht
  open scoped ComplexOrder in
    apply dotProduct_star_self_eq_zero.mp
  rw [star_sum, sum_dotProduct]
  exact Finset.sum_eq_zero fun b _ ↦ by rw [star_smul, smul_dotProduct, he, smul_zero]

/-- At a dependent position one of the two bit values determines the
other by a scalar independent of the logical input and remaining bits. -/
private theorem branch_update (h : ErasureKL r A B V) (hAB : A ≠ B) (i : Fin (n + 1))
    (hi : ¬ LinearIndependent ℂ (fun p : Fin K × Bool ↦ erasureSlice V i p.2 p.1)) :
    ∃ a : Bool, ∀ x : Fin (n + 1) → Bool, ∃ z : ℂ, ∀ l,
      V l x = z * V l (Function.update x i a) := by
  obtain ⟨c, hc, ⟨k, b⟩, hb⟩ := Fintype.not_linearIndependent_iff.mp hi
  refine ⟨!b, fun x ↦ ?_⟩
  by_cases he : x i = !b
  · exact ⟨1, fun l ↦ by rw [← he, Function.update_eq_self, one_mul]⟩
  have hx : x i = b := by
    cases b <;> cases h' : x i <;> simp [h'] at he ⊢
  have hself : Function.update x i b = x := by rw [← hx, Function.update_eq_self]
  refine ⟨-c (k, !b) / c (k, b), fun l ↦ ?_⟩
  have ht := congrFun (branch_relation h hAB i c hc k l) (i.removeNth x)
  have hh : c (k, b) * V l x + c (k, !b) * V l (Function.update x i (!b)) = 0 := by
    rw [Fintype.sum_bool] at ht
    cases b
    · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, erasureSlice,
        Fin.insertNth_removeNth, hself, Pi.zero_apply, Bool.not_false, add_comm] using ht
    · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, erasureSlice,
        Fin.insertNth_removeNth, hself, Pi.zero_apply, Bool.not_true] using ht
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hb).mpr (by linear_combination hh)

/-- If each position has a dependent bit, all rows of the encoding matrix
are multiples of a single row. -/
private theorem rows_proportional
    (a : Fin (n + 1) → Bool)
    (ha : ∀ i, ∀ x : Fin (n + 1) → Bool, ∃ z : ℂ, ∀ l,
      V l x = z * V l (Function.update x i (a i))) (x : Fin (n + 1) → Bool) :
    ∃ z : ℂ, ∀ l, V l x = z * V l a := by
  suffices ∀ t : Finset (Fin (n + 1)), ∀ y, (∀ i ∉ t, y i = a i) →
      ∃ z : ℂ, ∀ l, V l y = z * V l a by
    exact this Finset.univ x (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro y hy
    have : y = a := funext fun i ↦ hy i (by simp)
    exact ⟨1, by simp [this]⟩
  | @insert i t _ ih =>
    intro y hy
    obtain ⟨z, hz⟩ := ha i y
    have h' (j : Fin (n + 1)) (hj : j ∉ t) : Function.update y i (a i) j = a j := by
      by_cases hji : j = i
      · subst j; simp
      · rw [Function.update_of_ne hji]
        exact hy _ (by simp [hji, hj])
    obtain ⟨w, hw⟩ := ih _ h'
    exact ⟨z * w, fun l ↦ by rw [hz, hw, mul_assoc]⟩

/-- Some erased position has `2 * K` independent branch vectors. -/
theorem ErasureKL.exists_independent (h : ErasureKL r A B V) (hAB : A ≠ B)
    (hv : ErasureIsometry V) (hK : 2 ≤ K) :
    ∃ i, LinearIndependent ℂ
      (fun p : Fin K × Bool ↦ erasureSlice V i p.2 p.1) := by
  by_contra! hdep
  choose a ha using fun i ↦ branch_update h hAB i (hdep i)
  have hr := rows_proportional a ha
  let k : Fin K := ⟨0, by omega⟩
  let l : Fin K := ⟨1, by omega⟩
  have hne : k ≠ l := by simp [k, l]
  have he : (∑ x, conj (V k x) * V k x) * V l a =
      (∑ x, conj (V k x) * V l x) * V k a := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    obtain ⟨z, hz⟩ := hr x
    rw [hz k, hz l]
    ring
  rw [hv k k, hv k l, ite_eq_left rfl, ite_eq_right hne, one_mul, zero_mul] at he
  have hz (x) : V l x = 0 := by
    obtain ⟨z, h'⟩ := hr x
    rw [h', he, mul_zero]
  simpa [hz] using hv l l

/-- Any common support for all independent branches has at least twice
as many elements as the logical alphabet. -/
theorem erasureSlice_card_le {i : Fin (n + 1)}
    (h : LinearIndependent ℂ (fun p : Fin K × Bool ↦ erasureSlice V i p.2 p.1))
    (S : Finset (Fin n → Bool))
    (hs : ∀ b k x, x ∉ S → erasureSlice V i b k x = 0) : 2 * K ≤ S.card := by
  have hr : LinearIndependent ℂ
      (fun p : Fin K × Bool ↦ fun x : S ↦ erasureSlice V i p.2 p.1 x) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ Fintype.linearIndependent_iff.mp h c ?_
    ext x
    by_cases hx : x ∈ S
    · simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hc ⟨x, hx⟩
    · simp [Finset.sum_apply, hs _ _ _ hx]
  simpa [Module.finrank_pi, mul_comm] using hr.fintype_card_le_finrank

/-- With at least one survivor, the ordinary erasure equations alone cost
one further binary register of logical dimension. -/
theorem ErasureKL.two_mul_le (h : ErasureKL r A B V) (hAB : A ≠ B)
    (hv : ErasureIsometry V) (hn : 1 ≤ n) : 2 * K ≤ 2 ^ n := by
  by_cases hK : 2 ≤ K
  · obtain ⟨i, hi⟩ := h.exists_independent hAB hv hK
    simpa [Fintype.card_fun] using erasureSlice_card_le hi Finset.univ (by simp)
  · have : 2 ^ 1 ≤ (2 : ℕ) ^ n := Nat.pow_le_pow_right (by decide) hn
    omega

end TDCSG.Five
