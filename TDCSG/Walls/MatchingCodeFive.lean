/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MatchingCodeOrdinary

/-!
# Necessary tests on five registers

After selecting two erased symbols, we use the all-equal projector or a
permutation on the six arrangements of three distinct surviving letters.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace TDCSG.MatchingCode.Five

abbrev Column := Bool → ℂ

/-- Necessary entries of a scalar matrix. The other coherence is unnecessary
for the obstruction, even when the relative operator is not self-adjoint. -/
def ScalarForm (M : Bool → Bool → ℂ) : Prop :=
  M false false = M true true ∧ M false true = 0

def gram (x : Column) (b c : Bool) : ℂ := conj (x b) * x c

variable {α : Type*}

abbrev Code (α : Type*) := (Fin 5 → α) → Column

/-- Select the first two erased entries in any order of the slots. -/
def test (V : Code α) (σ : Equiv.Perm (Fin 5)) (a b c d e : α) : Column :=
  V (![a, b, c, d, e] ∘ σ)

/-- The restricted scalar tests on the equal and all-distinct survivor sectors. -/
structure Tests (V : Code α) : Prop where
  equal : ∀ σ a b c, ScalarForm (gram (test V σ a b c c c))
  distinct : ∀ σ a b c d e, c ≠ d → c ≠ e → d ≠ e → ∀ π : Equiv.Perm Color,
    ScalarForm (fun i j ↦ ∑ r : Row,
      let f := ![c, d, e]
      let g := fun k ↦ f (read r k)
      conj (test V σ a b (g 0) (g 1) (g 2) i) *
        test V σ a b (f (π (read r 0))) (f (π (read r 1))) (f (π (read r 2))) j)

/-- A qubit cannot have any nonzero amplitude under these tests. -/
def Obstruction (α : Type*) : Prop := ∀ V : Code α, Tests V → ∀ x, V x = 0

theorem zero_of_rank_one {x : Column} (h : ScalarForm (gram x)) : x = 0 := by
  rcases h with ⟨hd, ho⟩
  unfold gram at *
  simp only [mul_eq_zero, map_eq_zero] at ho
  rcases ho with h | h
  · rw [h, map_zero, zero_mul, eq_comm] at hd
    simp only [mul_eq_zero, map_eq_zero, or_self] at hd
    funext b
    cases b <;> assumption
  · rw [h, mul_zero] at hd
    simp only [mul_eq_zero, map_eq_zero, or_self] at hd
    funext b
    cases b <;> assumption

private def block (a b c d e f u v w x y z : Column) (i j : Bool) : ℂ :=
  (conj (d i) * x j + conj (e i) * y j + conj (f i) * z j) +
  (conj (a i) * u j + conj (b i) * v j + conj (c i) * w j)

/-- The sum of three rank-one forms is scalar. -/
def Triple (a b c : Column) : Prop :=
  ScalarForm (fun i j ↦ gram a i j + gram b i j + gram c i j)

private theorem sector (a b c d e f : Column)
    (h₁ : ScalarForm (block a b c d e f a b c d e f))
    (h₂ : ScalarForm (block a b c d e f b c a e f d))
    (h₃ : ScalarForm (block a b c d e f c a b f d e))
    (h₄ : ScalarForm (block a b c d e f d f e a c b))
    (h₅ : ScalarForm (block a b c d e f e d f b a c))
    (h₆ : ScalarForm (block a b c d e f f e d c b a)) :
    a + b + c = 0 ∧ Triple (a - f) (b - e) (c - d) := by
  unfold ScalarForm block at h₁ h₂ h₃ h₄ h₅ h₆
  have hs : a + b + c + (d + e + f) = 0 := by
    apply zero_of_rank_one
    unfold ScalarForm gram
    simp only [Pi.add_apply, map_add]
    constructor
    · linear_combination h₁.1 + h₂.1 + h₃.1 + h₄.1 + h₅.1 + h₆.1
    · linear_combination h₁.2 + h₂.2 + h₃.2 + h₄.2 + h₅.2 + h₆.2
  have ht : a + b + c - (d + e + f) = 0 := by
    apply zero_of_rank_one
    unfold ScalarForm gram
    simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub]
    constructor
    · linear_combination h₁.1 + h₂.1 + h₃.1 - h₄.1 - h₅.1 - h₆.1
    · linear_combination h₁.2 + h₂.2 + h₃.2 - h₄.2 - h₅.2 - h₆.2
  constructor
  · funext i
    have he := congrFun hs i
    have hf := congrFun ht i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at he hf ⊢
    linear_combination (he + hf) / 2
  · unfold Triple ScalarForm gram
    simp only [Pi.sub_apply, map_sub]
    constructor
    · linear_combination h₁.1 - h₆.1
    · linear_combination h₁.2 - h₆.2

variable {V : Code α}

/-- The cyclic sum and the contrast of the first and third symbol. -/
theorem Tests.sector (h : Tests V) (σ : Equiv.Perm (Fin 5)) (a b c d e : α)
    (h₁ : c ≠ d) (h₂ : c ≠ e) (h₃ : d ≠ e) :
    test V σ a b c d e + test V σ a b d e c + test V σ a b e c d = 0 ∧
    Triple (test V σ a b c d e - test V σ a b e d c)
      (test V σ a b d e c - test V σ a b d c e)
      (test V σ a b e c d - test V σ a b c e d) := by
  apply Five.sector
  all_goals
    have H (r : Row) := h.distinct σ a b c d e h₁ h₂ h₃
      (Equiv.ofBijective _ (read_bijective r))
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three] at H
  · exact H (false, 0)
  · exact H (false, 1)
  · exact H (false, 2)
  · exact H (true, 0)
  · exact H (true, 1)
  · exact H (true, 2)

def order (p : Fin 5 → Fin 5) (hp : Function.Injective p) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)

theorem reindex (σ : Equiv.Perm (Fin 5)) (p : Fin 5 → Fin 5) (hp : Function.Injective p)
    (a b c d e : α) :
    test V (σ.trans (order p hp)) a b c d e =
      let f := ![a, b, c, d, e]
      test V σ (f (p 0)) (f (p 1)) (f (p 2)) (f (p 3)) (f (p 4)) := by
  unfold test
  congr 1
  funext i
  simp only [Function.comp_apply, Equiv.trans_apply, order, Equiv.ofBijective_apply]
  generalize σ i = k
  fin_cases k <;> rfl

theorem Tests.cycle (h : Tests V) (σ : Equiv.Perm (Fin 5)) (a b c d e : α)
    (h₁ : c ≠ d) (h₂ : c ≠ e) (h₃ : d ≠ e) :
    test V σ a b c d e + test V σ a b d e c + test V σ a b e c d = 0 :=
  (h.sector σ a b c d e h₁ h₂ h₃).1

local macro "perm5" p:term:max : term =>
  `(order $p (by unfold Function.Injective; decide +kernel))

/-- The four three-cycles already force invariance under a double transposition. -/
theorem Tests.double (h : Tests V) (σ : Equiv.Perm (Fin 5)) (a b c d e : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    test V σ a b c d e = test V σ b a d c e := by
  have h₁ := h.cycle (σ.trans (perm5 ![2, 3, 4, 0, 1])) c e a d b had hab hbd.symm
  have h₂ := h.cycle (σ.trans (perm5 ![2, 3, 0, 4, 1])) d e a c b hac hab hbc.symm
  have h₃ := h.cycle (σ.trans (perm5 ![2, 0, 3, 4, 1])) b e a c d hac had hcd
  have h₄ := h.cycle (σ.trans (perm5 ![0, 2, 3, 4, 1])) a e b c d hbc hbd hcd
  funext i
  have e₁ := congrFun h₁ i
  have e₂ := congrFun h₂ i
  have e₃ := congrFun h₃ i
  have e₄ := congrFun h₄ i
  simp only [reindex, Matrix.cons_val, Pi.add_apply, Pi.zero_apply] at e₁ e₂ e₃ e₄
  linear_combination (e₄ + e₃ - e₂ - e₁) / 2

end TDCSG.MatchingCode.Five
