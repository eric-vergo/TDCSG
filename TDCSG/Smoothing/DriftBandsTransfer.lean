/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.DetunedLoss

/-!
# Transporting complete finite words of a closed rotation gate
-/

@[expose] public section

namespace TDCSG.Smoothing.DriftBands

open DetunedLoss

open DriftIndices SlowResonance Walls.DeletedPulse Walls.PulseDuration

variable {δ ε : ℝ} {L N p t : ℕ}

/-- For signed tick gaps preserve rise-to-fall weak comparisons and
rise-to-rise strict comparisons. A fall-to-fall comparison has the latter form too. -/
def SameCuts (δ ε : ℝ) (L p : ℕ) : Prop :=
  ∀ d k : ℤ, |d| < L →
    (25 * d * δ ≤ 8 * ((p : ℝ) * (25 * k + 9) - 25 * d) ↔
      25 * d * ε ≤ 8 * ((p : ℝ) * (25 * k + 9) - 25 * d)) ∧
    (25 * d * δ < 8 * ((p : ℝ) * (25 * k) - 25 * d) ↔
      25 * d * ε < 8 * ((p : ℝ) * (25 * k) - 25 * d))

theorem SameCuts.symm (h : SameCuts δ ε L p) : SameCuts ε δ L p :=
  fun d k hd ↦ ⟨(h d k hd).1.symm, (h d k hd).2.symm⟩

theorem SameCuts.mono (h : SameCuts δ ε N p) (hl : L ≤ N) : SameCuts δ ε L p :=
  fun d k hd ↦ h d k (by omega)

private def bound (b : Bool) (x y : ℝ) : Prop := if b then x ≤ y else x < y

private theorem meet (a b : ℕ → ℝ) (w : ℕ → Bool) :
    (∃ x : ℝ, ∀ i < L, bound (w i) (a i) x ∧ bound (w i) x (b i)) ↔
    ∀ i < L, ∀ j < L, bound (w i && w j) (a i) (b j) := by
  constructor
  · rintro ⟨x, hx⟩ i hi j hj
    have h := (hx i hi).1
    have g := (hx j hj).2
    cases h₁ : w i <;> cases h₂ : w j <;>
      simp [bound, h₁, h₂] at h g ⊢ <;> linarith
  intro h
  by_cases hl : L = 0
  · exact ⟨0, by simp [hl]⟩
  have hne := Finset.nonempty_range_iff.mpr hl
  obtain ⟨u, hu, ha⟩ := Finset.exists_max_image _ a hne
  obtain ⟨v, hv, hb⟩ := Finset.exists_min_image _ b hne
  refine ⟨(a u + b v) / 2, fun i hi ↦ ?_⟩
  have ha' := ha i (Finset.mem_range.mpr hi)
  have hb' := hb i (Finset.mem_range.mpr hi)
  have h₁ := h i hi v (Finset.mem_range.mp hv)
  have h₂ := h u (Finset.mem_range.mp hu) i hi
  cases e : w i
  · simp [bound, e] at h₁ h₂ ⊢
    constructor <;> linarith
  simp [bound, e] at h₁ h₂ ⊢
  constructor
  · split at h₁ <;> linarith
  split at h₂ <;> linarith

private noncomputable def edge (p i : ℕ) (δ : ℝ) (k : ℤ) : ℝ :=
  p * (k : ℝ) - 25 * i * (1 + δ / 8)

private def low (k : ℤ) (b : Bool) : ℤ := if b then 25 * k else 25 * k + 9
private def high (k : ℤ) (b : Bool) : ℤ := if b then 25 * k + 9 else 25 * (k + 1)

private theorem locate (hp : 0 < p) (x : ℝ) (δ : ℝ) (i : ℕ) (b : Bool) :
    signal (9 / 25) x δ p i = b ↔
    ∃ k, bound b (edge p i δ (low k b)) (25 * x) ∧
      bound b (25 * x) (edge p i δ (high k b)) := by
  let z := (x + i * (1 + δ / 8)) / p
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hz : z * p = x + i * (1 + δ / 8) := div_mul_cancel₀ _ hp'.ne'
  change decide (Int.fract z ≤ (9 : ℝ) / 25) = b ↔ _
  constructor
  · intro h
    refine ⟨⌊z⌋, ?_⟩
    have he : Int.fract z * p + ↑⌊z⌋ * p = x + i * (1 + δ / 8) := by
      rw [← add_mul, Int.fract_add_floor, hz]
    have h₁ := mul_nonneg (Int.fract_nonneg z) hp'.le
    have h₂ := mul_lt_mul_of_pos_right (Int.fract_lt_one z) hp'
    cases b <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le] at h <;>
      simp [low, high, bound, edge]
    · have := mul_lt_mul_of_pos_right h hp'
      constructor <;> linarith
    have := mul_le_mul_of_nonneg_right h hp'.le
    constructor <;> linarith
  rintro ⟨k, ha, hb⟩
  have hf : Int.fract z = z - k := by
    rw [← (Int.fract_eq_self (a := z - (k : ℝ))).mpr (by
      rw [sub_nonneg, sub_lt_iff_lt_add, ← mul_le_mul_iff_left₀ hp',
        ← mul_lt_mul_iff_left₀ hp', hz]
      cases b <;> simp [low, high, bound, edge] at ha hb <;> constructor <;> linarith)]
    simp
  rw [hf]
  cases b <;> simp [low, high, bound, edge] at ha hb <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le]
  · rw [← mul_lt_mul_iff_left₀ hp', sub_mul, hz]
    linarith
  rw [← mul_le_mul_iff_left₀ hp', sub_mul, hz]
  linarith

private theorem pair (h : SameCuts δ ε L p) {i j : ℕ} (hi : i < L) (hj : j < L)
    (k l : ℤ) (a b : Bool) :
    bound (a && b) (edge p i δ (low k a)) (edge p j δ (high l b)) ↔
    bound (a && b) (edge p i ε (low k a)) (edge p j ε (high l b)) := by
  have hij : |(j : ℤ) - i| < L := by rw [abs_lt]; omega
  have hji : |(i : ℤ) - j| < L := by rw [abs_lt]; omega
  cases a <;> cases b <;> simp only [bound, low, high, edge, Bool.and_self,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true] <;> push_cast
  · have g := (h (i - j) (k - (l + 1)) hji).1
    push_cast at g
    rw [← not_le, ← not_le (a := _ - 25 * (j : ℝ) * (1 + ε / 8))]
    apply not_congr
    refine Iff.trans ?_ (g.trans ?_) <;> constructor <;> intro e <;> linarith
  · have g := (h (j - i) (l - k) hij).2
    push_cast at g
    refine Iff.trans ?_ (g.trans ?_) <;> constructor <;> intro e <;> linarith
  · have g := (h (j - i) (l + 1 - k) hij).2
    push_cast at g
    refine Iff.trans ?_ (g.trans ?_) <;> constructor <;> intro e <;> linarith
  have g := (h (j - i) (l - k) hij).1
  push_cast at g
  refine Iff.trans ?_ (g.trans ?_) <;> constructor <;> intro e <;> linarith

private theorem move (hp : 0 < p) (h : SameCuts δ ε L p) (w : ℕ → Bool)
    (hw : ∃ x, ∀ i < L, signal (9 / 25) x δ p i = w i) :
    ∃ x, ∀ i < L, signal (9 / 25) x ε p i = w i := by
  obtain ⟨x, hx⟩ := hw
  have hk (i : ℕ) : ∃ k, i < L →
      bound (w i) (edge p i δ (low k (w i))) (25 * x) ∧
      bound (w i) (25 * x) (edge p i δ (high k (w i))) := by
    by_cases hi : i < L
    · obtain ⟨k, e⟩ := (locate hp x δ i (w i)).mp (hx i hi)
      exact ⟨k, fun _ ↦ e⟩
    exact ⟨0, fun hi' ↦ (hi hi').elim⟩
  choose k hk using hk
  let a := fun d i ↦ edge p i d (low (k i) (w i))
  let b := fun d i ↦ edge p i d (high (k i) (w i))
  have hall := (meet (L := L) (a δ) (b δ) w).mp ⟨25 * x, hk⟩
  obtain ⟨y, hy⟩ := (meet (L := L) (a ε) (b ε) w).mpr
    (fun i hi j hj ↦ (pair h hi hj (k i) (k j) (w i) (w j)).mp (hall i hi j hj))
  refine ⟨y / 25, fun i hi ↦ (locate hp _ _ _ _).mpr ⟨k i, ?_⟩⟩
  rw [show 25 * (y / 25) = y by ring]
  exact hy i hi

/-- Equality of the complete word sets on a window, including words attained at a
single phase. A phase matching the new drift can depend on the word. -/
theorem words_iff (hp : 0 < p) (h : SameCuts δ ε L p) (w : ℕ → Bool) :
    (∃ x, ∀ i < L, signal (9 / 25) x δ p i = w i) ↔
      ∃ x, ∀ i < L, signal (9 / 25) x ε p i = w i :=
  ⟨move hp h w, move hp h.symm w⟩

private theorem lost_move (hδ : |δ| ≤ 1) (hε : |ε| ≤ 1)
    (h₄ : SameCuts δ ε L 4) (h₈ : SameCuts δ ε L 8) (h : lost δ L t) :
    lost ε L t := by
  obtain ⟨x, y, d, e, z, hd, he, hx, hy⟩ := h
  have a := logistic (w := 9 / 25) (by norm_num) (by norm_num) hδ x y
  obtain ⟨u, hu⟩ := (words_iff (by decide) h₄ (short δ x)).mp
    ⟨x, fun i _ ↦ congrFun a.1.symm i⟩
  obtain ⟨v, hv⟩ := (words_iff (by decide) h₈ (long δ y)).mp
    ⟨y, fun i _ ↦ congrFun a.2.symm i⟩
  have b := logistic (w := 9 / 25) (by norm_num) (by norm_num) hε u v
  have eq (f g : ℕ → Bool) (d : ℕ) (hg : ∀ i < L, f i = g i) :
      errors (L - 1) (dropTick d f) z = errors (L - 1) (dropTick d g) z := by
    unfold errors
    congr 1
    apply Finset.filter_congr
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [dropTick, Function.comp_apply]
    rw [hg _ (show tick d i < L by unfold tick; split <;> omega)]
  refine ⟨u, v, d, e, z, hd, he, ?_, ?_⟩
  · rw [short, b.1, eq _ _ d hu]
    exact hx
  rw [long, b.2, eq _ _ e hv]
  exact hy

/-- The two gate tests preserve ambiguity at every substitution budget, even
with independent loss indices. -/
theorem lost_iff (hδ : |δ| ≤ 1) (hε : |ε| ≤ 1) (h₄ : SameCuts δ ε L 4)
    (h₈ : SameCuts δ ε L 8) (t : ℕ) : lost δ L t ↔ lost ε L t :=
  ⟨lost_move hδ hε h₄ h₈, lost_move hε hδ h₄.symm h₈.symm⟩

end TDCSG.Smoothing.DriftBands
