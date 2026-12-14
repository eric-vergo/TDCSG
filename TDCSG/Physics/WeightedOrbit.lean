/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Weighted bounds for two cuts of a finite state

The scalar estimate uses only reciprocal moment bounds. An orthonormal family
with common image under a linear map supplies the improvement on one cut.
-/

@[expose] public noncomputable section

namespace TDCSG.Physics.WeightedOrbit

variable {X Y Z I G : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- A slice of nonnegative masses with reciprocal weights on the two cuts. -/
theorem slice (s : X → ℝ) (t : Y → ℝ) (w : X → Y → ℝ) {a h : ℝ}
    (hs : ∀ x, 0 < s x) (ht : ∀ y, 0 < t y)
    (hs₁ : ∑ x, s x ≤ 1) (ht₁ : ∑ y, t y ≤ 1)
    (ha : 0 ≤ a) (hh : 0 < h) (hw : ∀ x y, 0 ≤ w x y)
    (hX : ∀ y, ∑ x, w x y / s x ≤ a)
    (hY : ∀ x, ∑ y, w x y / t y ≤ a / h) :
    (∑ x, ∑ y, w x y) * Real.sqrt h ≤ a := by
  let f (q : X × Y) := w q.1 q.2 / s q.1 * t q.2
  let g (q : X × Y) := w q.1 q.2 / t q.2 * s q.1
  have hf (q : X × Y) : 0 ≤ f q :=
    mul_nonneg (div_nonneg (hw _ _) (hs _).le) (ht _).le
  have hg (q : X × Y) : 0 ≤ g q :=
    mul_nonneg (div_nonneg (hw _ _) (ht _).le) (hs _).le
  have hfg (q : X × Y) : w q.1 q.2 ^ 2 ≤ f q * g q := by
    dsimp [f, g]
    have := hs q.1
    have := ht q.2
    apply le_of_eq
    field_simp
  have h₁ : ∑ q, f q ≤ a := by
    rw [Fintype.sum_prod_type_right]
    calc
      _ = ∑ y, (∑ x, w x y / s x) * t y := by simp [f, Finset.sum_mul]
      _ ≤ ∑ y, a * t y := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_right (hX y) (ht y).le
      _ ≤ a := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right ha ht₁
  have h₂ : ∑ q, g q ≤ a / h := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x, (∑ y, w x y / t y) * s x := by simp [g, Finset.sum_mul]
      _ ≤ ∑ x, a / h * s x := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_right (hY x) (hs x).le
      _ ≤ a / h := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (div_nonneg ha hh.le) hs₁
  have hsq := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun q _ ↦ hf q) (fun q _ ↦ hg q) (fun q _ ↦ hfg q)
  rw [Fintype.sum_prod_type] at hsq
  refine (sq_le_sq₀ (mul_nonneg (Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ hw x y) (Real.sqrt_nonneg _)) ha).mp ?_
  rw [mul_pow, Real.sq_sqrt hh.le]
  calc
    _ ≤ (a * (a / h)) * h := mul_le_mul_of_nonneg_right
      (hsq.trans (mul_le_mul h₁ h₂ (Finset.sum_nonneg fun q _ ↦ hg q) ha)) hh.le
    _ = _ := by field_simp

/-- For a normalized postselected state, the logical dimension times the
success probability and the square root of the orbit size fits in the remaining register. -/
theorem postselection (s : X → ℝ) (t : Y → ℝ) (w : Z → X → Y → ℝ) {K p h : ℝ}
    (hs : ∀ x, 0 < s x) (ht : ∀ y, 0 < t y)
    (hs₁ : ∑ x, s x ≤ 1) (ht₁ : ∑ y, t y ≤ 1)
    (hK : 0 < K) (hp : 0 < p) (hh : 0 < h)
    (hw : ∀ z x y, 0 ≤ w z x y) (hn : ∑ z, ∑ x, ∑ y, w z x y = 1)
    (hX : ∀ z y, ∑ x, w z x y / s x ≤ 1 / (K * p))
    (hY : ∀ z x, ∑ y, w z x y / t y ≤ 1 / (K * p) / h) :
    K * p * Real.sqrt h ≤ Fintype.card Z := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun z _ ↦
    slice s t (w z) hs ht hs₁ ht₁ (by positivity : 0 ≤ 1 / (K * p)) hh (hw z) (hX z) (hY z)
  rw [← Finset.sum_mul, hn, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_div_assoc, mul_one] at hsum
  rw [mul_comm]
  exact (le_div_iff₀ (mul_pos hK hp)).mp hsum

/-- A stabilizer in the last register reduces the gain on its own slice. -/
theorem variableOrbit (s : X → ℝ) (t : Y → ℝ) (w : Z → X → Y → ℝ) (h : Z → ℝ) {K p : ℝ}
    (hs : ∀ x, 0 < s x) (ht : ∀ y, 0 < t y)
    (hs₁ : ∑ x, s x ≤ 1) (ht₁ : ∑ y, t y ≤ 1)
    (hK : 0 < K) (hp : 0 < p) (hh : ∀ z, 0 < h z)
    (hw : ∀ z x y, 0 ≤ w z x y) (hn : ∑ z, ∑ x, ∑ y, w z x y = 1)
    (hX : ∀ z y, ∑ x, w z x y / s x ≤ 1 / (K * p))
    (hY : ∀ z x, ∑ y, w z x y / t y ≤ 1 / (K * p) / h z) :
    K * p ≤ ∑ z, 1 / Real.sqrt (h z) := by
  calc
    _ = ∑ z, (∑ x, ∑ y, w z x y) * (K * p) := by rw [← Finset.sum_mul, hn, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have hm := slice s t (w z) hs ht hs₁ ht₁ (by positivity : 0 ≤ 1 / (K * p))
        (hh z) (hw z) (hX z) (hY z)
      apply (le_div_iff₀ (Real.sqrt_pos.mpr (hh z))).mpr
      rw [mul_right_comm]
      exact (le_div_iff₀ (mul_pos hK hp)).mp hm

variable [Fintype I] [Fintype G] [Nonempty G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Squared norm after scaling each row block by the inverse square root
of its weight. The weights will be strictly positive on the retained support. -/
def weightedSq (s : X → ℝ) (u : X → I → ℂ) : ℝ :=
  ∑ x, (∑ i, ‖u x i‖ ^ 2) / s x

/-- Orthogonal translates with the same image improve the single-column
bound by the size of the family. -/
theorem commonImage (M : E →ₗ[ℂ] (X → I → ℂ)) (s : X → ℝ) {a : ℝ}
    (hM : ∀ v, weightedSq s (M v) ≤ a * ‖v‖ ^ 2)
    (v : G → E) (hv : Orthonormal ℂ v)
    (u : X → I → ℂ) (hu : ∀ g, M (v g) = u) :
    weightedSq s u ≤ a / Fintype.card G := by
  classical
  have hn : ‖∑ g, v g‖ ^ 2 = (Fintype.card G : ℝ) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
    simp [inner_sum, orthonormal_iff_ite.mp hv]
  have hsum := hM (∑ g, v g)
  rw [map_sum, hn] at hsum
  simp_rw [hu, Finset.sum_const, Finset.card_univ] at hsum
  have hscale : weightedSq s (Fintype.card G • u) =
      (Fintype.card G : ℝ) ^ 2 * weightedSq s u := by
    simp [weightedSq, nsmul_eq_mul, mul_pow, Finset.mul_sum, ← mul_div_assoc]
  rw [hscale] at hsum
  have hc : 0 < (Fintype.card G : ℝ) := by positivity
  apply (le_div_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ hc
  convert hsum using 1
  ring

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- The same coefficients appear in both flattenings. Only the second
requires an orthonormal family of preimages per column. -/
theorem operatorBound (s : X → ℝ) (t : Y → ℝ) (w : Z → X → Y → I → ℂ) {K p : ℝ}
    (hs : ∀ x, 0 < s x) (ht : ∀ y, 0 < t y)
    (hs₁ : ∑ x, s x ≤ 1) (ht₁ : ∑ y, t y ≤ 1)
    (hK : 0 < K) (hp : 0 < p)
    (hn : ∑ z, ∑ x, ∑ y, ∑ i, ‖w z x y i‖ ^ 2 = 1)
    (M : D →ₗ[ℂ] (X → I → ℂ)) (N : E →ₗ[ℂ] (Y → I → ℂ))
    (hM : ∀ v, weightedSq s (M v) ≤ 1 / (K * p) * ‖v‖ ^ 2)
    (hN : ∀ v, weightedSq t (N v) ≤ 1 / (K * p) * ‖v‖ ^ 2)
    (hX : ∀ z y, ∃ v, ‖v‖ = 1 ∧ M v = fun x ↦ w z x y)
    (hY : ∀ z x, ∃ v : G → E, Orthonormal ℂ v ∧ ∀ g, N (v g) = w z x) :
    K * p * Real.sqrt (Fintype.card G) ≤ Fintype.card Z := by
  refine postselection s t (fun z x y ↦ ∑ i, ‖w z x y i‖ ^ 2)
    hs ht hs₁ ht₁ hK hp (by positivity) (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _) hn ?_ ?_
  · intro z y
    obtain ⟨v, hv, he⟩ := hX z y
    have h := hM v
    rw [hv, one_pow, mul_one, he] at h
    exact h
  · intro z x
    obtain ⟨v, hv, he⟩ := hY z x
    exact commonImage N t hN v hv (w z x) he

end TDCSG.Physics.WeightedOrbit
