/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tensor.LaminarPowerDimension

/-!
# Loss of mass at a cut with identical diagonal blocks

A permutation overlap counts crossing words fixed by the permutation.
Consequently the relative loss of squared Frobenius norm is exactly the
fraction of word space spanned by the prescribed fixed vectors.
-/

@[expose] public section

namespace TDCSG.Tensor.Laminar.Power

open Finset

noncomputable section

open Equiv Module WithLp
open scoped InnerProductSpace

variable {I K F A B : Type*} {D : F → Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B] [Fintype K] [Fintype F] [∀ i, Fintype (D i)]
  {Y : (∀ i, D i) → ℂ} {U : Set F} {row : A × K → Side D U} {col : B × K → Side D Uᶜ}

/-- Repeated copies of a single array. -/
def copies (I : Type*) [Fintype I] {X : Type*} (Y : X → ℂ) := product fun _ : I ↦ Y

open Classical in
omit [Fintype K] in
private theorem overlap [Finite K] (h : Blocks (flatten Y U) row col) (g : Perm I) :
    ⟪euclid _ (copies I Y), euclid _ (slots D U g (copies I Y))⟫_ℂ =
      (Fintype.card (I → A × B) : ℂ) * LinearMap.trace ℂ _ (words I K g) := by
  let := Fintype.ofFinite K
  let e := fun z : (I → A × B) × (I → K) ↦ fun i ↦
    merge (D := D) U (row ((z.1 i).1, z.2 i)) (col ((z.1 i).2, z.2 i))
  have hr (z i) : (fun j : U ↦ e z i j) = row ((z.1 i).1, z.2 i) := by
    funext j
    exact dite_eq_left j.property
  have hc (z i) : (fun j : ↥Uᶜ ↦ e z i j) = col ((z.1 i).2, z.2 i) := by
    funext j
    exact dite_eq_right j.property
  have hin : Function.Injective e := by
    intro z z' he
    have h₁ (i) := Prod.mk.inj (h.row_inj ((hr z i).symm.trans (he ▸ hr z' i)))
    have h₂ (i) := Prod.mk.inj (h.col_inj ((hc z i).symm.trans (he ▸ hc z' i)))
    exact Prod.ext (funext fun i ↦ Prod.ext (h₁ i).1 (h₂ i).1) (funext fun i ↦ (h₁ i).2)
  have hs (x) (hn : copies I Y x ≠ 0) : x ∈ Set.range e := by
    have hm (i) : merge (D := D) U (fun j ↦ x i j) (fun j ↦ x i j) = x i := by
      funext j
      by_cases hj : j ∈ U <;> simp [merge, hj]
    have ht (i) : flatten Y U (fun j ↦ x i j) (fun j ↦ x i j) ≠ 0 := by
      change Y _ ≠ 0
      rw [hm]
      exact prod_ne_zero_iff.mp hn i (mem_univ _)
    choose a b k ha hb using fun i ↦ h.support _ _ (ht i)
    exact ⟨(fun i ↦ (a i, b i), k), funext fun i ↦ by simp only [e, ha, hb, hm]⟩
  have ht (z : (I → A × B) × (I → K)) : copies I Y (e z) = 1 :=
    prod_eq_one fun _ _ ↦ h.entry _ _ _
  have hp (z : (I → A × B) × (I → K)) :
      slots D U g (copies I Y) (e z) = if z.2 ∘ g = z.2 then 1 else 0 := by
    have hx (i) : shuffle U g (e z) i = merge (D := D) U
        (row ((z.1 (g i)).1, z.2 (g i))) (col ((z.1 i).2, z.2 i)) := by
      funext j
      by_cases hj : j ∈ U <;> simp [e, shuffle, merge, hj]
    change (∏ i, Y (shuffle U g (e z) i)) = _
    have he (i) : Y (shuffle U g (e z) i) = if z.2 (g i) = z.2 i then 1 else 0 := by
      rw [hx]
      exact h.minor _ _ _ _
    simp only [he, Fintype.prod_ite_zero, prod_const_one, funext_iff, Function.comp_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  let f (z : (I → A × B) × (I → K)) := if z.2 ∘ g = z.2 then (1 : ℂ) else 0
  have heq : ∑ z, f z = ∑ x, slots D U g (copies I Y) x * star (copies I Y x) :=
    Fintype.sum_of_injective e hin f _ (fun x hx ↦ by
      rw [show copies I Y x = 0 from by_contra fun hn ↦ hx (hs _ hn)]
      simp) (fun z ↦ by rw [ht, hp, star_one, mul_one])
  change ∑ x, slots D U g (copies I Y) x * star (copies I Y x) = _
  rw [← heq, Fintype.sum_prod_type, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (I → K))]
  dsimp only [f]
  simp only [Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun i _ ↦ ?_
  change _ = (Pi.single i 1 : (I → K) → ℂ) (i ∘ g)
  rw [Pi.single_apply]

private theorem words_unitary : IsUnitary (words I K) (euclid _) := by
  intro g x y
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  let e : Perm (I → K) := ⟨fun f ↦ f ∘ g, fun f ↦ f ∘ g.symm,
    fun f ↦ funext fun i ↦ by simp, fun f ↦ funext fun i ↦ by simp⟩
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

open Classical in
omit [Fintype K] in
/-- Exact loss on a single cut, including any internal multiplicities. -/
theorem loss [Finite K] (h : Blocks (flatten Y U) row col) (l r : ℕ) :
    size (copies I Y - localTest D U l r (copies I Y)) ^ 2 =
      (Fintype.card (I → A × B) : ℝ) *
        finrank ℂ (bad (colors I l r) (words I K)) := by
  let := Fintype.ofFinite K
  let c := (exists_certificate (colors I l r)).choose
  have hc : Certificate (colors I l r) c := (exists_certificate _).choose_spec
  let W := (bad (colors I l r) (slots D U)).map (euclid _).toLinearMap
  let y := copies I Y
  have ht : LinearMap.IsProj (bad (colors I l r) (words I K)) (1 - test c (words I K)) := by
    refine ⟨fun x ↦ hc.sub_mem _ x, fun x hx ↦ ?_⟩
    change x - test c (words I K) x = x
    rw [hc.kill _ words_unitary hx, sub_zero]
  have he : euclid _ (y - localTest D U l r y) = W.starProjection (euclid _ y) := by
    change euclid _ (y - test c (slots D U) y) = _
    rw [map_sub, hc.projection _ (slots_unitary U), Submodule.starProjection_orthogonal,
      sub_apply, ContinuousLinearMap.id_apply, sub_sub_cancel]
  have hm := Submodule.starProjection_inner_eq_zero (euclid _ y) _
    (W.starProjection_apply_mem (euclid _ y))
  rw [inner_sub_left, sub_eq_zero, ← he, inner_self_eq_norm_sq_to_K] at hm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
    ← ht.trace]
  change (‖euclid _ (y - localTest D U l r y)‖ : ℂ) ^ 2 = _
  refine hm.symm.trans ?_
  change ⟪euclid _ y, euclid _ (y - test c (slots D U) y)⟫_ℂ = _
  rw [test_apply, sub_sub_cancel, test, sub_sub_cancel]
  simp only [map_smul, map_sum,
    inner_smul_right, inner_sum, smul_eq_mul]
  simp_rw [show ∀ g : Perm I, ⟪euclid _ y, euclid _ (slots D U g y)⟫_ℂ = _ from overlap h]
  simp only [mul_sum, mul_left_comm]

end

end TDCSG.Tensor.Laminar.Power
