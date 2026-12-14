/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.PrimitiveReadoutBound

/-!
# Coherent mixing and loss through projection

An isotropic subspace for the wrap phase can be used twice.
If the one-step output must remain primitive, adding the three
surviving input rows is already an isometry into the fibre space.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open TDCSG.Physics.ActionReadout

namespace TDCSG.Physics.PrimitiveReadout

variable {X I : Type*} [Fintype X] [Fintype I]

variable {ω : X → ℂ} {c : I → Grid X}

/-- Install a fibre vector at a single mode. -/
def place (t : Fin 5) (v : Space X) : Grid X :=
  WithLp.toLp 2 fun p ↦ if p.1 = t then v p.2 else 0

/-- Action on coefficients at the wrap from mode four to mode zero. -/
def twist (ω : X → ℂ) (v : Space X) : Space X :=
  WithLp.toLp 2 fun a ↦ ω a * v a

private lemma inner_place (s t : Fin 5) (x y : Space X) :
    ⟪place s x, place t y⟫_ℂ = if s = t then ⟪x, y⟫_ℂ else 0 := by
  by_cases h : s = t
  · subst t
    simp [place, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type,
      apply_ite]
  simp [place, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, h,
    apply_ite, Ne.symm h]

omit [Fintype X] in
private lemma step_place (ω : X → ℂ) (t : Fin 5) (x : Space X) :
    step ω (place t x) = place (t + 1) (if t = 4 then twist ω x else x) := by
  ext ⟨j, a⟩
  fin_cases j <;> fin_cases t <;> norm_num [step, place, twist]

/-- Reuse A in modes one and four. Mode two carries the complementary letters. -/
def mix {J : Type*} (u : I → Space X) (v : J → Space X) : I ⊕ J ⊕ I → Grid X :=
  Sum.elim (place 1 ∘ u) (Sum.elim (place 2 ∘ v) (place 4 ∘ u))

omit [Fintype I] in
private lemma code_of_inner (hu : ∀ a, ω a * conj (ω a) = 1)
    (hz : ∀ i a, c i (0, a) = 0) (hc : Orthonormal ℂ c)
    (h1 : ∀ i j, ⟪c i, step ω (c j)⟫_ℂ = 0)
    (h2 : ∀ i j, ⟪c i, step ω (step ω (c j))⟫_ℂ = 0) : Code ω c := by
  classical
  have hs (x y : Grid X) : ⟪step ω x, step ω y⟫_ℂ = ⟪x, y⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun t a ↦ y (t, a) * conj (x (t, a)))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [step, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.sum_univ_five,
      Matrix.cons_val_zero, map_mul, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_mul_mul_comm (ω a), hu]
    ring
  have h1' i j := inner_eq_zero_symm.mp (h1 i j)
  have h2' i j := inner_eq_zero_symm.mp (h2 i j)
  refine ⟨hz, orthonormal_iff_ite.mpr ?_⟩
  rintro ⟨r, i⟩ ⟨s, j⟩
  fin_cases r <;> fin_cases s <;>
    simp [outputs, Function.iterate_succ_apply', hs, h1, h1', h2, h2',
      orthonormal_iff_ite.mp hc]

omit [Fintype I] in
theorem mix_code {J : Type*} {u : I → Space X} {v : J → Space X}
    (hu : ∀ a, ω a * conj (ω a) = 1) (hU : Orthonormal ℂ u) (hV : Orthonormal ℂ v)
    (huv : ∀ i j, ⟪u i, v j⟫_ℂ = 0) (ha : ∀ i j, ⟪u i, twist ω (u j)⟫_ℂ = 0) :
    Code ω (mix u v) := by
  classical
  have hvu i j := inner_eq_zero_symm.mp (huv i j)
  apply code_of_inner hu
  · rintro (i|j|k) a <;> simp [mix, place]
  · rw [orthonormal_iff_ite]
    rintro (i|j|k) (r|s|t) <;>
      simp [mix, inner_place, orthonormal_iff_ite.mp hU, orthonormal_iff_ite.mp hV]
  · rintro (i|j|k) (r|s|t) <;> norm_num [mix, step_place, inner_place, hvu]
  · rintro (i|j|k) (r|s|t) <;> norm_num [mix, step_place, inner_place, huv, ha]

/-- A totally isotropic subspace gives one extra letter per dimension. -/
theorem attain (hu : ∀ a, ω a * conj (ω a) = 1) (A : Submodule ℂ (Space X))
    (ha : ∀ x ∈ A, ∀ y ∈ A, ⟪x, twist ω y⟫_ℂ = 0) :
    ∃ c : Fin (Fintype.card X + Module.finrank ℂ A) → Grid X,
      Code ω c ∧ ∀ i a, c i (3, a) = 0 := by
  let u := A.subtypeₗᵢ ∘ (stdOrthonormalBasis ℂ A)
  let v := Aᗮ.subtypeₗᵢ ∘ (stdOrthonormalBasis ℂ Aᗮ)
  have hc : Code ω (mix u v) := mix_code hu
    (A.subtypeₗᵢ.orthonormal_comp_iff.mpr (stdOrthonormalBasis ℂ A).orthonormal)
    (Aᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr (stdOrthonormalBasis ℂ Aᗮ).orthonormal)
    (fun i j ↦ (Submodule.mem_orthogonal A _).mp ((stdOrthonormalBasis ℂ Aᗮ) j).property _
      ((stdOrthonormalBasis ℂ A) i).property)
    (fun i j ↦ ha _ ((stdOrthonormalBasis ℂ A) i).property _
      ((stdOrthonormalBasis ℂ A) j).property)
  let e : Fin (Fintype.card X + Module.finrank ℂ A) ≃
      Fin (Module.finrank ℂ A) ⊕ Fin (Module.finrank ℂ Aᗮ) ⊕ Fin (Module.finrank ℂ A) :=
    Fintype.equivOfCardEq (by
      have h := A.finrank_add_finrank_orthogonal
      rw [finrank_euclideanSpace] at h
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
  refine ⟨mix u v ∘ e, ⟨fun i ↦ hc.1 (e i), Orthonormal.comp hc.2
    (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e).injective⟩, ?_⟩
  intro i a
  rcases h : e i with (j|j|j) <;> simp [mix, place, h]

/-- Orthogonal projection onto nonconstant modes. -/
def keep (x : Grid X) : Grid X :=
  WithLp.toLp 2 fun p ↦ if p.1 = 0 then 0 else x p

/-- Probability lost to the discarded row, for a normalized input. -/
theorem loss (x : Grid X) : ‖x‖ ^ 2 = ‖keep x‖ ^ 2 + ∑ a, ‖x (0, a)‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, keep, Fintype.sum_prod_type, Fin.sum_univ_five]
  ring

omit [Fintype I] in
theorem keep_iff (v : I → Grid X) (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (keep ∘ v) ↔ ∀ i a, v i (0, a) = 0 := by
  constructor
  · intro hk i a
    have h := loss (v i)
    rw [hv.1 i, show ‖keep (v i)‖ = 1 from hk.1 i] at h
    have hs : ∑ a, ‖v i (0, a)‖ ^ 2 = 0 := by linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hs a
      (Finset.mem_univ _)
    simpa using hz
  intro h
  have he : keep ∘ v = v := by
    ext i ⟨t, a⟩
    by_cases ht : t = 0 <;> simp [keep, ht, h]
  rwa [he]

/-- Requiring *just the one-turn output* to stay primitive already costs
the entire coherent gain. The three surviving input rows add isometrically. -/
theorem Code.one_bound (hc : Code ω c) (hu : ∀ a, ω a * conj (ω a) = 1)
    (h : ∀ i a, step ω (c i) (0, a) = 0) : Fintype.card I ≤ Fintype.card X := by
  classical
  have hz (i : I) (a : X) : c i (4, a) = 0 :=
    (mul_eq_zero.mp (show ω a * c i (4, a) = 0 from h i a)).resolve_left
      (left_ne_zero_of_mul_eq_one (hu a))
  let u (i : I) : Space X := WithLp.toLp 2 fun a ↦ c i (1, a) + c i (2, a) + c i (3, a)
  have ho (r s : Fin 3) (i j : I) := orthonormal_iff_ite.mp hc.2 (r, i) (s, j)
  have hi : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    have h0 := ho 0 0 i j
    have h1 := ho 1 0 i j
    have h2 := ho 0 1 i j
    have h3 := ho 2 0 i j
    have h4 := ho 0 2 i j
    simp [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_five,
      outputs, step, hc.1, hz] at h0 h1 h2 h3 h4
    simp only [u, PiLp.inner_apply, RCLike.inner_apply, map_add, mul_add, add_mul,
      Finset.sum_add_distrib]
    linear_combination h0 + h1 + h2 + h3 + h4
  simpa using hi.linearIndependent.fintype_card_le_finrank

theorem Code.projected_bound (hc : Code ω c) (hu : ∀ a, ω a * conj (ω a) = 1)
    (hk : Joint (keep ∘ outputs ω c)) : Fintype.card I ≤ Fintype.card X :=
  hc.one_bound hu fun i ↦ (keep_iff _ hc.2).mp hk (1, i)

/-- A single nonconstant mode suffices for the full projected capacity. -/
theorem projected_attain (hu : ∀ a, ω a * conj (ω a) = 1) :
    ∃ c : Fin (Fintype.card X) → Grid X, Code ω c ∧ Joint (keep ∘ outputs ω c) := by
  classical
  let u : Fin (Fintype.card X) → Space X :=
    fun i ↦ EuclideanSpace.single ((Fintype.equivFin X).symm i) 1
  have h : Orthonormal ℂ u := EuclideanSpace.orthonormal_single.comp _
    (Fintype.equivFin X).symm.injective
  have hc : Code ω (place 1 ∘ u) := by
    apply code_of_inner hu
    · simp [place]
    · simpa [orthonormal_iff_ite, inner_place] using h
    · norm_num [step_place, inner_place]
    · norm_num [step_place, inner_place]
  refine ⟨_, hc, (keep_iff _ hc.2).mpr ?_⟩
  rintro ⟨r, i⟩ a
  fin_cases r <;> simp [outputs, step, place, Function.iterate_succ_apply']

end TDCSG.Physics.PrimitiveReadout
