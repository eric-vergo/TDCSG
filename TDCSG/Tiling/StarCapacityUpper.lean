/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Tiling.StarCapacityBasic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Upper bounds from fiber rank and separation -/

@[expose] public noncomputable section

open scoped ComplexConjugate
open TDCSG.Physics.Code TDCSG.Tiling.Distance Matrix

namespace TDCSG.Tiling.StarCapacity

variable {d k : ℕ} {V : Fin k → (Fin (d + 1) → Bool) → ℂ}

private theorem scalar_matrix {ι : Type} [DecidableEq ι] (A : Matrix ι ι ℂ)
    (h : Scalar A) : ∃ c : ℂ, A = c • 1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, Matrix.ext fun i j ↦ ?_⟩
  rw [hc i j]
  by_cases hij : i = j <;> simp [hij]

private theorem Supported.fiber_gram (h : Supported V)
    (hc : IsCode V) (hd : ∀ x, Detects V {x}) (t : Fin (d + 1)) :
    ∃ c : ℂ, (fiber V t)ᴴ * fiber V t = c • 1 := by
  apply scalar_matrix
  obtain ⟨c, he⟩ := h.scalar_fiber hc hd t
  refine ⟨c, fun i j ↦ ?_⟩
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def] using he i j

private theorem zero_of_gram_zero {ι : Type*} (A : Matrix Bool ι ℂ)
    (h : Aᴴ * A = 0) : A = 0 := by
  ext b i
  have he := congrFun (congrFun h i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    Matrix.zero_apply, Fintype.sum_bool, mul_comm (conj (A _ _)), Complex.mul_conj,
    ← Complex.ofReal_add, Complex.ofReal_eq_zero] at he
  have h₁ : Complex.normSq (A true i) = 0 := by
    linarith [Complex.normSq_nonneg (A true i), Complex.normSq_nonneg (A false i)]
  have h₂ : Complex.normSq (A false i) = 0 := by linarith
  cases b
  · exact Complex.normSq_eq_zero.mp h₂
  · exact Complex.normSq_eq_zero.mp h₁

/-- The dimension is bounded by the number of free-bit values in one fiber. -/
theorem Supported.dim_le (h : Supported V) (hc : IsCode V)
    (hd : ∀ x, Detects V {x}) : k ≤ 2 := by
  by_cases hk : k = 0
  · omega
  let i : Fin k := ⟨0, by omega⟩
  have hn : ∃ t : Fin (d + 1), fiber V t ≠ 0 := by
    by_contra! hz
    have := hc i i
    rw [h.overlap_eq] at this
    simp [hz] at this
  obtain ⟨t, hn⟩ := hn
  obtain ⟨c, he⟩ := h.fiber_gram hc hd t
  have hne : c ≠ 0 := by
    rintro rfl
    exact hn (zero_of_gram_zero _ (by simpa using he))
  have hr := (rank_mul_le_right ((fiber V t)ᴴ) (fiber V t)).trans
    (rank_le_card_height (fiber V t))
  rw [he, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hne),
    rank_one, Fintype.card_fin, Fintype.card_bool] at hr
  exact hr

section Qubit

variable {U : Fin 2 → (Fin (d + 1) → Bool) → ℂ}

private theorem reverse_gram (A : Matrix Bool (Fin 2) ℂ) {c : ℂ}
    (he : Aᴴ * A = c • 1) : A * Aᴴ = c • 1 := by
  by_cases hz : c = 0
  · have hA := zero_of_gram_zero A (by simpa [hz] using he)
    simp [hA, hz]
  have h₁ : (c⁻¹ • Aᴴ) * A = 1 := by
    rw [Matrix.smul_mul, he, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have h₂ := (Matrix.mul_eq_one_comm_of_card_eq (Fin 2) Bool ℂ
    (by simp : Fintype.card (Fin 2) = Fintype.card Bool)).mp h₁
  rw [Matrix.mul_smul] at h₂
  calc
    A * Aᴴ = c • (c⁻¹ • (A * Aᴴ)) := by rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
    _ = c • 1 := by rw [h₂]

/-- Each pair of neighboring nonzero fibers is proportional. -/
theorem Supported.adjacent (h : Supported U) (hc : IsCode U)
    (hd : ∀ x, Detects U {x}) (x : Fin d) (hx : fiber U x.castSucc ≠ 0) :
    ∃ z : ℂ, fiber U x.succ = z • fiber U x.castSucc := by
  let A := fiber U x.castSucc
  let B := fiber U x.succ
  obtain ⟨c, he : Aᴴ * A = c • 1⟩ := h.fiber_gram hc hd x.castSucc
  obtain ⟨b, hb : Aᴴ * B = b • 1⟩ := scalar_matrix (Aᴴ * B) (by
    obtain ⟨z, hz⟩ := detects_iff.mp (hd x.castSucc) (fun _ ↦ false) (fun _ ↦ true)
    refine ⟨z, fun i j ↦ ?_⟩
    rw [← hz, h.gram_raise]
    simp only [A, B, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def])
  have hn : c ≠ 0 := by
    rintro rfl
    exact hx (zero_of_gram_zero _ (by simpa using he))
  refine ⟨c⁻¹ * b, ?_⟩
  change B = (c⁻¹ * b) • A
  calc
    B = c⁻¹ • (A * (Aᴴ * B)) := by
      rw [← Matrix.mul_assoc, reverse_gram A he, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = (c⁻¹ * b) • A := by rw [hb, Matrix.mul_smul, Matrix.mul_one, smul_smul]

private abbrev flat (U : Fin 2 → (Fin (d + 1) → Bool) → ℂ) (t : Fin (d + 1))
    (p : Bool × Fin 2) : ℂ := fiber U t p.1 p.2

/-- The free-site erasure Gram matrix, including cross terms between different
logical letters, is fixed by the square fiber Gram matrices. -/
theorem Supported.free_gram (h : Supported U) (hc : IsCode U)
    (hd : ∀ x, Detects U {x}) (a b : Bool) (i j : Fin 2) :
    unitGram U {Fin.last d} (fun _ ↦ a) (fun _ ↦ b) i j =
      if a = b ∧ i = j then 1 / 2 else 0 := by
  obtain ⟨g, hg⟩ := detects_iff.mp (hd (Fin.last d)) (fun _ ↦ a) (fun _ ↦ b)
  have hv : ∀ t : Fin (d + 1), ∃ c : ℂ,
      (fiber U t)ᴴ * fiber U t = c • 1 ∧ fiber U t * (fiber U t)ᴴ = c • 1 := by
    intro t
    obtain ⟨c, he⟩ := h.fiber_gram hc hd t
    exact ⟨c, he, reverse_gram _ he⟩
  choose c hm hn using hv
  have hsum : ∑ t, c t = 1 := by
    have he := hc 0 0
    rw [h.overlap_eq, ite_eq_left rfl] at he
    convert he using 1
    apply Finset.sum_congr rfl
    intro t _
    have hh := congrFun (congrFun (hm t) 0) 0
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
      Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul, mul_one] using hh.symm
  have hr (t) : ∑ i : Fin 2, conj (fiber U t a i) * fiber U t b i =
      if a = b then c t else 0 := by
    have hh := congrFun (congrFun (hn t) b) a
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_comm, eq_comm (a := b),
      mul_ite, mul_one, mul_zero] using hh
  have hx : (∑ i : Fin 2, unitGram U {Fin.last d} (fun _ ↦ a) (fun _ ↦ b) i i) =
      if a = b then 1 else 0 := by
    simp_rw [h.gram_last]
    rw [Finset.sum_comm]
    simp_rw [hr]
    split <;> simp_all
  simp only [hg, ite_true, Fin.sum_univ_two] at hx
  rw [hg]
  by_cases hi : i = j
  · simp only [hi, and_true, ite_true]
    by_cases hab : a = b
    · simp only [hab, ite_true] at hx ⊢
      linear_combination hx / 2
    · simp only [hab, ite_false] at hx ⊢
      linear_combination hx / 2
  · simp [hi]

private theorem Supported.flat_span (h : Supported U) (hc : IsCode U)
    (hd : ∀ x, Detects U {x}) :
    Submodule.span ℂ (Set.range (flat U)) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (flat U))
  have hvec (p : Bool × Fin 2) : ket p ∈ S := by
    have he : ket p = 2 • ∑ t : Fin (d + 1), conj (flat U t p) • flat U t := by
      funext q
      have hg := h.free_gram hc hd p.1 q.1 p.2 q.2
      rw [h.gram_last] at hg
      simp only [ket, eq_comm (a := q), Pi.smul_apply, Finset.sum_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, flat]
      rw [hg]
      simp only [Prod.ext_iff]
      split <;> norm_num
    rw [he]
    apply S.nsmul_mem _
    exact S.sum_mem fun t _ ↦ S.smul_mem _ (Submodule.subset_span (Set.mem_range_self t))
  apply Submodule.eq_top_iff'.mpr
  intro x
  have he : x = ∑ p, x p • ket p := by
    funext q
    simp [ket, eq_comm (a := q)]
  rw [he]
  exact S.sum_mem fun p _ ↦ S.smul_mem _ (hvec p)

/-- Four independent flattened fibers are needed. Each selected fiber
and its successor use two positions in a path extended by one endpoint. -/
theorem Supported.six_le (h : Supported U) (hc : IsCode U)
    (hd : ∀ x, Detects U {x}) : 6 ≤ d := by
  obtain ⟨ι, f, hf, he, hi⟩ := exists_linearIndependent' ℂ (flat U)
  have := Finite.of_injective f hf
  let := Fintype.ofFinite ι
  have hdim : 4 ≤ Fintype.card ι := by
    have hle := finrank_range_le_card (R := ℂ) (flat U ∘ f)
    rw [Set.finrank, he, h.flat_span hc hd] at hle
    simpa using hle
  have hdis (i j : ι) : (f i).val + 1 ≠ (f j).val := by
    intro hij
    have hne : i ≠ j := by
      rintro rfl
      omega
    let x : Fin d := ⟨(f i).val, by have := (f j).isLt; omega⟩
    have h₀ : x.castSucc = f i := Fin.ext rfl
    have h₁ : x.succ = f j := Fin.ext hij
    have hz₀ : fiber U x.castSucc ≠ 0 := by
      rw [h₀]
      intro hz
      exact hi.ne_zero i (funext fun p ↦ by simp [flat, hz])
    obtain ⟨z, hz⟩ := h.adjacent hc hd x hz₀
    rw [h₀, h₁] at hz
    have hflat : flat U (f j) = z • flat U (f i) := by
      funext p
      exact congrFun (congrFun hz p.1) p.2
    have hl := (LinearIndepOn.pair_iff _ hne).mp (hi.linearIndepOn _) z (-1) (by
      simp only [Function.comp_apply, hflat, neg_smul, one_smul, add_neg_cancel])
    exact neg_ne_zero.mpr one_ne_zero hl.2
  let g : ι × Bool → Fin (d + 2) := fun p ↦
    if p.2 then (f p.1).succ else (f p.1).castSucc
  have hg : Function.Injective g := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij
    have hh := congrArg Fin.val hij
    cases a <;> cases b <;> simp only [g, Bool.false_eq_true, ite_false, ite_true,
      Fin.val_castSucc, Fin.val_succ] at hh
    · exact Prod.ext (hf (Fin.ext hh)) rfl
    · exact (hdis j i hh.symm).elim
    · exact (hdis i j hh).elim
    · change (f i).val + 1 = (f j).val + 1 at hh
      have he : f i = f j := Fin.ext (Nat.add_right_cancel hh)
      exact Prod.ext (hf he) rfl
  have hb := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hb
  omega

end Qubit

end TDCSG.Tiling.StarCapacity
