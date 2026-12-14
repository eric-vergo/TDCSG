/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.PlanarRankWalk
import TDCSG.CriticalRadius.SmallGenerators
import TDCSG.ForMathlib.SmallSubgroup
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A rational rank obstruction in the plane

Finite increments spanning a dense group of rational rank at most three
admit a proper integer height. A nondense group confines every bounded
part to finitely many parallel lines.
-/

@[expose] public section

open Complex Metric Set Submodule

namespace TDCSG.CriticalRadius.PlanarRank

variable {K D : Set ℂ} {H : AddSubgroup ℂ}

private theorem clear {S : Set ℂ} (hs : S ⊆ H) {x : ℂ} (hx : x ∈ span ℚ S) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ H := by
  induction hx using span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using hs hx⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi, hx⟩ := hx
    obtain ⟨j, hj, hy⟩ := hy
    refine ⟨i * j, Nat.mul_pos hi hj, ?_⟩
    rw [smul_add, mul_smul, smul_comm i j, mul_smul]
    exact H.add_mem (H.nsmul_mem hx _) (H.nsmul_mem hy _)
  | smul r x _ hx =>
    obtain ⟨n, hn, hx⟩ := hx
    refine ⟨r.den * n, Nat.mul_pos r.den_pos hn, ?_⟩
    rw [mul_smul, smul_comm n r, ← Nat.cast_smul_eq_nsmul ℚ r.den, smul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact H.zsmul_mem hx _

private theorem common (hf : D.Finite) (hd : ∀ x ∈ D, ∃ n : ℕ, 0 < n ∧ n • x ∈ H) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ D, n • x ∈ H := by
  induction D, hf using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert x D _ _ ih =>
    obtain ⟨i, hi, hx⟩ := hd _ (mem_insert _ _)
    obtain ⟨j, hj, hs⟩ := ih fun _ hy ↦ hd _ (mem_insert_of_mem _ hy)
    refine ⟨i * j, Nat.mul_pos hi hj, ?_⟩
    rintro y (rfl | hy)
    · rw [mul_smul, smul_comm]
      exact H.nsmul_mem hx _
    · rw [mul_smul]
      exact H.nsmul_mem (hs y hy) _

private theorem pullback {G : AddSubgroup ℂ} {h : H →+ ℤ} (hp : ProperHeight h)
    {n : ℕ} (hn : 0 < n) (hm : ∀ x ∈ G, n • x ∈ H) :
    ∃ k : G →+ ℤ, ProperHeight k := by
  let f : G →+ H :=
    { toFun := fun x ↦ ⟨_, hm x x.2⟩
      map_zero' := Subtype.ext (smul_zero _)
      map_add' := fun x y ↦ Subtype.ext (smul_add _ _ _) }
  have hinj : Function.Injective f := by
    intro x y he
    have he' : n • (x : ℂ) = n • (y : ℂ) := congrArg H.subtype he
    rw [nsmul_eq_mul, nsmul_eq_mul] at he'
    exact Subtype.ext (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') he')
  refine ⟨h.comp f, fun J R ↦ ((hp J (n * R)).preimage hinj.injOn).subset ?_⟩
  rintro x ⟨hx, hx'⟩
  refine ⟨hx, ?_⟩
  change ‖n • (x : ℂ)‖ ≤ n * R
  rw [nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hx' (by positivity)

/-- For a finite list generating a dense subgroup, rank at most three
supplies an integer height on the group itself. -/
theorem height_of_rank (hf : D.Finite) (hd : Dense (AddSubgroup.closure D : Set ℂ))
    (hr : D.finrank ℚ ≤ 3) : ∃ h : AddSubgroup.closure D →+ ℤ, ProperHeight h := by
  obtain ⟨S, hs, he, hlin⟩ := exists_linearIndependent ℚ D
  have hn : S.ncard ≤ 3 := by
    rw [← finrank_span_set_eq_ncard (show LinearIndepOn ℚ id S from hlin), he]
    exact hr
  rcases exists_proper_height_or_line_of_ncard_le_three (hf.subset hs) hn with
    ⟨H, h, hp, hsub⟩ | ⟨v, hv, hline⟩
  · obtain ⟨n, hn, hmem⟩ := common (H := H) hf (fun x hx ↦
      clear hsub (he.symm ▸ subset_span hx))
    apply pullback (h := h) hp hn
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact hmem x hx
    | zero => simp
    | add _ _ _ _ ha hb => rw [smul_add]; exact H.add_mem ha hb
    | neg _ _ ha => rw [smul_neg]; exact H.neg_mem ha
  · let f : ℂ →ₗ[ℚ] ℝ := (Complex.imLm.restrictScalars ℚ).comp (LinearMap.mulRight ℚ v⁻¹)
    have hs' : span ℚ D ≤ LinearMap.ker f := by
      rw [← he, span_le]
      intro z hz
      exact LinearMap.mem_ker.mpr (by simpa [f, div_eq_mul_inv] using hline z hz)
    have hg : (AddSubgroup.closure D : Set ℂ) ⊆ {z | (z / v).im = 0} := by
      intro x hx
      have hm : x ∈ span ℚ D :=
        (AddSubgroup.closure_le (span ℚ D).toAddSubgroup).mpr subset_span hx
      simpa [f, div_eq_mul_inv] using LinearMap.mem_ker.mp (hs' hm)
    have hzero : (I * v / v).im = 0 :=
      closure_minimal hg (isClosed_eq (continuous_im.comp (continuous_id.div_const _))
        continuous_const) (hd (I * v))
    rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)), I_im] at hzero
    exact one_ne_zero.elim hzero

/-- The uniform obstruction for every dense finite step set of rank at most three. -/
theorem uniform_of_rank (hc : IsCompact K) (hi : interior K = ∅) (hf : D.Finite)
    (hd : Dense (AddSubgroup.closure D : Set ℂ)) (hr : D.finrank ℚ ≤ 3) :
    Uniform K D := by
  obtain ⟨_, hp⟩ := height_of_rank hf hd hr
  exact uniform_of_height hc hi hd hp hf AddSubgroup.subset_closure

/-- A bounded subset of a nondense group has a finite cover by translates of
one proper real subspace. This permits a finite set as the zero-dimensional case. -/
theorem parallel_of_not_dense (hd : ¬ Dense (H : Set ℂ)) (R : ℝ) :
    ∃ (W : Submodule ℝ ℂ) (T : Finset H), W ≠ ⊤ ∧
      ∀ z : H, ‖(z : ℂ)‖ ≤ R → ∃ t ∈ T, (z : ℂ) - (t : ℂ) ∈ W := by
  obtain ⟨W, δ, hδ, hs, ha⟩ := H.subtype.exists_submodule_of_small_norm
  obtain ⟨T, -, ht⟩ := H.subtype.exists_finset_submodule_coset_cover hδ hs R
  refine ⟨W, T, ?_, ht⟩
  intro he
  apply hd
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨a, -, h⟩ := ha x (by rw [he]; trivial) ε hε
  exact ⟨a, a.2, (dist_comm ..).trans_lt h⟩

end TDCSG.CriticalRadius.PlanarRank

end
