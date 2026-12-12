/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Small elements of an additive subgroup

The sufficiently small elements of an additive subgroup of a finite-dimensional real normed
space span a subspace in which the subgroup is dense. Each bounded portion of the subgroup
meets only finitely many cosets of that subspace.
-/

@[expose] public section

variable {A E : Type*} [AddCommGroup A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- There is a subspace that contains all sufficiently small images of `f` and in which
the images of `f` belonging to the subspace are dense. -/
theorem AddMonoidHom.exists_submodule_of_small_norm (f : A →+ E) :
    ∃ (W : Submodule ℝ E) (δ : ℝ), 0 < δ ∧ (∀ a, ‖f a‖ < δ → f a ∈ W) ∧
      (∀ y ∈ W, ∀ ε > 0, ∃ a, f a ∈ W ∧ dist (f a) y < ε) := by
  classical
  let S (r : ℝ) := Submodule.span ℝ (f '' {a | ‖f a‖ < r})
  have hS : Monotone S := by
    intro r s hrs
    exact Submodule.span_mono (Set.image_mono fun _ ha ↦ lt_of_lt_of_le ha hrs)
  -- Select a cutoff at which the span has the smallest possible dimension.
  have hex : ∃ k, ∃ r : ℝ, 0 < r ∧ Module.finrank ℝ (S r) = k :=
    ⟨_, 1, zero_lt_one, rfl⟩
  obtain ⟨δ, hδ, hdim⟩ := Nat.find_spec hex
  let W := S δ
  have hstable {r : ℝ} (hr : 0 < r) (hrδ : r ≤ δ) : S r = W :=
    Submodule.eq_of_le_of_finrank_le (hS hrδ) (hdim.symm ▸ Nat.find_min' hex ⟨r, hr, rfl⟩)
  refine ⟨W, δ, hδ, fun a ha ↦ Submodule.subset_span ⟨a, ha, rfl⟩, ?_⟩
  intro y hy ε hε
  let r := min δ (ε / ((Module.finrank ℝ W : ℝ) + 1))
  have hr : 0 < r := lt_min hδ (div_pos hε (by positivity))
  have hspan := hstable hr (min_le_left _ _)
  let T : Set W := Subtype.val ⁻¹' (f '' {a | ‖f a‖ < r})
  have hT : ⊤ ≤ Submodule.span ℝ T := by
    have hsub : f '' {a | ‖f a‖ < r} ⊆ Set.range (Subtype.val : W → E) := by
      rw [Subtype.range_coe_subtype, ← hspan]
      exact Submodule.subset_span
    have himage : Subtype.val '' T = f '' {a | ‖f a‖ < r} :=
      Set.image_preimage_eq_of_subset hsub
    apply ((Submodule.span_val_image_eq_iff W T).1 ?_).ge
    rw [himage]
    exact hspan
  let b := Module.Basis.ofSpan hT
  let : Fintype _ := @Fintype.ofFinite _ b.linearIndependent.finite
  have hpreimage (i : _) : ∃ a : A, ‖f a‖ < r ∧ f a = (b i : E) :=
    Module.Basis.ofSpan_subset hT (Set.mem_range_self i)
  choose g hg hg_eq using hpreimage
  -- Round the basis coordinates to obtain an integer combination of the small images.
  let x : W := ⟨y, hy⟩
  let n (i : _) : ℤ := ⌊b.repr x i⌋
  let a : A := ∑ i, n i • g i
  have ha : f a = ∑ i, (n i : ℝ) • (b i : E) := by
    simp only [a, map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, hg_eq]
  have hy_eq : y = ∑ i, b.repr x i • (b i : E) := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (b.sum_repr x).symm
  refine ⟨a, ?_, ?_⟩
  · rw [ha]
    exact W.sum_mem fun i _ ↦ W.smul_mem _ (b i).property
  rw [dist_eq_norm, norm_sub_rev, ha, hy_eq, ← Finset.sum_sub_distrib]
  simp only [← sub_smul, n, Int.self_sub_floor]
  calc
    ‖∑ i, Int.fract (b.repr x i) • (b i : E)‖ ≤
        ∑ i, ‖Int.fract (b.repr x i) • (b i : E)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : _, r := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _), ← hg_eq i]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans (hg i).le
    _ = (Module.finrank ℝ W : ℝ) * r := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Module.finrank_eq_card_basis b]
    _ ≤ (Module.finrank ℝ W : ℝ) * (ε / ((Module.finrank ℝ W : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
    _ < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm (Module.finrank ℝ W : ℝ) ε,
        mul_add, mul_one]
      exact lt_add_of_pos_right _ hε

/-- If a subspace contains all sufficiently small images of `f`, then the images of norm at
most `R` are contained in finitely many cosets of the subspace. The representatives can also
be taken to have images of norm at most `R`. -/
theorem AddMonoidHom.exists_finset_submodule_coset_cover (f : A →+ E)
    {W : Submodule ℝ E} {δ : ℝ} (hδ : 0 < δ) (hsmall : ∀ a, ‖f a‖ < δ → f a ∈ W) (R : ℝ) :
    ∃ T : Finset A, (∀ t ∈ T, ‖f t‖ ≤ R) ∧
      ∀ a, ‖f a‖ ≤ R → ∃ t ∈ T, f (a - t) ∈ W := by
  classical
  let S : Set E := f '' {a | ‖f a‖ ≤ R}
  have hS : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    exact mem_closedBall_zero_iff.mpr ha
  obtain ⟨U, hU, hUfin, hcover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure hS.isCompact_closure hδ
  have hrep (u : U) : ∃ t : A, ‖f t‖ ≤ R ∧ f t = (u : E) := hU u.property
  choose t ht htf using hrep
  let : Fintype U := hUfin.fintype
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
    exact ht u
  · intro a ha
    obtain ⟨u, hu, hd⟩ := Set.mem_iUnion₂.mp (hcover ⟨a, ha, rfl⟩)
    refine ⟨t ⟨u, hu⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hsmall _ ?_⟩
    simpa only [map_sub, ← dist_eq_norm, htf] using Metric.mem_ball.mp hd
