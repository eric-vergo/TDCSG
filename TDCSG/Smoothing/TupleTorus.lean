/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.TuplePropagation
public import TDCSG.Smoothing.TupleTorusBasic

/-!
# Simultaneous forward density from independent turns

The integer relations of the turn vector describe the exact closed orbit of
a repeated letter. If the turns at one center are rationally independent
together with one, this orbit supplies a product of circles that propagates
under both generators.
-/

public section

open Set UnitAddTorus

namespace TDCSG.Smoothing

variable {ι : Type*}

private theorem coe_toCircle_real (x : ℝ) :
    (AddCircle.toCircle (x : AddCircle (1 : ℝ)) : ℂ) = phase x := by
  rw [AddCircle.toCircle_apply_mk, div_one, phase]

private theorem phase_sum (s : Finset ι) (x : ι → ℝ) :
    phase (∑ i ∈ s, x i) = ∏ i ∈ s, phase (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, phase_add, ih]

variable [Fintype ι]

/-- An integer character vanishes modulo one precisely when its integer
linear combination of the real representatives is an integer. -/
theorem mFourier_coe_real_eq_one_iff (k : ι → ℤ) (a : ι → ℝ) :
    mFourier k (fun i ↦ (a i : AddCircle (1 : ℝ))) = 1 ↔
      ∃ m : ℤ, ∑ i, (k i : ℝ) * a i = m := by
  have h : mFourier k (fun i ↦ (a i : AddCircle (1 : ℝ))) =
      phase (∑ i, (k i : ℝ) * a i) := by
    rw [phase_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [fourier_apply, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, coe_toCircle_real]
  rw [h, phase_eq_one_iff]

/-- The torus closure criterion for real representatives. Each integer
relation modulo one of the step vector must hold for the target. -/
theorem mem_closure_range_nsmul_coe_real_iff (a b : ι → ℝ) :
    (fun i ↦ (b i : AddCircle (1 : ℝ))) ∈
        closure (range (fun n : ℕ ↦ n • (fun i ↦ (a i : AddCircle (1 : ℝ))))) ↔
      ∀ k : ι → ℤ, (∃ m : ℤ, ∑ i, (k i : ℝ) * a i = m) →
        ∃ m : ℤ, ∑ i, (k i : ℝ) * b i = m := by
  rw [mem_closure_range_nsmul_iff]
  simp_rw [mFourier_coe_real_eq_one_iff]

/-- Real directions that annihilate all integer relations of a step vector
give a one-parameter family of displacements in its forward closure. -/
theorem smul_coe_real_mem_closure_range_nsmul (a v : ι → ℝ)
    (hv : ∀ k : ι → ℤ, (∃ m : ℤ, ∑ i, (k i : ℝ) * a i = m) →
      ∑ i, (k i : ℝ) * v i = 0) (s : ℝ) :
    (fun i ↦ ((s * v i : ℝ) : AddCircle (1 : ℝ))) ∈
      closure (range (fun n : ℕ ↦ n • (fun i ↦ (a i : AddCircle (1 : ℝ))))) := by
  refine (mem_closure_range_nsmul_coe_real_iff a _).mpr fun k hk ↦ ⟨0, ?_⟩
  calc
    ∑ i, (k i : ℝ) * (s * v i) = s * ∑ i, (k i : ℝ) * v i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ((0 : ℤ) : ℝ) := by simp [hv k hk]

/-- The closed simultaneous orbit of a single twist is the image of the
turn vectors satisfying all its integer relations modulo one. -/
theorem closure_range_iterate_twist (c : ℂ) (f : ℝ → ℝ) (z : ι → ℂ) :
    closure (range (fun (n : ℕ) i ↦ (twist c f)^[n] (z i))) =
      (fun (t : UnitAddTorus ι) i ↦ rotation c (t i).toCircle (z i)) ''
        {t | ∀ k : ι → ℤ, (∃ m : ℤ, ∑ i, (k i : ℝ) * f ‖z i - c‖ = m) →
          mFourier k t = 1} := by
  let a : UnitAddTorus ι := fun i ↦ (f ‖z i - c‖ : AddCircle (1 : ℝ))
  let R : UnitAddTorus ι → (ι → ℂ) := fun t i ↦ rotation c (t i).toCircle (z i)
  have hR : Continuous R := by
    apply continuous_pi
    intro i
    exact continuous_const.add ((continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp (continuous_apply i))).mul continuous_const)
  have he (n : ℕ) : (fun i ↦ (twist c f)^[n] (z i)) = R (n • a) := by
    funext i
    change (twist c f)^[n] (z i) = rotation c (n • a i).toCircle (z i)
    rw [iterate_twist, rotation]
    dsimp only [a]
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, coe_toCircle_real]
  have hcomp : (fun (n : ℕ) i ↦ (twist c f)^[n] (z i)) = R ∘ (fun n : ℕ ↦ n • a) :=
    funext he
  rw [hcomp, range_comp, hR.isClosedMap.closure_image_eq_of_continuous hR]
  congr 1
  ext t
  rw [mem_closure_range_nsmul_iff, mem_ofPred_eq]
  simp_rw [a, mFourier_coe_real_eq_one_iff]

private theorem mem_closure_range_iterate_twist_of_no_relation
    (c : ℂ) (f : ℝ → ℝ) (z w : ι → ℂ) (hw : ∀ i, ‖w i - c‖ = ‖z i - c‖)
    (ha : ∀ k : ι → ℤ, (∃ m : ℤ, ∑ i, (k i : ℝ) * f ‖z i - c‖ = m) → k = 0) :
    w ∈ closure (range (fun (n : ℕ) i ↦ (twist c f)^[n] (z i))) := by
  rw [closure_range_iterate_twist]
  choose u hu using fun i ↦ exists_rotation_eq_of_norm_sub_eq (hw i)
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  refine ⟨fun i ↦ e.symm (u i), fun k hk ↦ by simp [ha k hk, mFourier_zero], ?_⟩
  funext i
  change rotation c (e.symm (u i)).toCircle (z i) = w i
  rw [← AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact (congrArg (fun v ↦ rotation c v (z i)) (e.apply_symm_apply (u i))).trans (hu i)

private theorem forwardWord_replicate (f g : ℝ → ℝ) (b : Bool) (n : ℕ) (z : ℂ) :
    forwardWord f g (List.replicate n b) z =
      (twist (if b then 1 else 0) (if b then g else f))^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Function.iterate_succ_apply]
    cases b <;> exact ih _

private theorem denseRange_forwardWord_of_no_relation {f g : ℝ → ℝ}
    (hcf : Continuous f) (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (b : Bool) (z : ι → ℂ) (hz : ∀ i, z i ≠ if b then 1 else 0)
    (ha : ∀ k : ι → ℤ, (∃ m : ℤ,
      ∑ i, (k i : ℝ) * (if b then g else f) ‖z i - (if b then 1 else 0)‖ = m) → k = 0) :
    DenseRange (fun l i ↦ forwardWord f g l (z i)) := by
  let c : ℂ := if b then 1 else 0
  let F := if b then g else f
  refine denseRange_forwardWord_of_product_sphere hcf hcg hif hig
    (x := fun _ ↦ c) (r := fun i ↦ ‖z i - c‖) (fun i ↦ norm_sub_pos_iff.mpr (hz i)) ?_
  intro w hw
  apply closure_mono (s := range (fun (n : ℕ) i ↦ (twist c F)^[n] (z i))) ?_
    (mem_closure_range_iterate_twist_of_no_relation c F z w
      (fun i ↦ by simpa [dist_eq_norm] using hw i) ha)
  rintro _ ⟨n, rfl⟩
  exact ⟨List.replicate n b, funext fun i ↦ forwardWord_replicate f g b n (z i)⟩

/-- If the turns at zero are rationally independent together with one and
all starting points are off zero, the endpoints of common forward words
are dense in the space of tuples. -/
theorem denseRange_forwardWord_of_left_no_relation {f g : ℝ → ℝ}
    (hcf : Continuous f) (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (z : ι → ℂ) (hz : ∀ i, z i ≠ 0)
    (ha : ∀ k : ι → ℤ, (∃ m : ℤ, ∑ i, (k i : ℝ) * f ‖z i‖ = m) → k = 0) :
    DenseRange (fun l i ↦ forwardWord f g l (z i)) := by
  apply denseRange_forwardWord_of_no_relation hcf hcg hif hig false z
  · exact hz
  · simpa using ha

/-- If the turns at one are rationally independent together with one and
all starting points are off one, the endpoints of common forward words
are dense in the space of tuples. -/
theorem denseRange_forwardWord_of_right_no_relation {f g : ℝ → ℝ}
    (hcf : Continuous f) (hcg : Continuous g) (hif : InjOn f (Ioi 0)) (hig : InjOn g (Ioi 0))
    (z : ι → ℂ) (hz : ∀ i, z i ≠ 1)
    (ha : ∀ k : ι → ℤ, (∃ m : ℤ, ∑ i, (k i : ℝ) * g ‖z i - 1‖ = m) → k = 0) :
    DenseRange (fun l i ↦ forwardWord f g l (z i)) :=
  denseRange_forwardWord_of_no_relation hcf hcg hif hig true z hz ha

omit [Fintype ι] in
/-- A tuple inherits simultaneous density from any dense tuple in its
closed forward orbit. -/
theorem denseRange_forwardWord_of_mem_closure {f g : ℝ → ℝ} (hcf : Continuous f)
    (hcg : Continuous g) {z w : ι → ℂ}
    (hw : w ∈ closure (range (fun l i ↦ forwardWord f g l (z i))))
    (hdense : DenseRange (fun l i ↦ forwardWord f g l (w i))) :
    DenseRange (fun l i ↦ forwardWord f g l (z i)) := by
  let K := closure (range (fun l i ↦ forwardWord f g l (z i)))
  have hK (l : List Bool) : MapsTo (fun x : ι → ℂ ↦ fun i ↦ forwardWord f g l (x i)) K K := by
    refine MapsTo.closure ?_ (continuous_pi fun i ↦ (continuous_forwardWord hcf hcg l).comp
      (continuous_apply i))
    rintro _ ⟨m, rfl⟩
    exact ⟨m ++ l, funext fun i ↦ forwardWord_append f g m l (z i)⟩
  intro x
  exact closure_minimal (range_subset_iff.mpr fun l ↦ hK l hw) isClosed_closure (hdense x)

end TDCSG.Smoothing
