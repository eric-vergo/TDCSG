/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.FreeModule.PID
import TDCSG.ForMathlib.LinearApproximation

/-!
# Height projections of sequences

A sequence with infinite range, bounded steps in an auxiliary integer height, and finitely many
differences of pairs of nearby heights admits an additive height and a transverse projection
on a subgroup containing the sequence after translation.
-/

@[expose] public section

private theorem exists_normalized_height {b : ℕ → ℤ}
    (hunbounded : ¬ (BddBelow (Set.range b) ∧ BddAbove (Set.range b))) :
    ∃ c : ℕ → ℤ, c 0 = 0 ∧ ¬ BddAbove (Set.range c) ∧
      ∀ i j k l, |(c i + c j) - (c k + c l)| = |(b i + b j) - (b k + b l)| := by
  by_cases habove : BddAbove (Set.range b)
  · have hbelow : ¬ BddBelow (Set.range b) := fun h ↦ hunbounded ⟨h, habove⟩
    refine ⟨fun i ↦ b 0 - b i, sub_self _, not_bddAbove_iff.mpr fun M ↦ ?_, ?_⟩
    · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddBelow_iff.mp hbelow (b 0 - M)
      exact ⟨_, Set.mem_range_self i, by omega⟩
    · intro i j k l
      rw [← abs_neg ((b i + b j) - (b k + b l))]
      congr 1
      ring
  · refine ⟨fun i ↦ b i - b 0, sub_self _, not_bddAbove_iff.mpr fun M ↦ ?_, ?_⟩
    · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddAbove_iff.mp habove (M + b 0)
      exact ⟨_, Set.mem_range_self i, by omega⟩
    · intro i j k l
      congr 1
      ring

private theorem finite_of_bounded_integer_coordinates {A : Type*} {d : ℕ}
    {e : A → Fin d → ℤ} (he : Function.Injective e) (R : ℝ) :
    {z : A | ‖(fun j ↦ (e z j : ℝ))‖ ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have hbox : (Set.Icc (fun _ : Fin d ↦ -(N : ℤ)) (fun _ ↦ (N : ℤ))).Finite := by
    rw [← Set.pi_univ_Icc]
    exact Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine (hbox.preimage he.injOn).subset fun z hz ↦ ?_
  change ‖(fun j ↦ (e z j : ℝ))‖ ≤ R at hz
  change e z ∈ Set.Icc _ _
  have hz' (j : Fin d) : |e z j| ≤ (N : ℤ) := by
    exact_mod_cast (Real.norm_eq_abs _ ▸
      (norm_le_pi_norm (fun j ↦ (e z j : ℝ)) j).trans (hz.trans hN))
  exact ⟨fun j ↦ (abs_le.mp (hz' j)).1, fun j ↦ (abs_le.mp (hz' j)).2⟩

/-- If a sequence with infinite range has bounded steps in its integer heights and finitely
many differences of pairs whose height sums differ by at most `3 * L`, then its translate by
`-a 0` lies in a subgroup with an additive integer height and a real projection. The projection
is bounded on the translated sequence, and bounding both the height and the projection leaves
finitely many elements of the subgroup. -/
theorem exists_height_projection_of_finite_height_pair_defect
    {G : Type*} [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    {a : ℕ → G} {b : ℕ → ℤ} {L : ℕ}
    (hinfinite : (Set.range a).Infinite)
    (hstep : ∀ i, |b (i + 1) - b i| ≤ (L : ℤ))
    (hfinite : {x : G | ∃ i j k l : ℕ, |(b i + b j) - (b k + b l)| ≤ (3 : ℤ) * L ∧
      (a i + a j) - (a k + a l) = x}.Finite) :
    ∃ (H : AddSubgroup G) (h : H →+ ℤ) (d : ℕ) (w : H →+ (Fin d → ℝ)) (B : ℝ),
      (∀ (M : ℤ) (R : ℝ), {z : H | |h z| ≤ M ∧ ‖w z‖ ≤ R}.Finite) ∧
      (∀ i, ∃ z : H, a i = a 0 + (z : G) ∧ ‖w z‖ ≤ B) := by
  classical
  let F : Set G := {x | ∃ i j k l : ℕ, |(b i + b j) - (b k + b l)| ≤ (3 : ℤ) * L ∧
    (a i + a j) - (a k + a l) = x}
  have hF : F.Finite := hfinite
  have hL : (0 : ℤ) ≤ (3 : ℤ) * L := by positivity
  -- Bounded heights would cover the sequence by finitely many translates of the defect set.
  have hunbounded : ¬ (BddBelow (Set.range b) ∧ BddAbove (Set.range b)) := by
    rintro ⟨⟨m, hm⟩, ⟨M, hM⟩⟩
    have hheights : (Set.range b).Finite :=
      (Set.finite_Icc m M).subset fun x hx ↦ ⟨hm hx, hM hx⟩
    have hrepresentative (x : Set.range b) : ∃ i, b i = x := x.property
    choose r hr using hrepresentative
    have : Finite (Set.range b) := hheights.to_subtype
    apply hinfinite
    refine ((Set.finite_univ.prod hF).image (fun p : Set.range b × G ↦
      a (r p.1) + p.2)).subset ?_
    rintro _ ⟨i, rfl⟩
    let x : Set.range b := ⟨b i, Set.mem_range_self i⟩
    have hdiff : a i - a (r x) ∈ F := by
      refine ⟨i, 0, r x, 0, ?_, by abel⟩
      simpa only [hr x, show (x : ℤ) = b i from rfl, sub_self, abs_zero] using hL
    exact ⟨(x, a i - a (r x)), ⟨Set.mem_univ _, hdiff⟩, add_sub_cancel _ _⟩
  obtain ⟨c, hc₀, hcabove, hc⟩ := exists_normalized_height hunbounded
  have hcstep (i : ℕ) : |c (i + 1) - c i| ≤ (L : ℤ) := by
    have heq : |c (i + 1) - c i| = |b (i + 1) - b i| := by
      simpa only [add_sub_add_right_eq_sub] using hc (i + 1) 0 i 0
    exact heq.trans_le (hstep i)
  let H := (Submodule.span ℤ F).toAddSubgroup
  have hu (i : ℕ) : a i - a 0 ∈ H := by
    induction i with
    | zero => simp
    | succ i hi =>
      have hdiff : a (i + 1) - a i ∈ F := by
        refine ⟨i + 1, 0, i, 0, ?_, by abel⟩
        rw [add_sub_add_right_eq_sub]
        exact (hstep i).trans (by omega)
      have hmem : a (i + 1) - a i ∈ H := Submodule.subset_span hdiff
      simpa only [sub_add_sub_cancel] using H.add_mem hmem hi
  let u (i : ℕ) : H := ⟨a i - a 0, hu i⟩
  have hu₀ : u 0 = 0 := Subtype.ext (by simp [u])
  have : Module.Finite ℤ (Submodule.span ℤ F) := Module.Finite.span_of_finite ℤ hF
  obtain ⟨d, basis⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ)
    (M := Submodule.span ℤ F)
  let e := basis.equivFun
  let f : H →+ (Fin d → ℝ) :=
    { toFun := fun z j ↦ (e z j : ℝ)
      map_zero' := by
        funext j
        simp [e]
      map_add' := by
        intro x y
        funext j
        change ((e (x + y) j : ℤ) : ℝ) = (e x j : ℝ) + (e y j : ℝ)
        simp }
  have hf (R : ℝ) : {z : H | ‖f z‖ ≤ R}.Finite :=
    finite_of_bounded_integer_coordinates e.injective R
  -- Bound the images of the finitely many differences in the integer basis.
  have hF' : (H.subtype ⁻¹' F).Finite := hF.preimage Subtype.val_injective.injOn
  obtain ⟨C, hC⟩ := (hF'.image fun z ↦ ‖f z‖).bddAbove
  have hC_nonneg : 0 ≤ C := by
    have hz : (0 : G) ∈ F := ⟨0, 0, 0, 0, by simp, sub_self _⟩
    simpa only [map_zero, norm_zero] using
      hC (Set.mem_image_of_mem (fun z ↦ ‖f z‖) (show (0 : H) ∈ H.subtype ⁻¹' F from hz))
  have hdefect (i j k l : ℕ) (hnear : |(c i + c j) - (c k + c l)| ≤ (3 : ℤ) * L) :
      ‖(f (u i) + f (u j)) - (f (u k) + f (u l))‖ ≤ C := by
    rw [← map_add, ← map_add, ← map_sub]
    refine hC (Set.mem_image_of_mem _ ?_)
    change ((a i - a 0) + (a j - a 0)) - ((a k - a 0) + (a l - a 0)) ∈ F
    exact ⟨i, j, k, l, by rwa [hc i j k l] at hnear, by abel⟩
  obtain ⟨v, hv⟩ := exists_linear_approx_of_height_pair_defect
    (z := f ∘ u) (by simp [hu₀]) hc₀ hC_nonneg hcabove hcstep hdefect
  have ha (i : ℕ) : a i = a 0 + (u i : G) := by
    change a i = a 0 + (a i - a 0)
    abel
  have hv₀ : v ≠ 0 := by
    intro hv₀
    apply hinfinite
    refine ((hf (2 * C)).image (fun z : H ↦ a 0 + (z : G))).subset ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨u i, ?_, (ha i).symm⟩
    change ‖f (u i)‖ ≤ 2 * C
    simpa only [hv₀, smul_zero, sub_zero, Function.comp_apply] using hv i
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv₀ (funext h)
  let h : H →+ ℤ :=
    { toFun := fun z ↦ e z j
      map_zero' := by simp [e]
      map_add' := fun x y ↦ by simp }
  -- Remove the linear direction using its nonzero coordinate.
  let v' : Fin d → ℝ := (v j)⁻¹ • v
  let P : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.proj j).smulRight v'
  have hP (x : Fin d → ℝ) : P x = x - x j • v' := by simp [P]
  have hPv : P v = 0 := by simp [hP, v', smul_inv_smul₀ hj]
  let w := P.toLinearMap.toAddMonoidHom.comp f
  refine ⟨H, h, d, w, ‖P‖ * (2 * C), ?_, ?_⟩
  · intro M R
    refine (hf (R + (M : ℝ) * ‖v'‖)).subset fun z hz ↦ ?_
    have hz₁ : |(h z : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hz.1
    have hz₂ : ‖P (f z)‖ ≤ R := hz.2
    change ‖f z‖ ≤ _
    calc
      ‖f z‖ = ‖P (f z) + (h z : ℝ) • v'‖ := by
        rw [hP]
        change ‖f z‖ = ‖f z - (h z : ℝ) • v' + (h z : ℝ) • v'‖
        rw [sub_add_cancel]
      _ ≤ ‖P (f z)‖ + |(h z : ℝ)| * ‖v'‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (P (f z)) ((h z : ℝ) • v')
      _ ≤ R + (M : ℝ) * ‖v'‖ := add_le_add hz₂
        (mul_le_mul_of_nonneg_right hz₁ (norm_nonneg _))
  · intro i
    refine ⟨u i, ha i, ?_⟩
    have heq : P (f (u i) - (c i : ℝ) • v) = w (u i) := by
      simp only [map_sub, map_smul, hPv, smul_zero, sub_zero]
      rfl
    rw [← heq]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _))
