/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ParallelSlices
public import TDCSG.CriticalRadius.RaySplit
import TDCSG.CriticalRadius.AlgebraicContacts
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Filter.Finite

/-!
# An affine relation among recurrent slice widths

Every infinite critical switch walk on finitely many parallel slices has a rational
affine combination of its positive recurrent half-widths that is algebraic.
-/

public section

open Complex Filter IntermediateField Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- The signed heights visited at arbitrarily late indices of a parallel slice walk. -/
@[expose] def recurrentSliceHeights (p V : ℂ) (a : ℕ → ℂ) : Set ℝ :=
  {y | ∃ᶠ i in atTop, ((a i - p) / V).im = y}

/-- A unit direction giving finitely many projected heights for an infinite switch
walk is itself algebraic. -/
theorem isAlgebraic_direction_of_parallel_slices {n : ℕ} (hn : n ≠ 0) {p V : ℂ}
    (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) : IsAlgebraic ℚ V := by
  let proj (z : ℂ) := ((z - p) / V).im
  have hpair : ∃ i j, proj (a i) = proj (a j) ∧ a i ≠ a j := by
    by_contra! h
    refine hinf ((hf.subset ?_).of_finite_image (f := proj) ?_)
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact mem_range_self i
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact h i j hij
  obtain ⟨i, j, hij, hne⟩ := hpair
  have hd := isAlgebraic_switch_displacement_between hn hcenter hstep i j
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  let w := (a i - a j) / V
  have hw : w.im = 0 := by
    have he : w = (a i - p) / V - (a j - p) / V := by
      rw [← sub_div]
      ring
    rw [he, sub_im]
    exact sub_eq_zero.mpr hij
  have heq : a i - a j = (w.re : ℂ) * V := by
    rw [show (w.re : ℂ) = w by simpa only [hw, ofReal_zero, zero_mul, add_zero] using re_add_im w]
    exact (div_mul_cancel₀ _ hV₀).symm
  have hnorm : IsAlgebraic ℚ |w.re| := by
    simpa only [dist_zero_right, heq, norm_mul, hV, mul_one, norm_real, Real.norm_eq_abs]
      using isAlgebraic_dist hd isAlgebraic_zero
  have hx : IsAlgebraic ℚ w.re :=
    .of_pow (n := 2) (by decide) (by simpa only [sq_abs] using hnorm.pow 2)
  have hx₀ : (w.re : ℂ) ≠ 0 := fun h ↦ hne (sub_eq_zero.mp (by rw [heq, h, zero_mul]))
  have hx' : IsAlgebraic ℚ (w.re : ℂ) :=
    (isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).mpr hx
  have h := hd.mul hx'.inv
  rw [heq, mul_right_comm, mul_inv_cancel₀ hx₀, one_mul] at h
  exact h

/-- The difference of two signed slice heights is algebraic in an algebraic direction. -/
theorem isAlgebraic_sub_slice_heights {n : ℕ} (hn : n ≠ 0) {p V : ℂ}
    (hVa : IsAlgebraic ℚ V) {a c : ℕ → ℂ}
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (i j : ℕ) : IsAlgebraic ℚ (((a i - p) / V).im - ((a j - p) / V).im) := by
  rw [← sub_im, ← sub_div, sub_sub_sub_cancel_right, div_eq_mul_inv]
  exact isAlgebraic_im ((isAlgebraic_switch_displacement_between hn hcenter hstep i j).mul hVa.inv)

private theorem exists_slice_velocity_of_no_affine_combination {ι : Type*} [Fintype ι]
    [Nonempty ι] (b : ι → ℝ)
    (h : ∀ q : ι → ℚ, ∑ i, q i = 1 → ¬ IsAlgebraic ℚ (∑ i, q i • b i)) :
    ∃ D : ℝ →ₗ[ℚ] ℝ, (∀ x, IsAlgebraic ℚ x → D x = 0) ∧ ∀ i, D (b i) = -1 := by
  classical
  let i₀ : ι := Classical.choice ‹Nonempty ι›
  let K := (algebraicClosure ℚ ℝ).toSubalgebra.toSubmodule
  let W := Submodule.span ℚ (range fun i ↦ b i₀ - b i)
  have hb₀ : b i₀ ∉ K ⊔ W := by
    intro hb
    obtain ⟨x, hx, w, hw, hsum⟩ := Submodule.mem_sup.mp hb
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hw
    let q' (i : ι) := q i + if i = i₀ then 1 - ∑ j, q j else 0
    have hq' : ∑ i, q' i = 1 := by simp [q', Finset.sum_add_distrib]
    have hsum' : ∑ i, q i • b i = (∑ i, q i) • b i₀ - w := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at hq
      linarith only [hq]
    have hcomb : ∑ i, q' i • b i = x := by
      calc
        ∑ i, q' i • b i = (∑ i, q i • b i) + (1 - ∑ i, q i) • b i₀ := by
          simp [q', add_smul, Finset.sum_add_distrib, ite_smul]
        _ = ((∑ i, q i) • b i₀ + (1 - ∑ i, q i) • b i₀) - w := by
          rw [hsum']
          abel
        _ = x := by rw [← add_smul, add_sub_cancel, one_smul, ← hsum, add_sub_cancel_right]
    exact h q' hq' (hcomb.symm ▸ mem_algebraicClosure_iff.mp hx)
  obtain ⟨D, hD, hD₀⟩ := LinearMap.exists_extend_of_notMem
    (0 : (K ⊔ W : Submodule ℚ ℝ) →ₗ[ℚ] ℝ) hb₀ (-1 : ℝ)
  have hzero (x : ℝ) (hx : x ∈ K ⊔ W) : D x = 0 :=
    DFunLike.congr_fun hD (⟨x, hx⟩ : (K ⊔ W : Submodule ℚ ℝ))
  refine ⟨D, fun x hx ↦ hzero x ?_, fun i ↦ ?_⟩
  · exact (show K ≤ K ⊔ W from le_sup_left) (mem_algebraicClosure_iff.mpr hx)
  · have hw : b i₀ - b i ∈ W := Submodule.subset_span (mem_range_self i)
    have hdiff := hzero _ ((show W ≤ K ⊔ W from le_sup_right) hw)
    rw [map_sub, hD₀] at hdiff
    exact (sub_eq_zero.mp hdiff).symm

private theorem exists_tail_mem_recurrentSliceHeights {p V : ℂ} {a : ℕ → ℂ}
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ N : ℕ, ∀ i ≥ N, ((a i - p) / V).im ∈ recurrentSliceHeights p V a := by
  let y (i : ℕ) := ((a i - p) / V).im
  refine eventually_atTop.mp ?_
  have heach : ∀ z ∈ range y, ∀ᶠ i in atTop, z ∉ recurrentSliceHeights p V a → y i ≠ z := by
    intro z _
    by_cases hz : z ∈ recurrentSliceHeights p V a
    · exact Eventually.of_forall fun i h ↦ (h hz).elim
    · exact (not_frequently.mp hz).mono fun _ hi _ ↦ hi
  refine (hf.eventually_all.mpr heach).mono fun i hi ↦ ?_
  by_contra hn
  exact hi (y i) (mem_range_self i) hn rfl

private theorem infinite_range_of_injective_switch_states {a c : ℕ → ℂ}
    (hinj : Function.Injective fun i ↦ (a i, c i))
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ)) : (range a).Infinite := by
  intro hf
  have hc : ({leftCenter, rightCenter} : Set ℂ).Finite := (finite_singleton _).insert _
  refine infinite_range_of_injective hinj ((hf.prod hc).subset ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨mem_range_self i, hcenter i⟩

private theorem slice_height_sq_lt {p V z : ℂ} (hV : ‖V‖ = 1) {r : ℝ}
    (hz : dist p z < r) : ((z - p) / V).im ^ 2 < r ^ 2 := by
  have hn : ‖(z - p) / V‖ < r := by
    rw [norm_div, hV, div_one, ← dist_eq_norm, dist_comm]
    exact hz
  have hs := (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hn.le)).2 hn
  rw [Complex.sq_norm, normSq_apply] at hs
  nlinarith only [hs, sq_nonneg ((z - p) / V).re]

/-- At the critical radius, the positive half-widths at finitely many recurrent heights
of an infinite parallel slice walk admit a signed rational affine combination that is
algebraic over the rationals. -/
theorem exists_isAlgebraic_affine_slice_width_of_parallel_slices {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ (S : Finset ℝ) (q : ℝ → ℚ),
      (∀ y ∈ S, y ∈ recurrentSliceHeights p V a ∧ y ^ 2 < criticalRadius n ^ 2) ∧
      ∑ y ∈ S, q y = 1 ∧
      IsAlgebraic ℚ (∑ y ∈ S, (q y : ℝ) * √(criticalRadius n ^ 2 - y ^ 2)) := by
  classical
  let r := criticalRadius n
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
  obtain ⟨N, hN⟩ := exists_tail_mem_recurrentSliceHeights hf
  let a' (i : ℕ) := a (N + i)
  let c' (i : ℕ) := c (N + i)
  have hinf' : (range a').Infinite := by
    intro hfin
    refine hinf ((((finite_lt_nat N).image a).union hfin).subset ?_)
    rintro _ ⟨i, rfl⟩
    rcases lt_or_ge i N with hi | hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i - N, congrArg a (Nat.add_sub_of_le hi)⟩
  obtain ⟨b, d, hinj, hsub, hstep'⟩ := exists_injective_switch_walk_in_range hn hinf'
    (fun i ↦ hcenter (N + i)) (fun i ↦ hactive (N + i)) (fun i ↦ hstep (N + i))
  have hb (i : ℕ) : ∃ j ≥ N, a j = b i ∧ c j = d i := by
    obtain ⟨j, hj⟩ := hsub (mem_range_self i)
    exact ⟨N + j, Nat.le_add_right _ _, congrArg Prod.fst hj, congrArg Prod.snd hj⟩
  have hbcenter (i : ℕ) : d i ∈ ({leftCenter, rightCenter} : Set ℂ) := by
    obtain ⟨j, -, -, hj⟩ := hb i
    exact hj ▸ hcenter j
  have hbactive (i : ℕ) : dist p (b i) ≤ r := by
    obtain ⟨j, -, hj, -⟩ := hb i
    exact hj ▸ hactive j
  have hbray : IsSwitchRay n r p b d := ⟨hinj, hbcenter, hbactive, hstep'⟩
  obtain ⟨M, hM⟩ := hbray.exists_strict_tail
  let e (i : ℕ) := b (M + i)
  let f (i : ℕ) := d (M + i)
  have hfcenter (i : ℕ) : f i ∈ ({leftCenter, rightCenter} : Set ℂ) := hbcenter _
  have heinf : (range e).Infinite :=
    infinite_range_of_injective_switch_states
      (fun _ _ h ↦ Nat.add_left_cancel (hinj h)) hfcenter
  have heactive (i : ℕ) : dist p (e i) < r := hM _ (Nat.le_add_right _ _)
  have hef : (range fun i ↦ ((e i - p) / V).im).Finite := hf.subset (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, -, hj, -⟩ := hb (M + i)
    exact ⟨j, congrArg (fun z ↦ ((z - p) / V).im) hj⟩)
  obtain ⟨ι, κ, hι, hκ, G, height, center, hheight, -, hcent, hlo, hhi, halg, hswitch,
      u, hu, -⟩ := exists_slice_interval_system hn hV heinf hfcenter
        (fun i ↦ (heactive i).le) (fun i ↦ hstep' (M + i)) hef
  let T := {y | y ∈ recurrentSliceHeights p V a ∧ y ^ 2 < r ^ 2}
  have hT : T.Finite := hf.subset (fun y hy ↦ hy.1.exists)
  have hheight' (i : ι) : height i ∈ T := by
    obtain ⟨j, hj⟩ := hheight i
    obtain ⟨k, hk, heq, -⟩ := hb (M + j)
    rw [hj]
    refine ⟨?_, slice_height_sq_lt hV (heactive j)⟩
    change ((b (M + j) - p) / V).im ∈ recurrentSliceHeights p V a
    rw [← heq]
    exact hN k hk
  let S := hT.toFinset
  have hS (i : ι) : height i ∈ S := hT.mem_toFinset.mpr (hheight' i)
  let : Nonempty (↥S) := ⟨⟨height u.1, hS u.1⟩⟩
  by_contra H
  let width (y : S) : ℝ := √(r ^ 2 - (y : ℝ) ^ 2)
  have hno (q : S → ℚ) (hq : ∑ y, q y = 1) :
      ¬ IsAlgebraic ℚ (∑ y, q y • width y) := by
    intro hcomb
    let q' : ℝ → ℚ := Function.extend Subtype.val q 0
    have hq' (y : S) : q' y = q y := Subtype.val_injective.extend_apply _ _ _
    apply H
    refine ⟨S, q', fun y hy ↦ hT.mem_toFinset.mp hy, ?_, ?_⟩
    · rwa [← Finset.sum_coe_sort, Finset.sum_congr rfl (fun y _ ↦ hq' y)]
    · rw [← Finset.sum_coe_sort]
      simpa only [hq', Rat.smul_def, width] using hcomb
  obtain ⟨D, hD₀, hD⟩ := exists_slice_velocity_of_no_affine_combination width hno
  exact (lt_irrefl _) (G.criticalRadius_lt_of_slice_velocity hD₀ (halg hVa)
    (dist_nonneg.trans (hactive 0)) hV height center (fun i ↦ (hheight' i).2)
    hcent hlo hhi (fun i ↦ hD ⟨height i, hS i⟩) hswitch ⟨u, hu⟩)

/-- The positive recurrent half-widths of a critical switch ray have an algebraic
rational affine combination whenever the ray visits finitely many parallel slices. -/
theorem IsSwitchRay.exists_isAlgebraic_affine_slice_width {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (hV : ‖V‖ = 1) (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ (S : Finset ℝ) (q : ℝ → ℚ),
      (∀ y ∈ S, y ∈ recurrentSliceHeights p V a ∧ y ^ 2 < criticalRadius n ^ 2) ∧
      ∑ y ∈ S, q y = 1 ∧
      IsAlgebraic ℚ (∑ y ∈ S, (q y : ℝ) * √(criticalRadius n ^ 2 - y ^ 2)) := by
  exact exists_isAlgebraic_affine_slice_width_of_parallel_slices hn hV
    (infinite_range_of_injective_switch_states h.injective h.center)
    h.center h.active h.step hf

end TDCSG.CriticalRadius
