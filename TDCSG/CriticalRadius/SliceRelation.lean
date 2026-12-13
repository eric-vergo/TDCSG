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
affine combination of positive half-widths that is algebraic. The heights in the
combination are approached arbitrarily close to the boundary on every tail.
-/

public section

open Complex Filter IntermediateField Set
open scoped Real

namespace TDCSG.CriticalRadius

/-- The signed heights visited at arbitrarily late indices of a parallel slice walk. -/
@[expose] def recurrentSliceHeights (p V : ℂ) (a : ℕ → ℂ) : Set ℝ :=
  {y | ∃ᶠ i in atTop, ((a i - p) / V).im = y}

/-- The signed heights with positions arbitrarily close to the boundary on every tail. -/
@[expose] def boundarySliceHeights (r : ℝ) (p V : ℂ) (a : ℕ → ℂ) : Set ℝ :=
  {y | ∀ ε > 0, ∃ᶠ i in atTop, ((a i - p) / V).im = y ∧ r - ε < dist p (a i)}

/-- A height approached arbitrarily close to the boundary is recurrent. -/
theorem boundarySliceHeights_subset_recurrentSliceHeights {r : ℝ} {p V : ℂ} {a : ℕ → ℂ} :
    boundarySliceHeights r p V a ⊆ recurrentSliceHeights p V a := by
  intro y hy
  exact (hy 1 zero_lt_one).mono fun _ hi ↦ hi.1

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

private theorem exists_uniform_slack_tail {p V : ℂ} {a : ℕ → ℂ}
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) (r : ℝ) :
    ∃ δ > 0, ∃ N : ℕ, ∀ i ≥ N, ((a i - p) / V).im ∉ boundarySliceHeights r p V a →
      dist p (a i) ≤ r - δ := by
  classical
  let y (i : ℕ) := ((a i - p) / V).im
  have hslack (z : ℝ) : ∃ ε > 0, ∀ᶠ i in atTop,
      z ∉ boundarySliceHeights r p V a → y i = z → dist p (a i) ≤ r - ε := by
    by_cases hz : z ∈ boundarySliceHeights r p V a
    · exact ⟨1, zero_lt_one, Eventually.of_forall fun i h ↦ (h hz).elim⟩
    · change ¬ ∀ ε > 0, ∃ᶠ i in atTop, y i = z ∧ r - ε < dist p (a i) at hz
      push Not at hz
      obtain ⟨ε, hε, hev⟩ := hz
      exact ⟨ε, hε, hev.mono fun _ hi _ ↦ hi⟩
  choose ε hε hev using hslack
  obtain ⟨z, _, hzmin⟩ := Finset.exists_min_image hf.toFinset ε
    ⟨y 0, hf.mem_toFinset.mpr (mem_range_self 0)⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually_all.mpr fun z _ ↦ hev z)
  refine ⟨ε z, hε z, N, fun i hi hn ↦ ?_⟩
  exact (hN i hi (y i) (mem_range_self i) hn rfl).trans
    (sub_le_sub_left (hzmin _ (hf.mem_toFinset.mpr (mem_range_self i))) _)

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

/-- At the critical radius, some rational affine combination of positive half-widths at
heights approached arbitrarily close to the boundary is algebraic. -/
theorem exists_isAlgebraic_affine_boundary_slice_width_of_parallel_slices {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ (S : Finset ℝ) (q : ℝ → ℚ),
      (∀ y ∈ S, y ∈ boundarySliceHeights (criticalRadius n) p V a ∧ y ^ 2 < criticalRadius n ^ 2) ∧
      ∑ y ∈ S, q y = 1 ∧
      IsAlgebraic ℚ (∑ y ∈ S, (q y : ℝ) * √(criticalRadius n ^ 2 - y ^ 2)) := by
  classical
  let r := criticalRadius n
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
  obtain ⟨δ, hδ, N, hN⟩ := exists_uniform_slack_tail hf r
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
  let y (i : ℕ) := ((e i - p) / V).im
  have hesmall (i : ℕ) (hi : y i ∉ boundarySliceHeights r p V a) : dist p (e i) ≤ r - δ := by
    obtain ⟨j, hj, heq, -⟩ := hb (M + i)
    change dist p (b (M + i)) ≤ r - δ
    rw [← heq]
    exact hN j hj (by simpa only [heq] using hi)
  have heheight (i : ℕ) : y i ^ 2 < r ^ 2 := slice_height_sq_lt hV (heactive i)
  let T := {y | y ∈ boundarySliceHeights r p V a ∧ y ^ 2 < r ^ 2}
  have hT : T.Finite := hf.subset fun _ hy ↦ (boundarySliceHeights_subset_recurrentSliceHeights
    hy.1).exists
  have hTne : T.Nonempty := by
    by_contra h
    have hsmall (i : ℕ) : dist p (e i) ≤ r - δ :=
      hesmall i fun hi ↦ h ⟨y i, hi, heheight i⟩
    have hinfSmall := (infinite_GG_iff_exists_infinite_switch_walk hn).2
      ⟨p, e, f, heinf, hfcenter, hsmall, fun i ↦ hstep' (M + i)⟩
    exact (sub_lt_self r hδ).not_ge (criticalRadius_le hinfSmall)
  obtain ⟨z₀, hz₀⟩ := hTne
  let S := hT.toFinset
  let z₁ : S := ⟨z₀, hT.mem_toFinset.mpr hz₀⟩
  let : Nonempty (↥S) := ⟨z₁⟩
  by_contra H
  let b (z : ℝ) : ℝ := √(r ^ 2 - z ^ 2)
  have hno (q : S → ℚ) (hq : ∑ z, q z = 1) :
      ¬ IsAlgebraic ℚ (∑ z : S, q z • b z) := by
    intro hcomb
    let q' : ℝ → ℚ := Function.extend Subtype.val q 0
    have hq' (z : S) : q' z = q z := Subtype.val_injective.extend_apply _ _ _
    apply H
    refine ⟨S, q', fun z hz ↦ hT.mem_toFinset.mp hz, ?_, ?_⟩
    · rwa [← Finset.sum_coe_sort, Finset.sum_congr rfl (fun z _ ↦ hq' z)]
    · rw [← Finset.sum_coe_sort]
      simpa only [hq', Rat.smul_def, b] using hcomb
  obtain ⟨D, hD₀, hD⟩ := exists_slice_velocity_of_no_affine_combination (fun z : S ↦ b z) hno
  -- The noncontact slices have unused room. Give their narrower bounds the velocity
  -- of a boundary half-width by choosing rational translates of that half-width.
  have hchoose (z : ℝ) : ∃ w, z ∈ range y →
      w ≤ b z ∧ D w = -1 ∧ ∀ i, y i = z → |((e i - p) / V).re| ≤ w := by
    by_cases hz : z ∈ range y
    · obtain ⟨j, hj⟩ := hz
      by_cases hzb : z ∈ boundarySliceHeights r p V a
      · have hzT : z ∈ T := ⟨hzb, hj ▸ heheight j⟩
        refine ⟨b z, fun _ ↦ ⟨le_rfl, hD ⟨z, hT.mem_toFinset.mpr hzT⟩, fun i hi ↦ ?_⟩⟩
        exact hi ▸ abs_re_div_le_slice_halfWidth hV (heactive i).le
      · have hsmall (i : ℕ) (hi : y i = z) : dist p (e i) ≤ r - δ :=
          hesmall i (hi.symm ▸ hzb)
        have hr' : 0 ≤ r - δ := dist_nonneg.trans (hsmall j hj)
        have hs : (r - δ) ^ 2 < r ^ 2 :=
          (sq_lt_sq₀ hr' (dist_nonneg.trans (hactive 0))).2 (sub_lt_self r hδ)
        have hzs : z ^ 2 ≤ (r - δ) ^ 2 := by
          rw [← hj]
          exact (le_add_of_nonneg_left (sq_nonneg _)).trans
            (sq_re_add_sq_im_div_le_of_dist_le hV (hsmall j hj))
        let b' := √((r - δ) ^ 2 - z ^ 2)
        have hlt : b' < b z := Real.sqrt_lt_sqrt (sub_nonneg.mpr hzs) (sub_lt_sub_right hs _)
        obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn (sub_lt_sub_right hlt (b z₀))
        refine ⟨b z₀ + (q : ℝ), fun _ ↦ ⟨by linarith only [hq₁], ?_, fun i hi ↦ ?_⟩⟩
        · rw [map_add, hD z₁, hD₀ _ (isAlgebraic_ratCast ℚ q), add_zero]
        · have hw : |((e i - p) / V).re| ≤ b' := by
            change |((e i - p) / V).re| ≤ √((r - δ) ^ 2 - z ^ 2)
            rw [← hi]
            exact abs_re_div_le_slice_halfWidth hV (hsmall i hi)
          exact hw.trans (by linarith only [hq₀])
    · exact ⟨0, fun h ↦ (hz h).elim⟩
  choose width hwidth using hchoose
  obtain ⟨ι, κ, hι, hκ, G, height, center, hheight, -, hcent, hlo, hhi, halg, hswitch,
      u, hu, -⟩ := exists_slice_interval_system_of_le_width hn hV heinf hfcenter
        (fun i ↦ (heactive i).le) (fun i ↦ hstep' (M + i)) hef width
        (fun i ↦ (hwidth (y i) (mem_range_self i)).2.2 i rfl)
  have hheight' (i : ι) : height i ∈ range y := by
    obtain ⟨j, hj⟩ := hheight i
    exact ⟨j, hj.symm⟩
  have hlt (i : ι) : height i ^ 2 < r ^ 2 := by
    obtain ⟨j, hj⟩ := hheight i
    exact hj.symm ▸ heheight j
  exact (lt_irrefl _) (G.criticalRadius_lt_of_slice_velocity hD₀ (halg hVa)
    (dist_nonneg.trans (hactive 0)) hV height center width hlt hcent
    (fun i ↦ (hwidth (height i) (hheight' i)).1) hlo hhi
    (fun i ↦ (hwidth (height i) (hheight' i)).2.1) hswitch ⟨u, hu⟩)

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
  obtain ⟨S, q, hS, hq, hcomb⟩ :=
    exists_isAlgebraic_affine_boundary_slice_width_of_parallel_slices hn hV hinf
      hcenter hactive hstep hf
  exact ⟨S, q, fun y hy ↦ ⟨boundarySliceHeights_subset_recurrentSliceHeights (hS y hy).1,
    (hS y hy).2⟩, hq, hcomb⟩

/-- The positive half-widths of a critical switch ray at heights approached arbitrarily
close to the boundary have an algebraic rational affine combination. -/
theorem IsSwitchRay.exists_isAlgebraic_affine_boundary_slice_width {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (hV : ‖V‖ = 1) (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ (S : Finset ℝ) (q : ℝ → ℚ),
      (∀ y ∈ S, y ∈ boundarySliceHeights (criticalRadius n) p V a ∧ y ^ 2 < criticalRadius n ^ 2) ∧
      ∑ y ∈ S, q y = 1 ∧
      IsAlgebraic ℚ (∑ y ∈ S, (q y : ℝ) * √(criticalRadius n ^ 2 - y ^ 2)) := by
  exact exists_isAlgebraic_affine_boundary_slice_width_of_parallel_slices hn hV
    (infinite_range_of_injective_switch_states h.injective h.center)
    h.center h.active h.step hf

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
