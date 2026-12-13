/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ParallelSlices
public import TDCSG.CriticalRadius.RaySplit
import TDCSG.CriticalRadius.AlgebraicContacts
import TDCSG.CriticalRadius.IntervalPositiveWidths
import Mathlib.Order.Filter.Finite

/-!
# A nonnegative relation among recurrent slice widths

Every infinite critical switch walk on finitely many parallel slices has a rational
convex combination of half-widths with positive algebraic value. The heights in the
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

/-- Every tail of an infinite switch walk contains the states of a ray strictly inside
the disk. -/
theorem exists_strict_switch_ray_in_tail {n : ℕ} (hn : n ≠ 0) {r : ℝ}
    {p : ℂ} {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ r)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (N : ℕ) :
    ∃ e f : ℕ → ℂ, IsSwitchRay n r p e f ∧ (range e).Infinite ∧
      (∀ i, dist p (e i) < r) ∧ ∀ i, ∃ j ≥ N, a j = e i ∧ c j = f i := by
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
  exact ⟨e, f, ⟨fun _ _ h ↦ Nat.add_left_cancel (hinj h), hfcenter,
    fun i ↦ (heactive i).le, fun i ↦ hstep' (M + i)⟩, heinf, heactive, fun i ↦ hb (M + i)⟩

/-- A point strictly inside a disk lies on a slice of positive half-width. -/
theorem slice_height_sq_lt {p V z : ℂ} (hV : ‖V‖ = 1) {r : ℝ}
    (hz : dist p z < r) : ((z - p) / V).im ^ 2 < r ^ 2 := by
  have hn : ‖(z - p) / V‖ < r := by
    rw [norm_div, hV, div_one, ← dist_eq_norm, dist_comm]
    exact hz
  have hs := (sq_lt_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hn.le)).2 hn
  rw [Complex.sq_norm, normSq_apply] at hs
  nlinarith only [hs, sq_nonneg ((z - p) / V).re]

/-- A weakly inward deformation of all positive boundary widths fixes a boundary slice
on the nonnegative side of each transverse direction. Otherwise a common small transverse
shift would place the surviving component inside a strictly smaller disk. -/
theorem exists_boundary_slice_of_weakInward {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite)
    (D : ℝ →ₗ[ℚ] ℝ) (hD₀ : ∀ x, IsAlgebraic ℚ x → D x = 0)
    (hD : ∀ y ∈ boundarySliceHeights (criticalRadius n) p V a, y ^ 2 < criticalRadius n ^ 2 →
      D (√(criticalRadius n ^ 2 - y ^ 2)) ≤ 0) (σ : ℝ) :
    ∃ y ∈ boundarySliceHeights (criticalRadius n) p V a, y ^ 2 < criticalRadius n ^ 2 ∧
      D (√(criticalRadius n ^ 2 - y ^ 2)) = 0 ∧ 0 ≤ σ * y := by
  by_contra! hsign
  let r := criticalRadius n
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
  obtain ⟨δ, hδ, N, hN⟩ := exists_uniform_slack_tail hf r
  obtain ⟨e, f, hray, heinf, heactive, hb⟩ :=
    exists_strict_switch_ray_in_tail hn hinf hcenter hactive hstep N
  have hef : (range fun i ↦ ((e i - p) / V).im).Finite := hf.subset (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, -, hj, -⟩ := hb i
    exact ⟨j, congrArg (fun z ↦ ((z - p) / V).im) hj⟩)
  let y (i : ℕ) := ((e i - p) / V).im
  have hesmall (i : ℕ) (hi : y i ∉ boundarySliceHeights r p V a) : dist p (e i) ≤ r - δ := by
    obtain ⟨j, hj, heq, -⟩ := hb i
    rw [← heq]
    exact hN j hj (by simpa only [heq] using hi)
  have heheight (i : ℕ) : y i ^ 2 < r ^ 2 := slice_height_sq_lt hV (heactive i)
  let b (z : ℝ) := √(r ^ 2 - z ^ 2)
  -- Noncontact slices have room for strictly narrower rational bounds, which stay fixed.
  have hchoose (z : ℝ) : ∃ w, z ∈ range y →
      w ≤ b z ∧ D w ≤ 0 ∧ (w = b z → z ∈ boundarySliceHeights r p V a) ∧
        ∀ i, y i = z → |((e i - p) / V).re| ≤ w := by
    by_cases hz : z ∈ range y
    · obtain ⟨j, hj⟩ := hz
      by_cases hzb : z ∈ boundarySliceHeights r p V a
      · refine ⟨b z, fun _ ↦ ⟨le_rfl, hD z hzb (hj ▸ heheight j), fun _ ↦ hzb, fun i hi ↦ ?_⟩⟩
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
        obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn hlt
        refine ⟨q, fun _ ↦ ⟨hq₁.le, (hD₀ _ (isAlgebraic_ratCast ℚ q)).le,
          fun he ↦ (hq₁.ne he).elim, fun i hi ↦ ?_⟩⟩
        refine le_trans ?_ hq₀.le
        change |((e i - p) / V).re| ≤ √((r - δ) ^ 2 - z ^ 2)
        rw [← hi]
        exact abs_re_div_le_slice_halfWidth hV (hsmall i hi)
    · exact ⟨0, fun h ↦ (hz h).elim⟩
  choose width hwidth using hchoose
  obtain ⟨ι, κ, hι, hκ, G, height, center, hheight, -, hcent, hlo, hhi, halg, hswitch,
      u, hu, -⟩ := exists_slice_interval_system_of_le_width hn hV heinf hray.center
        hray.active hray.step hef width
        (fun i ↦ (hwidth (y i) (mem_range_self i)).2.2.2 i rfl)
  have hheight' (i : ι) : height i ∈ range y := by
    obtain ⟨j, hj⟩ := hheight i
    exact ⟨j, hj.symm⟩
  have hlt (i : ι) : height i ^ 2 < r ^ 2 := by
    obtain ⟨j, hj⟩ := hheight i
    exact hj.symm ▸ heheight j
  have hin : G.WeakInward D := by
    refine ⟨hD₀, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hlo, map_neg]
      exact neg_nonneg.mpr (hwidth (height i) (hheight' i)).2.1
    · rw [hhi]
      exact (hwidth (height i) (hheight' i)).2.1
  refine (lt_irrefl _) (G.criticalRadius_lt_of_weakInward_slices hin (halg hVa)
    (dist_nonneg.trans (hactive 0)) hV height center width hlt hcent
    (fun i ↦ (hwidth (height i) (hheight' i)).1) hlo hhi hswitch (σ := σ) ?_ ⟨u, hu⟩)
  intro i hi heq
  exact hsign (height i) ((hwidth (height i) (hheight' i)).2.2.1 heq) (hlt i) (heq ▸ hi)

/-- At the critical radius, a rational convex combination of positive half-widths at
heights approached arbitrarily close to the boundary has positive algebraic value. -/
theorem exists_pos_isAlgebraic_convex_boundary_slice_width_of_parallel_slices {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ (S : Finset ℝ) (q : ℝ → ℚ),
      (∀ y ∈ S, y ∈ boundarySliceHeights (criticalRadius n) p V a ∧ y ^ 2 < criticalRadius n ^ 2) ∧
      (∀ y, 0 ≤ q y) ∧ ∑ y ∈ S, q y = 1 ∧
      0 < ∑ y ∈ S, (q y : ℝ) * √(criticalRadius n ^ 2 - y ^ 2) ∧
      IsAlgebraic ℚ (∑ y ∈ S, (q y : ℝ) * √(criticalRadius n ^ 2 - y ^ 2)) := by
  classical
  let r := criticalRadius n
  let T := {y | y ∈ boundarySliceHeights r p V a ∧ y ^ 2 < r ^ 2}
  have hT : T.Finite := hf.subset fun _ hy ↦ (boundarySliceHeights_subset_recurrentSliceHeights
    hy.1).exists
  let S := hT.toFinset
  let b (z : ℝ) := √(r ^ 2 - z ^ 2)
  have hbpos (z : S) : 0 < b z :=
    Real.sqrt_pos.mpr (sub_pos.mpr (hT.mem_toFinset.mp z.property).2)
  have hno (D : ℝ →ₗ[ℚ] ℝ) (hD₀ : ∀ x, IsAlgebraic ℚ x → D x = 0)
      (hD : ∀ z : S, D (b z) < 0) : False := by
    have hneg (z : ℝ) (hz : z ∈ T) : D (b z) < 0 :=
      hD ⟨z, hT.mem_toFinset.mpr hz⟩
    obtain ⟨z, hz, hlt, heq, -⟩ := exists_boundary_slice_of_weakInward hn hV hinf
      hcenter hactive hstep hf D hD₀ (fun z hz hlt ↦ (hneg z ⟨hz, hlt⟩).le) 0
    exact (hneg z ⟨hz, hlt⟩).ne heq
  obtain ⟨q, hq, hsum, hval, halg⟩ :=
    IntervalSystem.exists_pos_isAlgebraic_convex_combination_of_no_inward_velocity
      (fun z : S ↦ b z) hbpos hno
  let q' (z : ℝ) := if hz : z ∈ S then q ⟨z, hz⟩ else 0
  have hq' (z : S) : q' z = q z := by simp [q', z.property]
  have hnonneg (z : ℝ) : 0 ≤ q' z := by
    unfold q'
    split
    · exact hq _
    · exact le_rfl
  refine ⟨S, q', fun z hz ↦ hT.mem_toFinset.mp hz, hnonneg, ?_, ?_, ?_⟩
  · rwa [← Finset.sum_coe_sort, Finset.sum_congr rfl (fun z _ ↦ hq' z)]
  · rw [← Finset.sum_coe_sort]
    simpa only [hq', Rat.smul_def, b] using hval
  · rw [← Finset.sum_coe_sort]
    simpa only [hq', Rat.smul_def, b] using halg

/-- Recurrent positive half-widths on a critical walk have a rational convex combination
with positive algebraic value. -/
theorem exists_pos_isAlgebraic_convex_slice_width_of_parallel_slices {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ (S : Finset ℝ) (q : ℝ → ℚ),
      (∀ y ∈ S, y ∈ recurrentSliceHeights p V a ∧ y ^ 2 < criticalRadius n ^ 2) ∧
      (∀ y, 0 ≤ q y) ∧ ∑ y ∈ S, q y = 1 ∧
      0 < ∑ y ∈ S, (q y : ℝ) * √(criticalRadius n ^ 2 - y ^ 2) ∧
      IsAlgebraic ℚ (∑ y ∈ S, (q y : ℝ) * √(criticalRadius n ^ 2 - y ^ 2)) := by
  obtain ⟨S, q, hS, hq, hsum, hval, halg⟩ :=
    exists_pos_isAlgebraic_convex_boundary_slice_width_of_parallel_slices hn hV hinf
      hcenter hactive hstep hf
  exact ⟨S, q, fun y hy ↦ ⟨boundarySliceHeights_subset_recurrentSliceHeights (hS y hy).1,
    (hS y hy).2⟩, hq, hsum, hval, halg⟩

/-- A critical switch ray gives positive algebraic value using only half-widths of
slices approached arbitrarily close to the boundary. -/
theorem IsSwitchRay.exists_pos_isAlgebraic_convex_boundary_slice_width {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (hV : ‖V‖ = 1) (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ (S : Finset ℝ) (q : ℝ → ℚ),
      (∀ y ∈ S, y ∈ boundarySliceHeights (criticalRadius n) p V a ∧ y ^ 2 < criticalRadius n ^ 2) ∧
      (∀ y, 0 ≤ q y) ∧ ∑ y ∈ S, q y = 1 ∧
      0 < ∑ y ∈ S, (q y : ℝ) * √(criticalRadius n ^ 2 - y ^ 2) ∧
      IsAlgebraic ℚ (∑ y ∈ S, (q y : ℝ) * √(criticalRadius n ^ 2 - y ^ 2)) :=
  exists_pos_isAlgebraic_convex_boundary_slice_width_of_parallel_slices hn hV
    (infinite_range_of_injective_switch_states h.injective h.center)
    h.center h.active h.step hf

/-- The positive recurrent half-widths of a critical switch ray admit a rational
convex combination with positive algebraic value. -/
theorem IsSwitchRay.exists_pos_isAlgebraic_convex_slice_width {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} {a c : ℕ → ℂ} (h : IsSwitchRay n (criticalRadius n) p a c)
    (hV : ‖V‖ = 1) (hf : (range fun i ↦ ((a i - p) / V).im).Finite) :
    ∃ (S : Finset ℝ) (q : ℝ → ℚ),
      (∀ y ∈ S, y ∈ recurrentSliceHeights p V a ∧ y ^ 2 < criticalRadius n ^ 2) ∧
      (∀ y, 0 ≤ q y) ∧ ∑ y ∈ S, q y = 1 ∧
      0 < ∑ y ∈ S, (q y : ℝ) * √(criticalRadius n ^ 2 - y ^ 2) ∧
      IsAlgebraic ℚ (∑ y ∈ S, (q y : ℝ) * √(criticalRadius n ^ 2 - y ^ 2)) :=
  exists_pos_isAlgebraic_convex_slice_width_of_parallel_slices hn hV
    (infinite_range_of_injective_switch_states h.injective h.center)
    h.center h.active h.step hf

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
  obtain ⟨S, q, hS, _, hsum, _, halg⟩ :=
    exists_pos_isAlgebraic_convex_boundary_slice_width_of_parallel_slices hn hV hinf
      hcenter hactive hstep hf
  exact ⟨S, q, hS, hsum, halg⟩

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
