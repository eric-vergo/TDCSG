/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ParallelSlices
import TDCSG.CriticalRadius.AlgebraicContacts

/-!
# Switch walks on algebraic lines

An injective switch walk covered by finitely many algebraic lines eventually follows
parallel lines. The parallel-slice theorem then gives algebraicity at the critical radius.
-/

@[expose] public section

namespace TDCSG.CriticalRadius

open Complex Polynomial Set
open scoped Real

/-- Every point of `S` lies on one of finitely many real affine lines in `ℂ` with
algebraic anchors and directions. A zero direction represents a singleton. -/
def CoveredByAlgebraicLines (S : Set ℂ) : Prop :=
  ∃ T : Finset (ℂ × ℂ), (∀ l ∈ T, IsAlgebraic ℚ l.1 ∧ IsAlgebraic ℚ l.2) ∧
    ∀ x ∈ S, ∃ l ∈ T, ∃ t : ℝ, x = l.1 + (t : ℂ) * l.2

/-- Past a finite prefix, every value of a finite-range sequence occurs at another index. -/
private theorem exists_repeated_value_on_tail {α : Type*} (f : ℕ → α)
    (hf : (range f).Finite) : ∃ N, ∀ i, N ≤ i → ∃ j, j ≠ i ∧ f j = f i := by
  let S : Set ℕ := {i | ∀ j, f j = f i → j = i}
  have hS : S.Finite := (hf.subset (image_subset_range f S)).of_finite_image (by
    intro i hi j _ hij
    exact (hi j hij.symm).symm)
  obtain ⟨B, hB⟩ := bddAbove_def.mp hS.bddAbove
  refine ⟨B + 1, fun i hi ↦ ?_⟩
  by_contra h
  have hs : i ∈ S := fun j hj ↦ by
    by_contra hji
    exact h ⟨j, hji, hj⟩
  exact (Nat.not_succ_le_self B) (hi.trans (hB i hs))

/-- When a step repeats with the same line labels, displacement, and source center,
the difference between the two source points is a nonzero real multiple of both
line directions. Far enough along the walk, every step has such a repetition. -/
private theorem exists_parallel_tail {p : ℂ} {a c : ℕ → ℂ} {l : ℕ → ℂ × ℂ} {t : ℕ → ℝ}
    (hpos : ∀ i, a i - p = (l i).1 + (t i : ℂ) * (l i).2)
    (hinj : Function.Injective (fun i ↦ (a i, c i))) (hl : (range l).Finite)
    (hc : (range c).Finite) (hδ : (range fun i ↦ a (i + 1) - a i).Finite) :
    ∃ N, (l N).2 ≠ 0 ∧ ∀ i, ∃ s : ℝ, (l (N + i)).2 = (s : ℂ) * (l N).2 := by
  let δ (i : ℕ) := a (i + 1) - a i
  let color (i : ℕ) := (l i, l (i + 1), δ i, c i)
  have hcolor : (range color).Finite := by
    refine (hl.prod (hl.prod (hδ.prod hc))).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨mem_range_self i, mem_range_self (i + 1), mem_range_self i, mem_range_self i⟩
  obtain ⟨N, hrepeat⟩ := exists_repeated_value_on_tail color hcolor
  have hdiff (i j : ℕ) (hij : l j = l i) :
      a j - a i = ((t j - t i : ℝ) : ℂ) * (l i).2 := by
    have hj := hpos j
    rw [hij] at hj
    rw [ofReal_sub]
    linear_combination hj - hpos i
  have hparallel (i : ℕ) (hi : N ≤ i) :
      (l i).2 ≠ 0 ∧ ∃ s : ℝ, (l (i + 1)).2 = (s : ℂ) * (l i).2 := by
    obtain ⟨j, hji, hj⟩ := hrepeat i hi
    have ⟨h₁, h₂, hshift, hcenter⟩ : l j = l i ∧ l (j + 1) = l (i + 1) ∧
        δ j = δ i ∧ c j = c i := by
      simpa only [color, Prod.mk.injEq] using hj
    have hd : a j - a i ≠ 0 :=
      fun h ↦ hji (hinj (Prod.ext (sub_eq_zero.mp h) hcenter))
    have heq : a (j + 1) - a (i + 1) = a j - a i := by
      dsimp only [δ] at hshift
      linear_combination hshift
    have hmul := (hdiff i j h₁).symm.trans (heq.symm.trans (hdiff (i + 1) (j + 1) h₂))
    have ht : t (j + 1) - t (i + 1) ≠ 0 := by
      intro h
      apply hd
      rw [← heq, hdiff _ _ h₂, h, ofReal_zero, zero_mul]
    refine ⟨fun h ↦ hd (by rw [hdiff i j h₁, h, mul_zero]),
      (t j - t i) / (t (j + 1) - t (i + 1)), ?_⟩
    rw [ofReal_div, div_mul_eq_mul_div]
    exact (eq_div_iff (ofReal_ne_zero.mpr ht)).2 ((mul_comm _ _).trans hmul.symm)
  refine ⟨N, (hparallel N le_rfl).1, ?_⟩
  intro i
  induction i with
  | zero => exact ⟨1, by simp⟩
  | succ i ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨z, hz⟩ := (hparallel (N + i) (Nat.le_add_right N i)).2
    refine ⟨z * s, ?_⟩
    rw [← Nat.add_assoc, hz, hs, ofReal_mul, mul_assoc]

/-- An infinite switch walk at the critical radius forces algebraicity if its positions
relative to the seed lie on finitely many algebraic lines. -/
theorem isAlgebraic_criticalRadius_of_algebraic_lines {n : ℕ} (hn : n ≠ 0) {p : ℂ}
    {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hcover : CoveredByAlgebraicLines (range fun i ↦ a i - p)) :
    IsAlgebraic ℚ (criticalRadius n) := by
  classical
  obtain ⟨a', c', hinj, hsub, hstep'⟩ :=
    exists_injective_switch_walk_in_range hn hinf hcenter hactive hstep
  have hmem (i : ℕ) : ∃ j, (a j, c j) = (a' i, c' i) := hsub (mem_range_self i)
  choose j hj using hmem
  have ha' (i : ℕ) : a (j i) = a' i := congrArg Prod.fst (hj i)
  have hc' (i : ℕ) : c (j i) = c' i := congrArg Prod.snd (hj i)
  have hcenter' (i : ℕ) : c' i ∈ ({leftCenter, rightCenter} : Set ℂ) :=
    hc' i ▸ hcenter (j i)
  have hcenters : (range c').Finite := ((finite_singleton rightCenter).insert leftCenter).subset (by
    rintro _ ⟨i, rfl⟩
    exact hcenter' i)
  obtain ⟨T, hT, hcover⟩ := hcover
  have hlines (i : ℕ) : ∃ l ∈ T, ∃ t : ℝ, a' i - p = l.1 + (t : ℂ) * l.2 := by
    apply hcover
    exact ⟨j i, congrArg (· - p) (ha' i)⟩
  choose l hl t hpos using hlines
  have hfinite : (range l).Finite := T.finite_toSet.subset (range_subset_iff.2 hl)
  obtain ⟨N, hdir, hparallel⟩ := exists_parallel_tail hpos hinj hfinite hcenters
    (finite_range_switch_displacement hn hcenter' hstep')
  let v := (l N).2
  let V := v / (‖v‖ : ℂ)
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hdir
  have hV : ‖V‖ = 1 := by
    dsimp only [V]
    rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hnorm]
  have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp (hV.trans_ne one_ne_zero)
  have hv : IsAlgebraic ℚ v := (hT _ (hl N)).2
  have hnormAlg : IsAlgebraic ℚ ‖v‖ := by
    simpa only [dist_zero_right] using isAlgebraic_dist hv isAlgebraic_zero
  have hVa : IsAlgebraic ℚ V := by
    dsimp only [V]
    rw [div_eq_mul_inv]
    exact hv.mul ((isAlgebraic_algebraMap_iff (R := ℚ) ofReal_injective).2 hnormAlg).inv
  have hscale : v = (‖v‖ : ℂ) * V := by
    dsimp only [V]
    rw [mul_comm, div_mul_cancel₀ _ (ofReal_ne_zero.mpr hnorm)]
  have hheight (i : ℕ) : ((a' (N + i) - p) / V).im = ((l (N + i)).1 / V).im := by
    obtain ⟨s, hs⟩ := hparallel i
    have hs' : (l (N + i)).2 = (s : ℂ) * ((‖v‖ : ℂ) * V) :=
      hs.trans (congrArg (fun z : ℂ ↦ (s : ℂ) * z) hscale)
    have hscaled : (t (N + i) : ℂ) * (l (N + i)).2 / V =
        ((t (N + i) * s * ‖v‖ : ℝ) : ℂ) := by
      rw [hs', ofReal_mul, ofReal_mul, ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ hV₀]
    rw [hpos, add_div, hscaled, add_im, ofReal_im, add_zero]
  refine isAlgebraic_criticalRadius_of_parallel_slices (p := p) (a := fun i ↦ a' (N + i))
    (c := fun i ↦ c' (N + i)) hn hV hVa ?_ (fun i ↦ hcenter' (N + i)) ?_ ?_ ?_ ?_
  · intro hfin
    have hpair : (range fun i ↦ (a' (N + i), c' (N + i))).Finite :=
      (hfin.prod hcenters).subset (by
        rintro _ ⟨i, rfl⟩
        exact ⟨mem_range_self i, mem_range_self (N + i)⟩)
    exact infinite_range_of_injective (fun _ _ h ↦ Nat.add_left_cancel (hinj h)) hpair
  · intro i
    rw [← ha' (N + i)]
    exact hactive (j (N + i))
  · intro i
    simpa only [Nat.add_assoc] using hstep' (N + i)
  · refine (T.finite_toSet.image fun l ↦ (l.1 / V).im).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨l (N + i), hl (N + i), (hheight i).symm⟩
  · intro i
    rw [hheight i, div_eq_mul_inv]
    exact isAlgebraic_im ((hT _ (hl (N + i))).1.mul hVa.inv)

/-- An infinite restricted orbit in a set covered by finitely many algebraic lines
forces the critical radius to be algebraic. -/
theorem isAlgebraic_criticalRadius_of_infinite_restrictedOrbit_algebraic_lines
    {n : ℕ} {K : Set ℂ} {p : ℂ} (hn : n ≠ 0) (hK : CoveredByAlgebraicLines K)
    (hp : (restrictedOrbit n (criticalRadius n) K p).Infinite) :
    IsAlgebraic ℚ (criticalRadius n) := by
  classical
  obtain ⟨a, c, _, ha, hc, hactive, hstep, _, heval⟩ :=
    SwitchWalk.exists_of_infinite_restrictedOrbit hn hp
  apply isAlgebraic_criticalRadius_of_algebraic_lines hn ha hc hactive hstep
  obtain ⟨T, hT, hcover⟩ := hK
  let centers : Finset ℂ := {leftCenter, rightCenter}
  let pullback (v : (ℂ × ℂ) × ℂ × ℂ) : ℂ × ℂ :=
    ((v.2.1 - v.1.1) / v.2.2, -v.1.2 / v.2.2)
  refine ⟨(T.product (centers.product (nthRootsFinset n (1 : ℂ)))).image pullback, ?_, ?_⟩
  · intro l hl
    obtain ⟨⟨u, b, z⟩, hv, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hu, hbz⟩ := Finset.mem_product.mp hv
    obtain ⟨hb, hz⟩ := Finset.mem_product.mp hbz
    have hbalg : IsAlgebraic ℚ b :=
      isAlgebraic_of_mem_centers (by simpa [centers] using hb)
    have hzalg : IsAlgebraic ℚ z :=
      isAlgebraic_of_pow_eq_one hn ((mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).1 hz)
    obtain ⟨hanchor, hdir⟩ := hT _ hu
    simpa only [pullback, div_eq_mul_inv] using
      ⟨(hbalg.sub hanchor).mul hzalg.inv, hdir.neg.mul hzalg.inv⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨z, hz, hi⟩ := heval i
    obtain ⟨l, hl, t, ht⟩ := hcover _ hi
    have hc' : c i ∈ centers := by simpa [centers] using hc i
    have hz₀ : z ≠ 0 := ne_zero_of_mem_nthRootsFinset one_ne_zero hz
    refine ⟨pullback (l, c i, z), Finset.mem_image_of_mem _ (Finset.mem_product.2
      ⟨hl, Finset.mem_product.2 ⟨hc', hz⟩⟩), t, ?_⟩
    calc
      a i - p = (c i - (c i + z * (p - a i))) / z := by
        apply (eq_div_iff hz₀).2
        ring
      _ = (pullback (l, c i, z)).1 + (t : ℂ) * (pullback (l, c i, z)).2 := by
        rw [ht]
        dsimp only [pullback]
        ring

end TDCSG.CriticalRadius

end
