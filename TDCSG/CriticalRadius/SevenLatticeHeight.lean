/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.SevenLatticeConnection

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis
import TDCSG.CriticalRadius.CosetWalk
import TDCSG.CriticalRadius.DenseGenerators
import TDCSG.CriticalRadius.QuarticCosets

/-!
# The integer levels of the order-seven lattice walk

Adjoining the level step to the lattice gives a dense subgroup with a proper integer
height. The kernel is the lattice. A bounded walk of infinite spatial range must
cross arbitrarily many levels through edges of direction `1`. The open lens obstruction
prevents such a walk at any radius below `√2`.
-/

@[expose] public section

open Complex Metric Polynomial Set

namespace TDCSG.Seven.LatticeWalk

open CriticalRadius

private theorem nat_smul_levelStep_ne (k : ℕ) (hk : 0 < k) (i j : ℤ) :
    k • levelStep ≠ i • verticalStep + j • columnStep := by
  let q := clockwiseRoot
  have hroot : IsPrimitiveRoot q 7 := isPrimitiveRoot_factor (by decide)
  have hq : q ≠ 0 := hroot.ne_zero (by decide)
  have hprime : Nat.Prime 7 := by decide
  have hdegree : (minpoly ℚ q).natDegree = 6 := by
    rw [← cyclotomic_eq_minpoly_rat hroot hprime.pos, natDegree_cyclotomic,
      Nat.totient_prime hprime]
  have hle : 5 ≤ (minpoly ℚ q).natDegree := by rw [hdegree]; decide
  have hind : LinearIndependent ℚ (fun a : Fin 5 ↦ q ^ (a : ℕ)) :=
    (linearIndependent_pow q).comp (Fin.castLEEmb hle) (Fin.castLEEmb hle).injective
  intro he
  change k • (1 - q) = i • (q⁻¹ - q) + j • (q - q ^ 3) at he
  simp only [nsmul_eq_mul, zsmul_eq_mul] at he
  -- Multiplication by `q` clears the inverse and gives a relation of degree four.
  let a : Fin 5 → ℚ := ![-i, k, (i : ℚ) - j - k, 0, j]
  have hsum : ∑ t : Fin 5, a t • q ^ (t : ℕ) = 0 := by
    simp [a, Fin.sum_univ_succ, Algebra.smul_def]
    field_simp [hq] at he
    linear_combination he
  have hzero := Fintype.linearIndependent_iff.mp hind a hsum
  exact (Nat.ne_of_gt hk) (by exact_mod_cast (show (k : ℚ) = 0 from hzero 1))

/-- The lattice and level step lie in a dense subgroup with a proper integer height.
The lattice is exactly the zero level, and the level step has height one. -/
theorem exists_dense_lattice_height :
    ∃ (H : AddSubgroup ℂ) (height : H →+ ℤ) (hD : levelStep ∈ H),
      Dense (H : Set ℂ) ∧
      (∀ (B : ℤ) (R : ℝ), {z : H | |height z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite) ∧
      lattice ≤ H ∧ height ⟨levelStep, hD⟩ = 1 ∧
      ∀ z : H, height z = 0 ↔ (z : ℂ) ∈ lattice := by
  have hdet : determinant verticalStep columnStep ≠ 0 := by
    rw [determinant, verticalStep_re, verticalStep_im, columnStep_re, zero_mul, zero_sub]
    have hw : columnWidth ≠ 0 := by linarith only [columnWidth_bounds.1]
    have hs : directionADepth ≠ 0 := by linarith only [directionADepth_bounds.1]
    have hspacing : 2 * directionADepth ≠ 0 := mul_ne_zero (by norm_num) hs
    exact mul_ne_zero (by norm_num) (neg_ne_zero.mpr (mul_ne_zero hspacing hw))
  obtain ⟨H, h, hD, hproper, hv, hw, hone, hker⟩ :=
    exists_addSubgroup_with_proper_height_and_kernel hdet nat_smul_levelStep_ne
  have hlattice : lattice ≤ H := by
    intro z hz
    obtain ⟨i, j, rfl⟩ := mem_lattice.mp hz
    exact H.add_mem (H.zsmul_mem hv i) (H.zsmul_mem hw j)
  have hdense : Dense (H : Set ℂ) := by
    apply dense_of_mem_rotation_differences (n := 7) (by decide)
    · change 2 * levelStep ∈ H
      simpa only [nsmul_eq_mul, Nat.cast_ofNat] using H.nsmul_mem hD 2
    · change 2 * (1 - directionB) ∈ H
      rw [show 1 - directionB = levelStep - verticalStep by unfold levelStep verticalStep; abel]
      simpa only [nsmul_eq_mul, Nat.cast_ofNat] using H.nsmul_mem (H.sub_mem hD hv) 2
    · change 2 * (1 - directionC) ∈ H
      rw [show 1 - directionC = levelStep + columnStep by unfold levelStep columnStep; abel]
      simpa only [nsmul_eq_mul, Nat.cast_ofNat] using H.nsmul_mem (H.add_mem hD hw) 2
  exact ⟨H, h, hD, hdense, hproper, hlattice, hone, fun z ↦ (hker z).trans mem_lattice.symm⟩

/-- Remove the first direction from a right vertex to express its position in the left lattice. -/
noncomputable def levelOffset (u : ℂ × Bool) : ℂ :=
  u.1 - if u.2 then directionA else 0

private theorem levelOffset_sub (x y : ℂ) :
    levelOffset (y, true) - levelOffset (x, false) = y - x - directionA := by
  simp [levelOffset]
  abel

private theorem direction_delta {x y : ℂ}
    (h : y - x ∈ ({1, directionA, directionB, directionC} : Set ℂ)) :
    y - x - directionA ∈ lattice ∨ (y = x + 1 ∧ y - x - directionA = levelStep) := by
  simp only [mem_insert_iff, mem_singleton_iff] at h
  rcases h with h | h | h | h
  · exact .inr ⟨by rw [sub_eq_iff_eq_add] at h; rwa [add_comm], by rw [h, levelStep]⟩
  · rw [h, sub_self]
    exact .inl (zero_mem _)
  · rw [h, ← verticalStep]
    exact .inl (mem_lattice.mpr ⟨1, 0, by simp⟩)
  · rw [h, show directionC - directionA = -columnStep by rw [columnStep, neg_sub]]
    exact .inl (mem_lattice.mpr ⟨0, -1, by simp⟩)

private theorem Step.delta {R : ℝ} {u v : ℂ × Bool} (h : Step R u v) :
    levelOffset v - levelOffset u ∈ lattice ∨
      (levelOffset v - levelOffset u = levelStep ∧ u.2 = false ∧ v.1 = u.1 + 1) ∨
      (levelOffset v - levelOffset u = -levelStep ∧ v.2 = false ∧ u.1 = v.1 + 1) := by
  cases h with
  | forward _ _ hdir =>
    rw [levelOffset_sub]
    rcases direction_delta hdir with h | ⟨heq, h⟩
    · exact .inl h
    · exact .inr (.inl ⟨h, rfl, heq⟩)
  | reverse _ _ hdir =>
    rw [← neg_sub, levelOffset_sub]
    rcases direction_delta hdir with h | ⟨heq, h⟩
    · exact .inl (lattice.neg_mem h)
    · exact .inr (.inr ⟨congrArg Neg.neg h, rfl, heq⟩)

/-- The source of a step lies in the radius bound. -/
theorem Step.norm_source {R : ℝ} {u v : ℂ × Bool} (h : Step R u v) : ‖u.1‖ ≤ R := by
  cases h <;> assumption

/-- A step changes its lattice offset by an element of the subgroup containing the
lattice and the level step. -/
theorem Step.levelOffset_sub_mem {R : ℝ} {u v : ℂ × Bool} (h : Step R u v)
    {H : AddSubgroup ℂ} (hlattice : lattice ≤ H) (hD : levelStep ∈ H) :
    levelOffset v - levelOffset u ∈ H := by
  rcases h.delta with hlat | ⟨he, -, -⟩ | ⟨he, -, -⟩
  · exact hlattice hlat
  · exact he.symm ▸ hD
  · exact he.symm ▸ H.neg_mem hD

private theorem exists_up_crossing {height : ℕ → ℤ} {k : ℤ}
    (hstep : ∀ i, height (i + 1) ≤ height i + 1) (hinit : height 0 ≤ k)
    (hgoal : ∃ i, k < height i) : ∃ i, height i = k ∧ height (i + 1) = k + 1 := by
  have hmin := Nat.find_spec hgoal
  cases hi : Nat.find hgoal with
  | zero => rw [hi] at hmin; omega
  | succ i =>
    have hprev : height i ≤ k := le_of_not_gt (Nat.find_min hgoal (hi.symm ▸ Nat.lt_succ_self i))
    rw [hi] at hmin
    have hnext := hstep i
    exact ⟨i, by omega, by omega⟩

/-- Every normalized lattice walk of infinite spatial range has radius at least `√2`. -/
theorem sqrt_two_le_of_infinite_step_walk {R : ℝ} (v : ℕ → ℂ × Bool)
    (hinf : (range fun i ↦ (v i).1).Infinite) (hstep : ∀ i, Step R (v i) (v (i + 1))) :
    Real.sqrt 2 ≤ R := by
  by_contra! hR
  obtain ⟨H, h, hD, hdense, hproper, hlattice, hone, hker⟩ := exists_dense_lattice_height
  let x₀ := levelOffset (v 0)
  have hnorm (i : ℕ) : ‖(v i).1‖ ≤ R := (hstep i).norm_source
  have hmem (i : ℕ) : levelOffset (v i) - x₀ ∈ H := by
    induction i with
    | zero => simpa only [x₀, sub_self] using H.zero_mem
    | succ i ih =>
      convert H.add_mem ((hstep i).levelOffset_sub_mem hlattice hD) ih using 1
      abel
  let g (i : ℕ) : H := ⟨levelOffset (v i) - x₀, hmem i⟩
  let height (i : ℕ) := h (g i)
  have hzero : height 0 = 0 := by
    have heq : g 0 = 0 := Subtype.ext (sub_self x₀)
    simp [height, heq]
  have hchange (i : ℕ) : height (i + 1) = height i ∨
      (height (i + 1) = height i + 1 ∧ (v i).2 = false ∧ (v (i + 1)).1 = (v i).1 + 1) ∨
      (height (i + 1) = height i - 1 ∧ (v (i + 1)).2 = false ∧ (v i).1 = (v (i + 1)).1 + 1) := by
    have he : ((g (i + 1) - g i : H) : ℂ) = levelOffset (v (i + 1)) - levelOffset (v i) := by
      change levelOffset (v (i + 1)) - x₀ - (levelOffset (v i) - x₀) = _
      abel
    rcases (hstep i).delta with hlat | ⟨hD', hleft, hpos⟩ | ⟨hD', hleft, hpos⟩
    · have hh := (hker (g (i + 1) - g i)).2 (he.symm ▸ hlat)
      rw [map_sub] at hh
      exact .inl (sub_eq_zero.mp hh)
    · have heq : g (i + 1) - g i = ⟨levelStep, hD⟩ := Subtype.ext (he.trans hD')
      have hh := congrArg h heq
      rw [map_sub, hone] at hh
      change height (i + 1) - height i = 1 at hh
      exact .inr (.inl ⟨by omega, hleft, hpos⟩)
    · have heq : g (i + 1) - g i = -(⟨levelStep, hD⟩ : H) := Subtype.ext (he.trans hD')
      have hh := congrArg h heq
      rw [map_sub, map_neg, hone] at hh
      change height (i + 1) - height i = -1 at hh
      exact .inr (.inr ⟨by omega, hleft, hpos⟩)
  have hbound (i : ℕ) : height (i + 1) ≤ height i + 1 ∧ -height (i + 1) ≤ -height i + 1 := by
    rcases hchange i with h | ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> omega
  -- Properness bounds the offsets in a finite height window, and each offset has two phases.
  have hunbounded : ¬BddAbove (range height) ∨ ¬BddAbove (range fun i ↦ -height i) := by
    by_contra! hbdd
    obtain ⟨U, hU⟩ := hbdd.1
    obtain ⟨L, hL⟩ := hbdd.2
    have hfin : (range g).Finite := (hproper (max L U) (R + ‖directionA‖ + ‖x₀‖)).subset (by
      rintro _ ⟨i, rfl⟩
      refine ⟨abs_le.mpr ⟨?_, (hU (mem_range_self i)).trans (le_max_right ..)⟩, ?_⟩
      · have hlo : -height i ≤ L := hL (mem_range_self i)
        exact neg_le.mp (hlo.trans (le_max_left ..))
      change ‖levelOffset (v i) - x₀‖ ≤ R + ‖directionA‖ + ‖x₀‖
      have hoff : ‖levelOffset (v i)‖ ≤ R + ‖directionA‖ :=
        (norm_sub_le ..).trans (add_le_add (hnorm i) (by split <;> simp))
      exact (norm_sub_le ..).trans (add_le_add_left hoff _))
    refine hinf (((hfin.image fun a : H ↦ (a : ℂ) + x₀).union
      (hfin.image fun a : H ↦ (a : ℂ) + x₀ + directionA)).subset ?_)
    rintro _ ⟨i, rfl⟩
    cases hs : (v i).2 with
    | false =>
      exact .inl ⟨g i, mem_range_self i, by simp [g, levelOffset, hs]⟩
    | true =>
      exact .inr ⟨g i, mem_range_self i, by simp [g, levelOffset, hs]⟩
  obtain ⟨z, hz⟩ := exists_lens_obstruction
  have hdense' : DenseRange H.subtype := by
    change Dense (range (Subtype.val : H → ℂ))
    rwa [Subtype.range_val]
  -- Translate a crossing at the approximating height into the obstructed lattice coset.
  have hlens (e : H) (hnear : dist (e : ℂ) (z - x₀) < Real.sqrt 2 - R) (i : ℕ)
      (hi : height i = h e) (hleft : (v i).2 = false) (hnext : ‖(v i).1 + 1‖ ≤ R) : False := by
    let d := (e : ℂ) - (z - x₀)
    let y := (v i).1 - d
    have hy : y - z = ((g i - e : H) : ℂ) := by
      change y - z = levelOffset (v i) - x₀ - (e : ℂ)
      simp only [y, d, levelOffset, hleft, Bool.false_eq_true, ite_false, sub_zero]
      abel
    have hker' : h (g i - e) = 0 := by rw [map_sub, show h (g i) = h e from hi, sub_self]
    have hdn : ‖d‖ < Real.sqrt 2 - R := by simpa only [dist_eq_norm, d] using hnear
    have hylat : y - z ∈ lattice := hy.symm ▸ (hker _).mp hker'
    rcases hz y hylat with hbad | hbad
    · change Real.sqrt 2 ≤ ‖(v i).1 - d‖ at hbad
      linarith only [hbad, hdn, hnorm i, norm_sub_le (v i).1 d]
    · rw [show y + 1 = (v i).1 + 1 - d by dsimp [y]; abel] at hbad
      linarith only [hbad, hdn, hnext, norm_sub_le ((v i).1 + 1) d]
  rcases hunbounded with hhigh | hlow
  · obtain ⟨e, he, he'⟩ := CosetWalk.exists_large_height_near h H.subtype hdense' hproper
      (z - x₀) (sub_pos.mpr hR) 0
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := not_bddAbove_iff.mp hhigh (h e)
    obtain ⟨i, hi, hi'⟩ := exists_up_crossing (fun n ↦ (hbound n).1)
      (hzero.symm ▸ he') ⟨j, hj⟩
    rcases hchange i with h | ⟨_, hleft, hright⟩ | ⟨h, -, -⟩
    · omega
    · exact hlens e he i hi hleft (hright ▸ hnorm (i + 1))
    · omega
  · obtain ⟨e, he, he'⟩ := CosetWalk.exists_large_height_near (-h) H.subtype hdense'
      (fun B R ↦ by simpa using hproper B R) (z - x₀) (sub_pos.mpr hR) 1
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := not_bddAbove_iff.mp hlow (-h e - 1)
    have hinit : -height 0 ≤ -h e - 1 := by
      change 1 ≤ -h e at he'
      omega
    obtain ⟨i, hi, hi'⟩ := exists_up_crossing (fun n ↦ (hbound n).2) hinit ⟨j, hj⟩
    rcases hchange i with h | ⟨h, -, -⟩ | ⟨_, hleft, hright⟩
    · omega
    · omega
    · exact hlens e he (i + 1) (by omega) hleft (hright ▸ hnorm i)

end TDCSG.Seven.LatticeWalk
