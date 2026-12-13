/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import TDCSG.Physics.Rhomb
public import TDCSG.CriticalRadius.Five.Confinement

/-!
# The two planes of the fivefold lattice

* For any primitive nth root, the sum of squared Fourier norms of an integer label is
  n times its squared Euclidean norm.
* On a fixed weight layer in five directions, the physical projection is injective.
  A bounded physical region and a bounded internal window select finitely many labels.
* Every point of the orbit of zero has a unique weight-zero lift. At and above the critical
  radius, the internal coordinates of these lifts escape every bounded window. Below it
  the internal coordinates are bounded.
* For orders seven, eight and twelve, bounded conjugate projections select only finitely
  many integer labels in the power basis.
-/

@[expose] public section

open Complex
open scoped Real goldenRatio ComplexConjugate

namespace TDCSG

namespace Lattice

variable {n : ℕ} {ω : ℂ}

/-- The positive-sign Fourier coefficient of an integer label, without normalization. -/
noncomputable def mode (ω : ℂ) (a : Fin n → ℤ) (k : ℕ) : ℂ :=
  ∑ j, (a j : ℂ) * (ω ^ j.val) ^ k

private theorem orthogonal (hw : IsPrimitiveRoot ω n) (i j : Fin n) :
    ∑ k : Fin n, (ω ^ i.val) ^ k.val * conj (ω ^ j.val) ^ k.val =
      if i = j then (n : ℂ) else 0 := by
  have hu : ω ^ j.val * conj (ω ^ j.val) = 1 := by
    rw [mul_conj', norm_pow, hw.norm'_eq_one (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt j.isLt))]
    simp
  simp only [← mul_pow]
  by_cases hij : i = j
  · simp only [hij, hu]; simp
  have hne : ω ^ i.val * conj (ω ^ j.val) ≠ 1 := by
    intro he
    apply hij
    exact Fin.ext (hw.pow_inj i.isLt j.isLt (mul_right_cancel₀
      (right_ne_zero_of_mul_eq_one hu) (he.trans hu.symm)))
  rw [ite_eq_right hij, Fin.sum_univ_eq_sum_range (fun k ↦ (ω ^ i.val * conj (ω ^ j.val)) ^ k),
    geom_sum_eq hne, mul_pow, ← map_pow, pow_right_comm ω i.val, pow_right_comm ω j.val,
    hw.pow_eq_one]
  simp

/-- Fourier inversion, with the normalization factor on the right. -/
theorem inversion (hw : IsPrimitiveRoot ω n) (a : Fin n → ℤ) (j : Fin n) :
    ∑ k : Fin n, mode ω a k.val * conj (ω ^ j.val) ^ k.val = (a j : ℂ) * n := by
  simp only [mode, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, orthogonal hw]
  simp

/-- Parseval's identity for the integer lattice in any number of directions. -/
theorem parseval (hw : IsPrimitiveRoot ω n) (a : Fin n → ℤ) :
    ∑ k : Fin n, ‖mode ω a k.val‖ ^ 2 = n * ∑ j, (a j : ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← mul_conj']
  conv_lhs =>
    arg 2
    ext k
    rhs
    unfold mode
  simp only [map_sum, map_mul, map_intCast, map_pow _ (ω ^ _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_left_comm (mode ω a _) (a j : ℂ), ← Finset.mul_sum, inversion hw]
  ring

/-- Conjugate Fourier coefficients of a real label carry the same information. -/
theorem mode_reflect [NeZero n] {m : ℕ} (hw : IsPrimitiveRoot ω n) (a : Fin m → ℤ)
    {k l : ℕ} (h : k + l = n) :
    mode ω a l = conj (mode ω a k) := by
  rw [mode, mode, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_intCast]
  congr 1
  have ht : (ω ^ j.val) ^ k * (ω ^ j.val) ^ l = 1 := by
    rw [← pow_add, h, pow_right_comm, hw.pow_eq_one, one_pow]
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one ht)
  rw [ht, mul_conj', norm_pow, norm_pow, hw.norm'_eq_one (NeZero.ne n)]
  simp

/-- Seven directions give three conjugate pairs and one weight. -/
theorem parseval_seven (hw : IsPrimitiveRoot ω 7) (a : Fin 7 → ℤ) :
    (∑ j, (a j : ℝ)) ^ 2 +
      2 * (‖mode ω a 1‖ ^ 2 + ‖mode ω a 2‖ ^ 2 + ‖mode ω a 3‖ ^ 2) =
      7 * ∑ j, (a j : ℝ) ^ 2 := by
  have hz : mode ω a 0 = ((∑ j, (a j : ℝ)) : ℂ) := by simp [mode]
  have hp := parseval hw a
  rw [Fin.sum_univ_seven] at hp
  change ‖mode ω a 0‖ ^ 2 + ‖mode ω a 1‖ ^ 2 + ‖mode ω a 2‖ ^ 2 + ‖mode ω a 3‖ ^ 2 +
    ‖mode ω a 4‖ ^ 2 + ‖mode ω a 5‖ ^ 2 + ‖mode ω a 6‖ ^ 2 =
    (↑(7 : ℕ) : ℝ) * _ at hp
  rw [Nat.cast_ofNat] at hp
  rw [hz, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mode_reflect hw a (show 1 + 6 = 7 from rfl),
    mode_reflect hw a (show 2 + 5 = 7 from rfl),
    mode_reflect hw a (show 3 + 4 = 7 from rfl), norm_conj, norm_conj, norm_conj] at hp
  linarith

open Matrix

/-- Any m distinct frequencies determine a label in the first m powers. Simultaneous bounds
on these frequencies cut out a finite set, by inverting the Vandermonde matrix. -/
theorem finite_modes {m : ℕ} (hw : IsPrimitiveRoot ω n) (v : Fin m → ℕ)
    (hv : Function.Injective v) (hlt : ∀ i, v i < n) (B : ℝ) :
    {a : Fin m → ℤ | ∀ i, ‖mode ω a (v i)‖ ≤ B}.Finite := by
  let M := vandermonde (fun i ↦ ω ^ v i)
  have hM : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr fun i j h ↦
      hv (hw.pow_inj (hlt i) (hlt j) h))
  choose N hN using fun j ↦ exists_nat_gt (∑ i, ‖M⁻¹ j i‖ * B)
  refine (Set.Finite.pi (fun j ↦ Set.finite_Icc (-(N j : ℤ)) (N j : ℤ))).subset ?_
  intro a ha j _
  let x : Fin m → ℂ := fun i ↦ a i
  have he (i : Fin m) : (M *ᵥ x) i = mode ω a (v i) := by
    simp only [M, mulVec, dotProduct, vandermonde_apply, mode, x]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_right_comm, mul_comm]
  have hb : ‖x j‖ ≤ (N j : ℝ) := by
    calc
      _ = ‖(M⁻¹ *ᵥ M *ᵥ x) j‖ := by rw [mulVec_mulVec, nonsing_inv_mul M hM, one_mulVec]
      _ ≤ ∑ i, ‖M⁻¹ j i * (M *ᵥ x) i‖ := by
        exact norm_sum_le Finset.univ (fun i ↦ M⁻¹ j i * (M *ᵥ x) i)
      _ ≤ ∑ i, ‖M⁻¹ j i‖ * B := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul, he]
        exact mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _)
      _ ≤ _ := (hN j).le
  change ‖(a j : ℂ)‖ ≤ (N j : ℝ) at hb
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at hb
  change -(N j : ℤ) ≤ a j ∧ a j ≤ N j
  exact_mod_cast abs_le.mp hb

/-- For six power-basis coefficients at order seven, bound the physical mode and both
internal modes. -/
theorem finite_seven (hw : IsPrimitiveRoot ω 7) (R B : ℝ) :
    {a : Fin 6 → ℤ | ‖mode ω a 1‖ ≤ R ∧ ‖mode ω a 2‖ ≤ B ∧ ‖mode ω a 3‖ ≤ B}.Finite := by
  let v : Fin 6 → ℕ := ![1, 2, 3, 4, 5, 6]
  have hv : Function.Injective v := by unfold v Function.Injective; decide
  have hlt : ∀ i, v i < 7 := by unfold v; decide
  refine (finite_modes hw v hv hlt (max R B)).subset ?_
  rintro a ⟨h₁, h₂, h₃⟩ i
  have h₄ := mode_reflect hw a (show 3 + 4 = 7 from rfl)
  have h₅ := mode_reflect hw a (show 2 + 5 = 7 from rfl)
  have h₆ := mode_reflect hw a (show 1 + 6 = 7 from rfl)
  fin_cases i
  · exact le_max_of_le_left h₁
  · exact le_max_of_le_right h₂
  · exact le_max_of_le_right h₃
  · exact ((congrArg norm h₄).trans (Complex.norm_conj _)).le.trans (le_max_of_le_right h₃)
  · exact ((congrArg norm h₅).trans (Complex.norm_conj _)).le.trans (le_max_of_le_right h₂)
  · exact ((congrArg norm h₆).trans (Complex.norm_conj _)).le.trans (le_max_of_le_left h₁)

/-- For orders eight and twelve, one additional complex plane suffices for the four
power-basis coefficients. The internal exponents are three and five, respectively. -/
theorem finite_eight_twelve [NeZero n] (hw : IsPrimitiveRoot ω n) {k : ℕ}
    (hk : n = 8 ∧ k = 3 ∨ n = 12 ∧ k = 5) (R B : ℝ) :
    {a : Fin 4 → ℤ | ‖mode ω a 1‖ ≤ R ∧ ‖mode ω a k‖ ≤ B}.Finite := by
  let v : Fin 4 → ℕ := ![1, k, n - k, n - 1]
  have hv : Function.Injective v := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold v Function.Injective <;> decide
  have hlt : ∀ i, v i < n := by
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold v <;> decide
  refine (finite_modes hw v hv hlt (max R B)).subset ?_
  rintro a ⟨h₁, h₂⟩ i
  have h₃ := mode_reflect hw a (show k + (n - k) = n by omega)
  have h₄ := mode_reflect hw a (show 1 + (n - 1) = n by omega)
  fin_cases i
  · exact le_max_of_le_left h₁
  · exact le_max_of_le_right h₂
  · exact ((congrArg norm h₃).trans (Complex.norm_conj _)).le.trans (le_max_of_le_right h₂)
  · exact ((congrArg norm h₄).trans (Complex.norm_conj _)).le.trans (le_max_of_le_left h₁)

end Lattice

namespace Five.Label

open TDCSG.Lattice

/-- The internal plane uses twice the direction angle. -/
noncomputable def internal (a : Label) : ℂ := mode zeta a 2

/-- The weight axis and the two conjugate pairs exhaust the five Fourier modes. -/
theorem parseval_five (a : Label) :
    (weight a : ℝ) ^ 2 + 2 * (‖proj a‖ ^ 2 + ‖internal a‖ ^ 2) =
      5 * ∑ j, (a j : ℝ) ^ 2 := by
  have hz : mode zeta a 0 = (weight a : ℂ) := by simp [mode, weight_apply]
  have ho : mode zeta a 1 = proj a := by simp [mode, proj_apply, dir]
  have hp := parseval isPrimitiveRoot_zeta a
  rw [Fin.sum_univ_five] at hp
  change ‖mode zeta a 0‖ ^ 2 + ‖mode zeta a 1‖ ^ 2 + ‖mode zeta a 2‖ ^ 2 +
    ‖mode zeta a 3‖ ^ 2 + ‖mode zeta a 4‖ ^ 2 = (↑(5 : ℕ) : ℝ) * _ at hp
  rw [mode_reflect isPrimitiveRoot_zeta a (show 1 + 4 = 5 from rfl),
    mode_reflect isPrimitiveRoot_zeta a (show 2 + 3 = 5 from rfl),
    norm_conj, norm_conj, hz, ho, ← Complex.ofReal_intCast, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Nat.cast_ofNat] at hp
  unfold internal
  linarith

/-- Two labels on the same layer with equal physical projections coincide. -/
theorem eq_of_weight_proj {a b : Label} (hw : weight a = weight b) (hp : proj a = proj b) :
    a = b := by
  have hw' : weight (a - b) = 0 := by rw [map_sub, hw, sub_self]
  have hp' : proj (a - b) = 0 := by rw [map_sub, hp, sub_self]
  apply sub_eq_zero.mp
  funext j
  let c := a - b
  let d := c (j + 1) + c (j - 1)
  have he := re_proj_mul_conj_dir c hw' j
  rw [show proj c = 0 from hp', zero_mul, zero_re] at he
  have hz : ((2 * c j - d : ℤ) : ℝ) + ((c j + 2 * d : ℤ) : ℝ) * φ = 0 := by
    unfold d
    push_cast
    linarith
  obtain ⟨h₁, h₂⟩ := eq_zero_of_add_mul_phi_eq_zero hz
  change c j = 0
  omega

/-- Bounded windows in both planes cut a finite set out of each weight layer. -/
theorem finite_window (w : ℤ) (R B : ℝ) :
    {a : Label | weight a = w ∧ ‖proj a‖ ≤ R ∧ ‖internal a‖ ≤ B}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((w : ℝ) ^ 2 + 2 * (R ^ 2 + B ^ 2))
  refine (Set.Finite.pi (ι := Fin 5) (fun _ ↦ Set.finite_Icc (-(N : ℤ)) N)).subset ?_
  rintro a ⟨ha, hr, hb⟩ j -
  have hp := parseval_five a
  rw [ha] at hp
  have hj := Finset.single_le_sum (f := fun i ↦ (a i : ℝ) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hl : 5 * (a j : ℝ) ^ 2 < N := by
    linarith [(sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hr)).mpr hr,
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hb)).mpr hb]
  have hi : 5 * a j ^ 2 < (N : ℤ) := by exact_mod_cast hl
  change -(N : ℤ) ≤ a j ∧ a j ≤ N
  constructor <;> nlinarith [sq_nonneg (a j - 1), sq_nonneg (a j + 1)]

end Five.Label

namespace Five

open Label

/-- In the orbit of zero the frame rotation and translation combine to give a unique
weight-zero label for the point itself. -/
theorem orbit_zero_lift {r : ℝ} {y : ℂ} (hy : y ∈ orbit 5 5 r r 0) :
    ∃! a : Label, weight a = 0 ∧ proj a = y := by
  obtain ⟨n, j, hn, he, -⟩ := framed_of_mem_orbit hy
  let m := basis 0 - (n + n) - basis j
  have hm : weight m = 0 := by simp [m, hn]
  have hf : proj m = dir j * y := by
    simp only [m, map_sub, map_add, proj_basis, dir_zero]
    linear_combination he
  have hp : proj (fun k ↦ m (k + j)) = y := by
    rw [← proj_mul_conj_dir, hf, mul_right_comm, mul_conj', norm_dir]
    simp
  have hw := (weight_shift m j).trans hm
  exact ⟨_, ⟨hw, hp⟩, fun b hb ↦ eq_of_weight_proj (hb.1.trans hw.symm) (hb.2.trans hp.symm)⟩

/-- Each translated, rotated and rescaled layer with a bounded internal window meets a
bounded physical disk in only finitely many points. A zero scale gives a singleton bound. -/
theorem finite_affine_window (w : ℤ) (c u : ℂ) (R B : ℝ) :
    {y : ℂ | ‖y‖ ≤ R ∧ ∃ a : Label,
      weight a = w ∧ y = c + u * proj a ∧ ‖internal a‖ ≤ B}.Finite := by
  by_cases hu : u = 0
  · refine (Set.finite_singleton c).subset ?_
    rintro y ⟨-, a, -, rfl, -⟩
    simp [hu]
  refine ((finite_window w ((R + ‖c‖) / ‖u‖) B).image (fun a ↦ c + u * proj a)).subset ?_
  rintro y ⟨hy, a, ha, rfl, hb⟩
  refine ⟨a, ⟨ha, ?_, hb⟩, rfl⟩
  rw [le_div_iff₀ (norm_pos_iff.mpr hu), mul_comm, ← norm_mul]
  have h := norm_sub_le (c + u * proj a) c
  rw [add_sub_cancel_left] at h
  exact h.trans (add_le_add_left hy _)

private theorem orbit_zero_norm {r : ℝ} {y : ℂ} (hy : y ∈ orbit 5 5 r r 0) :
    ‖y‖ ≤ 1 + |r| := by
  obtain ⟨g, hg, rfl⟩ := hy
  by_cases hz : (0 : ℂ) ∈ diskUnion r r
  · have h := norm_le_of_mem_diskUnion (apply_mem_diskUnion hg hz)
    rw [max_self] at h
    exact h.trans (by linarith [le_abs_self r])
  · rw [apply_eq_of_notMem_diskUnion hg hz, norm_zero]
    positivity

/-- A finite family of fixed bounded windows, allowing a separate layer and similarity for
each one, misses infinitely many orbit points at and above criticality. -/
theorem infinite_outside_windows {r : ℝ} (hr : √(3 + φ) ≤ r) {ι : Type*} [Finite ι]
    (w : ι → ℤ) (c u : ι → ℂ) (B : ι → ℝ) :
    {y ∈ orbit 5 5 r r 0 | ∀ i, ∀ a : Label, weight a = w i →
      y = c i + u i * proj a → B i < ‖internal a‖}.Infinite := by
  intro hf
  have ht := Set.finite_iUnion fun i ↦ finite_affine_window (w i) (c i) (u i) (1 + |r|) (B i)
  refine infinite_orbit_zero hr ((hf.union ht).subset ?_)
  intro y hy
  by_cases h : ∀ i, ∀ a : Label, weight a = w i → y = c i + u i * proj a → B i < ‖internal a‖
  · exact .inl ⟨hy, h⟩
  push Not at h
  obtain ⟨i, a, ha, he, hb⟩ := h
  exact .inr (Set.mem_iUnion.mpr ⟨i, orbit_zero_norm hy, a, ha, he, hb⟩)

/-- The points selected by any bounded internal window form a finite part of the orbit. -/
theorem finite_orbit_window (r B : ℝ) :
    {y ∈ orbit 5 5 r r 0 | ∃ a : Label, weight a = 0 ∧ proj a = y ∧ ‖internal a‖ ≤ B}.Finite := by
  refine ((finite_window 0 (1 + |r|) B).image proj).subset ?_
  rintro y ⟨hy, a, ha, rfl, hb⟩
  exact ⟨a, ⟨ha, orbit_zero_norm hy, hb⟩, rfl⟩

/-- At and above criticality no bounded internal window covers the physical orbit. -/
theorem orbit_zero_internal_escape {r : ℝ} (hr : √(3 + φ) ≤ r) (B : ℝ) :
    ∃ a : Label, weight a = 0 ∧ proj a ∈ orbit 5 5 r r 0 ∧ B < ‖internal a‖ := by
  by_contra! h
  refine infinite_orbit_zero hr ((finite_orbit_window r B).subset ?_)
  intro y hy
  obtain ⟨a, ⟨ha, hp⟩, -⟩ := orbit_zero_lift hy
  exact ⟨hy, a, ha, hp, h a ha (hp.symm ▸ hy)⟩

/-- The internal coordinates of the orbit of zero become unbounded exactly at the
critical radius. -/
theorem orbit_zero_internal_escape_iff (r : ℝ) :
    (∀ B : ℝ, ∃ a : Label, weight a = 0 ∧ proj a ∈ orbit 5 5 r r 0 ∧ B < ‖internal a‖) ↔
      √(3 + φ) ≤ r := by
  refine ⟨fun he ↦ ?_, orbit_zero_internal_escape⟩
  by_contra! hr
  have hf : (orbit 5 5 r r 0).Finite := by
    by_contra hi
    have := infinite_GG_of_infinite_orbit hi
    have := finite_GG_of_lt hr
    exact not_finite (GG 5 5 r r)
  let A := {a : Label | weight a = 0 ∧ proj a ∈ orbit 5 5 r r 0}
  have ha : A.Finite := by
    have him : (proj '' A).Finite := hf.subset (by rintro _ ⟨a, h, rfl⟩; exact h.2)
    exact him.of_finite_image fun _ h _ h' ↦ eq_of_weight_proj (h.1.trans h'.1.symm)
  obtain ⟨B, hB⟩ := (ha.image (fun a ↦ ‖internal a‖)).bddAbove
  obtain ⟨a, hw, hp, hb⟩ := he B
  exact hb.not_ge (hB ⟨a, ⟨hw, hp⟩, rfl⟩)

end Five

end TDCSG

end
