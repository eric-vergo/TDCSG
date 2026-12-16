/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.TriangleUniformIndependent

/-!
# The quadratic threshold at fixed displacements

An integer relation gives a mask annihilating constants and affine
functions along the common step. A finite signal with bounded second
differences witnesses failure. Increasing every modulus by the same
small amount preserves the obstruction inside the strict triangle.
-/

@[expose] public section

namespace TDCSG.Walls.TriangleUniform

open TriangleFilter Finset

noncomputable section

variable {p q u v w : ℂ} {K : ℝ}

/-- Quadratic control with one constant for all strict triangles at the
specified displacements. -/
def StrictQuadratic (p q : ℂ) (K : ℝ) : Prop :=
  ∀ (u v w : ℂ), ‖u‖ < ‖v‖ + ‖w‖ → ‖v‖ < ‖u‖ + ‖w‖ → ‖w‖ < ‖u‖ + ‖v‖ →
    ∀ {f : ℂ → ℂ} {M ε : ℝ}, Summable f → (∑' z, ‖f z‖) ≤ M →
      (∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) →
      ∀ x, (‖u‖ + ‖v‖ + ‖w‖) * ‖f x‖ ^ 2 ≤ K * M * ε

private def residual (t : ℤ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (z + t) - f z - t * (f (z + 1) - f z)

private def second (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f (z + 2) - 2 * f (z + 1) + f z

private theorem forward (t : ℤ) (f : ℂ → ℂ) (z : ℂ) :
    residual (t + 1) f z = residual t f (z + 1) + t * second f z := by
  simp only [residual, second, Int.cast_add, Int.cast_one]
  rw [show z + (t + 1 : ℂ) = z + 1 + t by ring, show z + 1 + 1 = z + 2 by ring]
  ring

private theorem uniform_residual (t : ℤ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ f : ℂ → ℂ, (∀ z, ‖second f z‖ ≤ 4) → ∀ z, ‖residual t f z‖ ≤ B := by
  induction t using Int.induction_on with
  | zero => exact ⟨0, le_rfl, by simp [residual]⟩
  | succ i ih =>
    obtain ⟨B, hb, h⟩ := ih
    refine ⟨B + ‖((i : ℤ) : ℂ)‖ * 4, by positivity, ?_⟩
    intro f hf z
    rw [forward]
    exact (norm_add_le ..).trans (add_le_add (h f hf _)
      ((norm_mul ..).trans_le (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _))))
  | pred i ih =>
    obtain ⟨B, hb, h⟩ := ih
    let t := -(i : ℤ) - 1
    refine ⟨B + ‖(t : ℂ)‖ * 4, by positivity, ?_⟩
    intro f hf z
    have he := forward t f (z - 1)
    rw [sub_add_cancel, sub_add_cancel] at he
    rw [show residual (-(i : ℤ) - 1) f z = residual (-(i : ℤ)) f (z - 1) -
      t * second f (z - 1) by rw [he, add_sub_cancel_right]]
    exact (norm_sub_le ..).trans (add_le_add (h f hf _)
      ((norm_mul ..).trans_le (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _))))

private theorem second_bound {f : ℂ → ℂ}
    (he : ∀ z, ‖MaskPower.mask (MaskPower.taps 2) (MaskPower.weight 2) f z‖ ≤ 2 ^ 2)
    (z : ℂ) : ‖second f z‖ ≤ 4 := by
  have ht : MaskPower.taps 2 = ({0, 1, 2} : Finset ℂ) := by
    rw [MaskPower.taps, show range (2 + 1) = ({0, 1, 2} : Finset ℕ) by decide]
    simp
  have ha : (0 : ℂ) ∉ ({1, 2} : Finset ℂ) := by norm_num
  have h := he (z + 2)
  rw [MaskPower.mask, ht, sum_insert ha, sum_pair (by norm_num : (1 : ℂ) ≠ 2)] at h
  norm_num [MaskPower.weight, Nat.choose, show z + 2 - 1 = z + 1 by ring] at h
  simpa [second, sub_eq_add_neg, add_assoc] using h

/-- At coincident sites a nonzero choice of weights cancels identically. -/
theorem coincident (h : p = 0 ∨ q = 0 ∨ p = q) :
    ∃ u v w : ℂ, u + v + w = 0 ∧ 0 < ‖u‖ + ‖v‖ + ‖w‖ ∧
      ∀ (f : ℂ → ℂ) z, u * f z + v * f (z + p) + w * f (z + q) = 0 := by
  rcases h with rfl | rfl | rfl
  · exact ⟨1, -1, 0, by simp, by norm_num, by simp⟩
  · exact ⟨1, 0, -1, by simp, by norm_num, by simp⟩
  · exact ⟨0, 1, -1, by simp, by norm_num, by simp⟩

private theorem common_step (hi : ¬ Function.Injective (address p q)) (hp : p ≠ 0) :
    ∃ (s : ℂ) (a b : ℤ), s ≠ 0 ∧ a ≠ 0 ∧ p = a * s ∧ q = b * s := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hi
  let a := i.2 - j.2
  let b := j.1 - i.1
  have h : (a : ℂ) * q = b * p := by
    simp only [address, zsmul_eq_mul] at hij
    unfold a b
    push_cast
    linear_combination hij
  have ha : (a : ℂ) ≠ 0 := by
    intro hz
    have hb : (b : ℂ) = 0 := (mul_eq_zero.mp (h.symm.trans (by rw [hz, zero_mul]))).resolve_right hp
    have ha' : a = 0 := by exact_mod_cast hz
    have hb' : b = 0 := by exact_mod_cast hb
    exact hne (Prod.ext (sub_eq_zero.mp hb').symm (sub_eq_zero.mp ha'))
  refine ⟨p / a, a, b, div_ne_zero hp ha, by exact_mod_cast ha, (mul_div_cancel₀ p ha).symm, ?_⟩
  rw [← mul_div_assoc, ← h, mul_div_cancel_left₀ _ ha]

/-- Finite signals with bounded residual, quadratic peak and at most cubic mass. -/
def Signals (p q u v w : ℂ) (C : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ f : ℂ → ℂ, (Function.support f).Finite ∧ Summable f ∧
    (∑' z, ‖f z‖) ≤ 5 * (N : ℝ) ^ 3 ∧ ‖f 0‖ = (N : ℝ) ^ 2 ∧
    (∀ z, ‖f z‖ ≤ (N : ℝ) ^ 2) ∧ ∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ C

/-- At every dependent pair one fixed nonzero mask admits the whole signal family. -/
theorem signals (hi : ¬ Function.Injective (address p q)) :
    ∃ (u v w : ℂ) (C : ℝ), u + v + w = 0 ∧ 0 < ‖u‖ + ‖v‖ + ‖w‖ ∧
      0 ≤ C ∧ Signals p q u v w C := by
  by_cases h : p = 0 ∨ q = 0 ∨ p = q
  · obtain ⟨u, v, w, he, hs, hw⟩ := coincident h
    refine ⟨u, v, w, 0, he, hs, le_rfl, ?_⟩
    intro N hn
    obtain ⟨f, ht, hf, hm, h0, hmax, _⟩ := MaskPower.box_signal 2 N hn
    exact ⟨f, ht, hf, by norm_num at hm; exact hm, h0, hmax, by simp [hw]⟩
  obtain ⟨s, a, b, hs, ha, rfl, rfl⟩ := common_step hi (fun h' ↦ h (.inl h'))
  obtain ⟨A, hA, h₁⟩ := uniform_residual a
  obtain ⟨B, hB, h₂⟩ := uniform_residual b
  have ha' : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr (by exact_mod_cast ha)
  refine ⟨a - (b : ℂ), b, -a, ‖(b : ℂ)‖ * A + ‖(a : ℂ)‖ * B, by ring, ?_, by positivity, ?_⟩
  · rw [norm_neg]
    positivity
  intro N hn
  obtain ⟨f, ht, hf, hm, h0, hmax, he⟩ := MaskPower.box_signal 2 N hn
  let e := Equiv.divRight₀ s hs
  refine ⟨f ∘ e, ht.preimage e.injective.injOn, e.summable_iff.mpr hf,
    (e.tsum_eq (fun z ↦ ‖f z‖)).trans_le ?_, ?_, fun z ↦ hmax _, ?_⟩
  · norm_num at hm
    exact hm
  · change ‖f (0 / s)‖ = _
    rwa [zero_div]
  intro z
  have hs' (t : ℂ) : e (z + t * s) = e z + t := by
    change (z + t * s) / s = z / s + t
    rw [add_div, mul_div_cancel_right₀ _ hs]
  simp only [Function.comp_apply, hs']
  rw [show ((a : ℂ) - b) * f (e z) + b * f (e z + a) + -a * f (e z + b) =
      b * residual a f (e z) - a * residual b f (e z) by unfold residual; ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ f (second_bound he) _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (h₂ f (second_bound he) _) (norm_nonneg _))

private theorem increase (u : ℂ) {δ : ℝ} (hd : 0 < δ) :
    ∃ v : ℂ, ‖v‖ = ‖u‖ + δ ∧ ‖v - u‖ = δ := by
  let z := Complex.exp (u.arg * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu : (‖u‖ : ℂ) * z = u := Complex.norm_mul_exp_arg_mul_I u
  refine ⟨((‖u‖ + δ : ℝ) : ℂ) * z, ?_, ?_⟩
  · rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [Complex.ofReal_add, add_mul, hu, add_sub_cancel_left, norm_mul, hz,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hd.le]

private theorem perturb {f : ℂ → ℂ} {D C : ℝ} (hd : 0 < D)
    (hmax : ∀ z, ‖f z‖ ≤ D) (hs : u + v + w = 0)
    (he : ∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ C) :
    ∃ a b c : ℂ, ‖a‖ < ‖b‖ + ‖c‖ ∧ ‖b‖ < ‖a‖ + ‖c‖ ∧ ‖c‖ < ‖a‖ + ‖b‖ ∧
      ‖u‖ + ‖v‖ + ‖w‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ ∧
      ∀ z, ‖a * f z + b * f (z + p) + c * f (z + q)‖ ≤ C + 3 := by
  have hδ := one_div_pos.mpr hd
  obtain ⟨a, ha, ha'⟩ := increase u hδ
  obtain ⟨b, hb, hb'⟩ := increase v hδ
  obtain ⟨c, hc, hc'⟩ := increase w hδ
  have htri (x y z : ℂ) (h : x + y + z = 0) : ‖x‖ ≤ ‖y‖ + ‖z‖ := by
    rw [add_assoc] at h
    rw [eq_neg_of_add_eq_zero_left h, norm_neg]
    exact norm_add_le ..
  refine ⟨a, b, c, ?_, ?_, ?_, by linarith, ?_⟩
  · linarith [htri u v w hs]
  · linarith [htri v u w (by rwa [add_comm v])]
  · linarith [htri w u v (by rwa [add_assoc, add_comm w])]
  intro z
  have hstep (x y : ℂ) (hx : ‖x‖ = 1 / D) (hy : ‖y‖ ≤ D) :
      ‖x * y‖ ≤ 1 := by
    rw [norm_mul, hx]
    exact (mul_le_mul_of_nonneg_left hy hδ.le).trans_eq (one_div_mul_cancel hd.ne')
  rw [show a * f z + b * f (z + p) + c * f (z + q) =
      u * f z + v * f (z + p) + w * f (z + q) +
      ((a - u) * f z + (b - v) * f (z + p) + (c - w) * f (z + q)) by ring]
  refine (norm_add_le ..).trans (add_le_add (he z) ?_)
  have h := (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (hstep _ _ ha' (hmax z)) (hstep _ _ hb' (hmax (z + p)))))
    (hstep _ _ hc' (hmax (z + q))))
  exact h.trans (by norm_num)

/-- Strict triangles with finite signals defeat any proposed uniform
quadratic constant at a dependent pair, including coincident sites. -/
theorem strict_failure (hi : ¬ Function.Injective (address p q)) (hk : 0 < K) :
    ∃ (u v w : ℂ) (f : ℂ → ℂ) (M ε : ℝ), ‖u‖ < ‖v‖ + ‖w‖ ∧ ‖v‖ < ‖u‖ + ‖w‖ ∧
      ‖w‖ < ‖u‖ + ‖v‖ ∧ (Function.support f).Finite ∧ Summable f ∧ (∑' z, ‖f z‖) ≤ M ∧
      (∀ z, ‖u * f z + v * f (z + p) + w * f (z + q)‖ ≤ ε) ∧
      K * M * ε < (‖u‖ + ‖v‖ + ‖w‖) * ‖f 0‖ ^ 2 := by
  obtain ⟨u, v, w, C, hs, hp, hc, h⟩ := signals hi
  obtain ⟨N, hn⟩ := exists_nat_gt (5 * K * (C + 3) / (‖u‖ + ‖v‖ + ‖w‖))
  have hN : 0 < (N : ℝ) := lt_trans (by positivity) hn
  obtain ⟨f, ht, hf, hm, h0, hmax, he⟩ := h N (by exact_mod_cast hN : 0 < N)
  obtain ⟨a, b, c, ha, hb, hc', hsum, he'⟩ := perturb (by positivity) hmax hs he
  refine ⟨a, b, c, f, 5 * (N : ℝ) ^ 3, C + 3, ha, hb, hc', ht, hf, hm, he', ?_⟩
  rw [h0]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
  rw [div_lt_iff₀ hp] at hn
  linarith only [mul_lt_mul_of_pos_right hn (show 0 < (N : ℝ) ^ 3 by positivity)]

/-- Failure of a uniform quadratic estimate already on strict triangles. -/
theorem dependent_strict (hi : ¬ Function.Injective (address p q)) (hk : 0 < K) :
    ¬ StrictQuadratic p q K := by
  obtain ⟨u, v, w, f, M, ε, hu, hv, hw, _, hf, hm, he, hl⟩ := strict_failure hi hk
  exact fun h ↦ hl.not_ge (h u v w hu hv hw hf hm he 0)

theorem Quadratic.strict (h : Quadratic p q K) : StrictQuadratic p q K :=
  fun u v w _ _ _ ↦ h u v w

/-- A nonzero integer relation obstructs every uniform quadratic constant. -/
theorem dependent (hi : ¬ Function.Injective (address p q)) (hk : 0 < K) :
    ¬ Quadratic p q K :=
  fun h ↦ dependent_strict hi hk h.strict

/-- With strict triangles the constant must still be chosen before the weights. -/
theorem strict_quadratic_iff (p q : ℂ) :
    (∃ K : ℝ, 0 < K ∧ StrictQuadratic p q K) ↔ Function.Injective (address p q) := by
  constructor
  · rintro ⟨K, hk, h⟩
    exact by_contra fun hi ↦ dependent_strict hi hk h
  · obtain ⟨K, hk, h⟩ := independent
    exact fun hi ↦ ⟨K, hk, (h hi).strict⟩

/-- A fixed pair of displacements admits a single quadratic constant over
all complex weights exactly when its integer addresses are distinct. -/
theorem quadratic_iff (p q : ℂ) :
    (∃ K : ℝ, 0 < K ∧ Quadratic p q K) ↔ Function.Injective (address p q) := by
  constructor
  · rintro ⟨K, hk, h⟩
    exact (strict_quadratic_iff p q).mp ⟨K, hk, h.strict⟩
  · obtain ⟨K, hk, h⟩ := independent
    exact fun hi ↦ ⟨K, hk, h hi⟩

end

end TDCSG.Walls.TriangleUniform
