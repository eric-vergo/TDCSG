/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.MahlerHeightPolynomial

/-!
# Lower bounds for polynomial samples on an algebraic power orbit
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.Mahler

open Filter Height Polynomial

variable {K : Type*} [Field K] [NumberField K]

/-- At a real embedding, the place of the reciprocal bounds the loss of size. -/
theorem neg_log_le_logHeight (σ : K →ₐ[ℚ] ℝ) {z : K} (hz : z ≠ 0) :
    -Real.log |σ z| ≤ logHeight₁ z := by
  let w := NumberField.InfinitePlace.mk (Complex.ofRealHom.comp σ.toRingHom)
  have hw : 1 ≤ (w.mult : ℝ) := by
    exact_mod_cast (show 1 ≤ w.mult from NumberField.InfinitePlace.mult_pos)
  have hσ : σ z ≠ 0 := (_root_.map_ne_zero σ).mpr hz
  calc
    -Real.log |σ z| = Real.log (1 / |σ z|) := by
      rw [Real.log_div one_ne_zero (abs_ne_zero.mpr hσ), Real.log_one, zero_sub]
    _ = Real.log (w z⁻¹) := by simp [w, one_div]
    _ ≤ Real.posLog (w z⁻¹) := le_max_right _ _
    _ ≤ w.mult * Real.posLog (w z⁻¹) := le_mul_of_one_le_left Real.posLog_nonneg hw
    _ ≤ ∑ v : NumberField.InfinitePlace K, v.mult * Real.posLog (v z⁻¹) := by
      exact Finset.single_le_sum (f := fun v : NumberField.InfinitePlace K ↦
        v.mult * Real.posLog (v z⁻¹)) (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
        (Finset.mem_univ w)
    _ ≤ logHeight₁ z⁻¹ := by
      rw [NumberField.logHeight₁_eq]
      exact le_add_of_nonneg_right (finsum_nonneg fun _ ↦ Real.posLog_nonneg)
    _ = logHeight₁ z := logHeight₁_inv z

private theorem logHeight_aeval_le (K : Type*) [Field K] [NumberField K] (r : ℚ[X]) :
    ∃ c : ℝ, ∀ z : K, logHeight₁ (aeval z r) ≤ c + r.natDegree * logHeight₁ z := by
  have hd : ∀ i, ((C r).coeff i).natDegree ≤ r.natDegree := by
    intro i
    rw [coeff_C]
    split <;> simp
  obtain ⟨c, hc⟩ := logHeight_eval₂_le K (natDegree_C (a := r)).le hd
  exact ⟨c, fun z ↦ by simpa using hc z 0⟩

/-- One bound for the two coordinates holds at every step over a fixed number field. -/
theorem logHeight_orbit_le {b : ℕ} (hb : 2 ≤ b) (r : ℚ[X]) (x y : K) :
    ∃ H : ℝ, 0 < H ∧ ∀ k : ℕ, logHeight₁ (x ^ b ^ k) +
      logHeight₁ (y - ∑ i ∈ Finset.range k, aeval (x ^ b ^ i) r) ≤ (b : ℝ) ^ k * H := by
  obtain ⟨c, hc⟩ := logHeight_aeval_le K r
  let B : ℝ := totalWeight K * Real.log 2 + c
  let A : ℝ := 1 + logHeight₁ y + |B| + r.natDegree * logHeight₁ x
  have hx := zero_le_logHeight₁ x
  have hy := zero_le_logHeight₁ y
  have hA : 0 < A := by unfold A; positivity
  have hb' : 2 ≤ (b : ℝ) := by exact_mod_cast hb
  let u (k : ℕ) := y - ∑ i ∈ Finset.range k, aeval (x ^ b ^ i) r
  have hu (k : ℕ) : logHeight₁ (u k) ≤ (b : ℝ) ^ k * A := by
    induction k with
    | zero =>
      simp only [u, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul]
      unfold A
      linarith [abs_nonneg B, mul_nonneg (Nat.cast_nonneg (α := ℝ) r.natDegree) hx]
    | succ k ih =>
      have he : u (k + 1) = u k - aeval (x ^ b ^ k) r := by
        simp only [u, Finset.sum_range_succ, sub_sub]
      have hs := hc (x ^ b ^ k)
      rw [logHeight₁_pow, Nat.cast_pow] at hs
      have hB : B ≤ (b : ℝ) ^ k * |B| :=
        (le_abs_self B).trans (le_mul_of_one_le_left (abs_nonneg B) (one_le_pow₀ (by linarith)))
      have hD : |B| + r.natDegree * logHeight₁ x ≤ A := by unfold A; linarith
      have hh := mul_le_mul_of_nonneg_left hD (pow_nonneg (Nat.cast_nonneg b) k)
      rw [he]
      apply (logHeight₁_sub_le ..).trans
      apply le_trans (b := (b : ℝ) ^ k * 2 * A)
      · unfold B at hB
        linarith
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' (by positivity)) hA.le
  refine ⟨logHeight₁ x + A, by positivity, fun k ↦ ?_⟩
  rw [logHeight₁_pow, Nat.cast_pow, mul_add]
  exact add_le_add_right (hu k) _

private theorem map_sample (σ : K →ₐ[ℚ] ℝ) (b : ℕ) (r : ℚ[X]) (x y : K)
    (P : (ℚ[X])[X]) (k : ℕ) :
    σ (P.eval₂ (aeval (x ^ b ^ k)).toRingHom
      (y - ∑ i ∈ Finset.range k, aeval (x ^ b ^ i) r)) =
      P.eval₂ (aeval (σ x ^ b ^ k)).toRingHom (trail b r (σ x) (σ y) k) := by
  have he : σ.toRingHom.comp (aeval (x ^ b ^ k)).toRingHom =
      (aeval (σ x ^ b ^ k) : ℚ[X] →ₐ[ℚ] ℝ).toRingHom := by
    apply RingHom.ext
    intro p
    change σ (aeval (x ^ b ^ k) p) = aeval (σ x ^ b ^ k) p
    rw [← aeval_algHom_apply, map_pow]
  change σ.toRingHom (P.eval₂ (aeval (x ^ b ^ k)).toRingHom _) = _
  rw [hom_eval₂, he]
  congr 1
  change σ (y - ∑ i ∈ Finset.range k, aeval (x ^ b ^ i) r) = _
  simp only [map_sub, map_sum, trail, ← aeval_algHom_apply, map_pow]

/-- The logarithmic cost of a nonzero sample is linear in the two degree bounds, with
a constant independent of the polynomial, degree and step. -/
theorem log_bound (b : ℕ) (hb : 2 ≤ b) (r : ℚ[X]) (x y : ℝ)
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ H : ℝ, 0 < H ∧ ∀ d : ℕ, 0 < d → ∀ P : (ℚ[X])[X], P.natDegree ≤ d →
      (∀ j, (P.coeff j).natDegree ≤ d) → ∃ C : ℝ, ∀ k : ℕ,
        let z := P.eval₂ (aeval (x ^ b ^ k)).toRingHom (trail b r x y k)
        z = 0 ∨ -Real.log |z| ≤ C + (d : ℝ) * b ^ k * H := by
  let K := IntermediateField.adjoin ℚ ({x, y} : Set ℝ)
  let : NumberField K := {
    to_finiteDimensional := IntermediateField.finiteDimensional_adjoin_pair
      hx.isIntegral hy.isIntegral }
  let a : K := ⟨x, IntermediateField.subset_adjoin ℚ {x, y} (by simp)⟩
  let c : K := ⟨y, IntermediateField.subset_adjoin ℚ {x, y} (by simp)⟩
  obtain ⟨H, hH, horbit⟩ := logHeight_orbit_le hb r a c
  refine ⟨H, hH, fun d _ P hP hcoeff ↦ ?_⟩
  obtain ⟨C, hC⟩ := logHeight_eval₂_le K hP hcoeff
  refine ⟨C, fun k ↦ ?_⟩
  let u := c - ∑ i ∈ Finset.range k, aeval (a ^ b ^ i) r
  let z := P.eval₂ (aeval (a ^ b ^ k)).toRingHom u
  have hmap : K.val z = P.eval₂ (aeval (x ^ b ^ k)).toRingHom (trail b r x y k) :=
    map_sample K.val b r a c P k
  change _ = 0 ∨ -Real.log |_| ≤ _
  rw [← hmap]
  by_cases hz : z = 0
  · exact Or.inl (by rw [hz, map_zero])
  right
  apply (neg_log_le_logHeight K.val hz).trans
  apply (hC (a ^ b ^ k) u).trans
  rw [add_assoc, ← mul_add, mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (horbit k) (Nat.cast_nonneg d)) _

/-- The fixed coefficient cost can be absorbed after a starting index depending on `P`. -/
theorem power_bound (b : ℕ) (hb : 2 ≤ b) (r : ℚ[X]) (x y : ℝ)
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ H : ℝ, 1 < H ∧ ∀ d : ℕ, 0 < d → ∀ P : (ℚ[X])[X], P.natDegree ≤ d →
      (∀ j, (P.coeff j).natDegree ≤ d) → ∀ᶠ k : ℕ in atTop,
        let z := P.eval₂ (aeval (x ^ b ^ k)).toRingHom (trail b r x y k)
        z = 0 ∨ 1 ≤ |z| * H ^ (d * b ^ k) := by
  obtain ⟨H, hH, h⟩ := log_bound b hb r x y hx hy
  refine ⟨Real.exp (H + 1), Real.one_lt_exp_iff.mpr (by positivity), fun d hd P hP hcoeff ↦ ?_⟩
  obtain ⟨C, hC⟩ := h d hd P hP hcoeff
  have hb' : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b from hb)
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb').eventually (eventually_ge_atTop C)]
    with k hk
  let z := P.eval₂ (aeval (x ^ b ^ k)).toRingHom (trail b r x y k)
  change z = 0 ∨ 1 ≤ |z| * _
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  have hl : -Real.log |z| ≤ C + d * (b : ℝ) ^ k * H := (hC k).resolve_left hz
  have hk' : C ≤ d * (b : ℝ) ^ k :=
    hk.trans (le_mul_of_one_le_left (by positivity) hd')
  have hp := abs_pos.mpr hz
  apply (Real.log_le_log_iff zero_lt_one (by positivity)).mp
  rw [Real.log_one, Real.log_mul hp.ne' (by positivity), Real.log_pow, Real.log_exp,
    Nat.cast_mul, Nat.cast_pow]
  linarith

end TDCSG.Continuation.Mahler
