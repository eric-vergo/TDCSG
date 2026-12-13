/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.OrbitSphere
public import TDCSG.Walls.Intrinsic
public import TDCSG.Walls.ModelDensity

/-!
# Observation at arbitrary centres

Two distinct stages can share a point only over the fifth cyclotomic field.
Every observer sees points at bounded distance at all sufficiently large stages.
-/

@[expose] public section

open Filter TDCSG.Five TDCSG.Five.Label TDCSG.CriticalRadius
open scoped goldenRatio

namespace TDCSG.Exterior

/-- Observable centres in units of twice the contracting golden scale, viewed from c. -/
def observerPattern (r : ℝ) (c : ℂ) (k m : ℕ) : Set ℂ :=
  {z | Observable r m (c + 2 * (((φ : ℂ) - 1) ^ k * z))}

private theorem factor_five : Letter.factor 5 .a = Five.zeta ^ 4 := by
  simpa [Letter.factor] using exp_rotationAngle_five

private theorem zeta_mem_field : Five.zeta ∈ cyclotomicField 5 := by
  have h : Letter.factor 5 .a ∈ cyclotomicField 5 :=
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  rw [factor_five, ← zeta_inv] at h
  simpa using (cyclotomicField 5).inv_mem h

theorem proj_mem_cyclotomicField (a : Label) : proj a ∈ cyclotomicField 5 := by
  rw [proj_apply]
  exact sum_mem fun i _ ↦ mul_mem (intCast_mem _ _) (pow_mem zeta_mem_field _)

private theorem observable_mem_field {r : ℝ} {m : ℕ} {x : ℂ} (hr : 0 < r)
    (hx : Observable r m x) : x ∈ cyclotomicField 5 := by
  obtain ⟨a, -, -, h⟩ := (observable_iff hr m _).mp hx
  have h₁ : -1 + 2 * proj a ∈ cyclotomicField 5 :=
    add_mem (neg_mem (one_mem _)) (mul_mem (ofNat_mem _ _) (proj_mem_cyclotomicField _))
  rcases h with rfl | rfl
  · exact h₁
  · exact neg_mem h₁

private theorem norm_scale : ‖(φ : ℂ) - 1‖ = φ - 1 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (sub_pos.mpr Real.one_lt_goldenRatio)]

/-- Even a single repeated point determines the field of the observer. -/
theorem mem_cyclotomicField_of_observerPattern {r s : ℝ} {c z : ℂ} {k l m n : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hkl : k ≠ l)
    (hk : z ∈ observerPattern r c k m) (hl : z ∈ observerPattern s c l n) :
    c ∈ cyclotomicField 5 := by
  let t := (φ : ℂ) - 1
  have ht : t ∈ cyclotomicField 5 := by
    unfold t
    rw [← zeta_add_zeta_pow_four]
    exact add_mem zeta_mem_field (pow_mem zeta_mem_field 4)
  have hn : t ^ k - t ^ l ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    simp only [norm_pow, t, norm_scale] at he
    exact hkl ((pow_right_strictAnti₀ (sub_pos.mpr Real.one_lt_goldenRatio)
      (by linarith [Real.goldenRatio_lt_two])).injective he)
  have he : c = (t ^ k * (c + 2 * (t ^ l * z)) - t ^ l * (c + 2 * (t ^ k * z))) /
      (t ^ k - t ^ l) := (eq_div_iff hn).mpr (by ring)
  rw [he]
  exact (cyclotomicField 5).div_mem
    (sub_mem (mul_mem (pow_mem ht k) (observable_mem_field hs hl))
      (mul_mem (pow_mem ht l) (observable_mem_field hr hk)))
    (sub_mem (pow_mem ht k) (pow_mem ht l))

/-- The index-five correction removes the weight of a single basis vector. -/
theorem exists_weight_zero_proj_five (i : Fin 5) :
    ∃ b : Label, weight b = 0 ∧ proj b = 5 * dir i := by
  have hs : proj (fun _ ↦ 1) = 0 := by
    simp only [proj_apply, Int.cast_one, one_mul, dir]
    rw [Fin.sum_univ_eq_sum_range, isPrimitiveRoot_zeta.geom_sum_eq_zero (by decide)]
  refine ⟨(5 : ℕ) • basis i - (fun _ ↦ 1 : Label), ?_, ?_⟩
  · rw [map_sub, map_nsmul, weight_basis, weight_apply]
    simp
  · rw [map_sub, map_nsmul, hs, proj_basis, sub_zero, nsmul_eq_mul, Nat.cast_ofNat]

private theorem clear_polynomial (f : Polynomial ℚ) :
    ∃ D : ℕ, 0 < D ∧ 5 ∣ D ∧ ∃ b : Label, weight b = 0 ∧
      (D : ℂ) * Polynomial.aeval (Letter.factor 5 .a) f = proj b := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨m, hm, hd, a, ha, he⟩ := hf
    obtain ⟨n, hn, -, b, hb, he'⟩ := hg
    refine ⟨m * n, by positivity, dvd_mul_of_dvd_left hd _, n • a + m • b, ?_, ?_⟩
    · rw [map_add, map_nsmul, map_nsmul, ha, hb, smul_zero, smul_zero, add_zero]
    · rw [Nat.cast_mul, map_add, map_add, map_nsmul, map_nsmul, ← he, ← he',
        nsmul_eq_mul, nsmul_eq_mul]
      ring
  | monomial n a =>
    obtain ⟨b, hb, he⟩ := exists_weight_zero_proj_five ⟨4 * n % 5, by omega⟩
    change proj b = 5 * Five.zeta ^ (4 * n % 5) at he
    rw [zeta_pow_mod, pow_mul] at he
    have hd := a.den_pos
    refine ⟨5 * a.den, by positivity, dvd_mul_right _ _, a.num • b,
      by rw [map_zsmul, hb, smul_zero], ?_⟩
    rw [Polynomial.aeval_monomial, factor_five, map_zsmul, he, zsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat, show algebraMap ℚ ℂ a = (a : ℂ) by simp, Rat.cast_def]
    have h : (a.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp

/-- A common denominator divisible by five works for both observable layers. -/
theorem mem_cyclotomicField_iff_denominator (c : ℂ) :
    c ∈ cyclotomicField 5 ↔ ∃ D : ℕ, 0 < D ∧ 5 ∣ D ∧
      ∃ b : Label, weight b = 0 ∧ (D : ℂ) * ((c + 1) / 2) = proj b := by
  constructor
  · intro hc
    have h : (c + 1) / 2 ∈ (cyclotomicField 5).toSubalgebra :=
      (cyclotomicField 5).div_mem (add_mem hc (one_mem _)) (ofNat_mem _ _)
    have hx : Letter.factor 5 .a ∈ cyclotomicField 5 :=
      IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    rw [cyclotomicField, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (isAlgebraic_of_mem_cyclotomicField hx), Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨f, hf⟩ := h
    rw [← hf]
    exact clear_polynomial f
  · rintro ⟨D, hd, -, b, -, he⟩
    have hn : (D : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have h : (c + 1) / 2 = proj b / D := (eq_div_iff hn).mpr (by rw [mul_comm, he])
    rw [show c = 2 * ((c + 1) / 2) - 1 by ring, h]
    exact sub_mem (mul_mem (ofNat_mem _ _) ((cyclotomicField 5).div_mem
      (proj_mem_cyclotomicField _) (natCast_mem _ _))) (one_mem _)

private theorem switchLength_le_projections {a : Label} (ha : weight a = 0) :
    (switchLength a : ℝ) ≤ 5 * (‖proj a‖ + ‖internal a‖) := by
  have h := parseval_five a
  rw [ha, Int.cast_zero] at h
  rw [switchLength, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin 5, (‖proj a‖ + ‖internal a‖) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := Finset.single_le_sum (f := fun j ↦ (a j : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      nlinarith [sq_nonneg (a i : ℝ), mul_nonneg (norm_nonneg (proj a)) (norm_nonneg (internal a))]
    _ = _ := by simp [mul_add]

private theorem scale_le_fib (k : ℕ) : φ ^ k ≤ (Nat.fib (k + 2) : ℝ) := by
  apply le_of_mul_le_mul_right _ Real.goldenRatio_pos
  rw [← pow_succ, ← Real.goldenRatio_mul_fib_succ_add_fib, Nat.fib_add_two, Nat.cast_add]
  nlinarith [Real.one_lt_goldenRatio, Nat.cast_nonneg (α := ℝ) (Nat.fib k)]

private theorem switchLength_le_budget {p q k : ℕ} (hp : 0 < p) (hq : 0 < q)
    {ε : ℝ} (he : 5 * q * ε = 1) {a : Label} (ha : weight a = 0)
    (hx : ‖proj a‖ ≤ φ ^ k * ε) (hy : ‖internal a‖ ≤ φ ^ k * ε) :
    switchLength a ≤ 2 * (p * Nat.fib (k + 2) / q) := by
  rw [switchLength_le_floor_iff _ _ hq ha]
  have h : (q : ℝ) * switchLength a ≤ 2 * Nat.fib (k + 2) := calc
    _ ≤ q * (5 * (φ ^ k * ε + φ ^ k * ε)) :=
      mul_le_mul_of_nonneg_left ((switchLength_le_projections ha).trans
        (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num))) (by positivity)
    _ = 2 * φ ^ k := by linear_combination 2 * φ ^ k * he
    _ ≤ _ := by gcongr; exact scale_le_fib _
  exact (show q * switchLength a ≤ 2 * Nat.fib (k + 2) by exact_mod_cast h).trans
    (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hp))

/-- The covering radius and starting stage are uniform on bounded sets of observers. -/
theorem eventually_left_observer_hit_uniform (B : ℝ) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ k : ℕ in atTop, ∀ c : ℂ, ‖c‖ ≤ B →
      ∃ z : ℂ, ‖z‖ ≤ R ∧ ∃ b : Label, weight b = 0 ∧
        switchLength b ≤ 2 * (p * Nat.fib (k + 2) / q) ∧
        c + 2 * (((φ : ℂ) - 1) ^ k * z) = -1 + 2 * proj b := by
  let ε : ℝ := 1 / (5 * q)
  have hε : 0 < ε := by unfold ε; positivity
  have he : 5 * (q : ℝ) * ε = 1 := by unfold ε; field_simp
  obtain ⟨R, hr', hround⟩ := relativelyDense_internalDisk hε
  refine ⟨R, hr', ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt Real.one_lt_goldenRatio).eventually
    (eventually_ge_atTop (((B + 1) / 2 + R) / ε))] with k hk
  intro c hc
  let x := (c + 1) / 2
  have hx : ‖x‖ ≤ (B + 1) / 2 := by
    unfold x
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add hc (norm_one (α := ℂ)).le)) (by norm_num)
  let t := ((φ : ℂ) - 1) ^ k
  have ht : t ≠ 0 := pow_ne_zero _ (by
    exact_mod_cast (sub_pos.mpr Real.one_lt_goldenRatio).ne')
  obtain ⟨_, ⟨a, ha, rfl, hi⟩, hd⟩ := hround (x / t)
  let z := proj a - x / t
  have hz : ‖z‖ ≤ R := by rwa [norm_sub_rev] at hd
  let b := goldenStep^[k] a
  have hb : weight b = 0 := weight_goldenStep_iterate k ha
  have hproj : proj b = x + t * z := by
    rw [show proj b = t * proj a from proj_goldenStep_iterate k a]
    unfold z
    rw [mul_sub, mul_div_cancel₀ _ ht]
    ring
  refine ⟨z, hz, b, hb, ?_, ?_⟩
  · apply switchLength_le_budget hp hq he hb
    · have ht' : ‖t‖ ≤ 1 := by
        rw [show t = ((φ : ℂ) - 1) ^ k from rfl, norm_pow, norm_scale]
        exact pow_le_one₀ (sub_pos.mpr Real.one_lt_goldenRatio).le
          (by linarith [Real.goldenRatio_lt_two])
      rw [hproj]
      refine (norm_add_le _ _).trans (le_trans ?_ ((div_le_iff₀ hε).mp hk))
      rw [norm_mul]
      exact add_le_add hx ((mul_le_of_le_one_left (norm_nonneg _) ht').trans hz)
    · unfold b
      rw [norm_internal_goldenStep_iterate]
      exact mul_le_mul_of_nonneg_left hi.le (pow_pos Real.goldenRatio_pos _).le
  · rw [hproj]
    unfold x t
    ring

/-- Every observer sees left-layer points in a fixed ball at every sufficiently large stage. -/
theorem eventually_left_observer_hit (c : ℂ) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ k : ℕ in atTop,
      ∃ z : ℂ, ‖z‖ ≤ R ∧ ∃ b : Label, weight b = 0 ∧
        switchLength b ≤ 2 * (p * Nat.fib (k + 2) / q) ∧
        c + 2 * (((φ : ℂ) - 1) ^ k * z) = -1 + 2 * proj b := by
  obtain ⟨R, hR, h⟩ := eventually_left_observer_hit_uniform ‖c‖ hp hq
  exact ⟨R, hR, h.mono fun _ hk ↦ hk c le_rfl⟩

/-- Every observer sees points in a fixed ball at every sufficiently large stage. -/
theorem eventually_observerPattern_hit {r : ℝ} (hr : 0 < r) (c : ℂ) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ k : ℕ in atTop,
      ∃ z ∈ observerPattern r c k (p * Nat.fib (k + 2) / q), ‖z‖ ≤ R := by
  obtain ⟨R, hR, h⟩ := eventually_left_observer_hit c hp hq
  refine ⟨R, hR, ?_⟩
  filter_upwards [h] with k hk
  obtain ⟨z, hz, b, hb, hl, he⟩ := hk
  exact ⟨z, (observable_iff hr _ _).mpr ⟨b, hb, hl, Or.inl he⟩, hz⟩

end TDCSG.Exterior

end
