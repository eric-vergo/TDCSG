/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Sharp controls for the polynomial Mahler pole test
-/

open TDCSG TDCSG.Continuation TDCSG.CriticalRadius Polynomial Mahler Mahler.Poles
open Filter Topology

noncomputable section

namespace MahlerPoles

theorem empty_block (k : ℤ) :
    IsAlgebraic ℚ (weighted 2 0 (1 / 2 : ℝ)) ∧
      ∀ j : ℕ, j < (0 : ℚ[X]).support.card → Removable (quotient 2 0) (mode 2 (k + j)) := by
  rw [isAlgebraic_weighted_iff_removable (by decide : 2 ≤ 2) (by simp)
    (by norm_num) (by simpa using isAlgebraic_algebraMap (A := ℝ) (1 / 2 : ℚ)) k]
  simp

theorem dirichlet_X (s : ℂ) : dirichlet X s = 1 := by
  simpa [term] using dirichlet_X_pow 1 s

/-- The assigned value is zero while the punctured germ is the constant one. -/
theorem telescoping {b : ℕ} (hb : 2 ≤ b) (k : ℤ) :
    quotient b (X - X ^ b) (mode b k) = 0 ∧
      quotient b (X - X ^ b) =ᶠ[𝓝[≠] mode b k] (fun _ ↦ 1) := by
  refine ⟨by rw [quotient, factor_mode hb, div_zero], ?_⟩
  have ha := (analyticAt_factor b (mode b k)).dslope (mode b k)
  have hd : dslope (factor b) (mode b k) (mode b k) ≠ 0 := by
    rw [dslope_same, (hasDerivAt_factor hb k).deriv]
    exact Poles.log_ne_zero hb
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ha.continuousAt.eventually_ne hd)] with s hs he
  rw [dslope_of_ne _ (show s ≠ _ from hs), slope_def_field, factor_mode hb, sub_zero] at he
  rw [quotient, dirichlet_sub, dirichlet_X, dirichlet_X_pow]
  exact div_self (div_ne_zero_iff.mp he).1

/-- The same assigned zero can hide a pole at every lattice point. -/
theorem one_term (k : ℤ) :
    quotient 2 X (mode 2 k) = 0 ∧ meromorphicOrderAt (quotient 2 X) (mode 2 k) = -1 :=
  ⟨by rw [quotient, factor_mode (by decide), div_zero],
    simple_pole (by decide) (by rw [dirichlet_X]; exact one_ne_zero)⟩

/-- A removable point and its immediate neighbour can behave differently. -/
theorem short_block :
    Removable (quotient 2 (X - X ^ 3)) (mode 2 0) ∧
      meromorphicOrderAt (quotient 2 (X - X ^ 3)) (mode 2 1) = -1 := by
  constructor
  · rw [removable_iff (by decide), dirichlet_sub, dirichlet_X, dirichlet_X_pow]
    simp [term, mode]
  · apply simple_pole (by decide)
    rw [dirichlet_sub, dirichlet_X, dirichlet_X_pow]
    apply sub_ne_zero.mpr
    intro he
    have hi := node_injOn (by decide : 2 ≤ 2) (S := {1, 3}) (by decide)
    have hh := hi (show 1 ∈ ({1, 3} : Finset ℕ) by simp)
      (show 3 ∈ ({1, 3} : Finset ℕ) by simp) (by simpa [node, term] using he)
    omega

/-- Testing every even index can miss a pole, even if the test runs forever. -/
theorem even_stride :
    (∀ k : ℤ, Removable (quotient 4 (X - X ^ 2)) (mode 4 (2 * k))) ∧
      meromorphicOrderAt (quotient 4 (X - X ^ 2)) (mode 4 1) = -1 := by
  constructor
  · intro k
    have he := term_mode (by decide : 2 ≤ 4) k
    rw [show 4 = 2 ^ (2 : ℕ) from rfl, term_pow] at he
    rw [removable_iff (by decide), dirichlet_sub, dirichlet_X, dirichlet_X_pow,
      sub_eq_zero]
    refine he.symm.trans ?_
    simp only [term, mode, Int.cast_mul, Int.cast_ofNat, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · apply simple_pole (by decide)
    rw [dirichlet_sub, dirichlet_X, dirichlet_X_pow]
    apply sub_ne_zero.mpr
    intro he
    have hi := node_injOn (by decide : 2 ≤ 4) (S := {1, 2}) (by decide)
    have hh := hi (show 1 ∈ ({1, 2} : Finset ℕ) by simp)
      (show 2 ∈ ({1, 2} : Finset ℕ) by simp) (by simpa [node, term] using he)
    omega

/-- The dyadic exponents make equally spaced nodes at base `2 ^ N`. -/
def sharp (N : ℕ) : ℚ[X] := ∑ j ∈ Finset.range N, X ^ (2 ^ j : ℕ)

theorem support_sharp (N : ℕ) :
    (sharp N).support = (Finset.range N).image (fun j ↦ 2 ^ j) := by
  ext n
  rw [mem_support_iff, sharp, finsetSum_coeff]
  by_cases hn : n ∈ (Finset.range N).image (fun j ↦ 2 ^ j)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.sum_eq_single_of_mem j hj, coeff_X_pow, ite_eq_left rfl]
    · exact iff_of_true one_ne_zero (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    · intro l _ hl
      rw [coeff_X_pow, ite_eq_right]
      exact fun he ↦ hl ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective he.symm)
  · rw [Finset.sum_eq_zero]
    · simp [hn]
    · intro j hj
      rw [coeff_X_pow, ite_eq_right]
      exact fun he ↦ hn (Finset.mem_image.mpr ⟨_, hj, he.symm⟩)

theorem dirichlet_sharp (N : ℕ) (s : ℂ) :
    dirichlet (sharp N) s = ∑ j ∈ Finset.range N, term 2 s ^ j := by
  simp only [sharp, ← dirichletLinear_apply, map_sum]
  simp only [dirichletLinear_apply, dirichlet_X_pow, term_pow]

/-- For every positive support size there is a base and a noncancelling summand
with a run of one fewer removable points. -/
theorem sharp_blocks (N : ℕ) (hN : 0 < N) :
    (sharp N).support.card = N ∧ (sharp N).coeff 0 = 0 ∧
    (∀ k : ℕ, 0 < k → k < N → Removable (quotient (2 ^ N) (sharp N)) (mode (2 ^ N) k)) ∧
    meromorphicOrderAt (quotient (2 ^ N) (sharp N)) (mode (2 ^ N) 0) = -1 := by
  have hb : 2 ≤ 2 ^ N := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ N from hN)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [support_sharp, Finset.card_image_of_injOn, Finset.card_range]
    exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective.injOn
  · rw [← notMem_support_iff, support_sharp]
    simp
  · intro k hk hlt
    rw [removable_iff hb, dirichlet_sharp, geom_sum_eq, ← term_pow, term_mode hb, sub_self,
      zero_div]
    intro he
    have hx : node (2 ^ N) (2 ^ k) = node (2 ^ N) 1 := by
      have hh := term_mode_add (2 ^ N) 2 0 k
      simp only [zero_add] at hh
      rw [he, show term 2 (mode (2 ^ N) 0) = 1 by simp [term, mode], one_mul] at hh
      rw [node, term_pow, ← show 1 = term 2 (mode (2 ^ N) 1) ^ k from hh]
      simp [node, term]
    have hc : 1 < 2 ^ k := one_lt_pow₀ (by decide) hk.ne'
    have hd : 2 ^ k < 2 ^ N := pow_lt_pow_right₀ (by decide) hlt
    have hi : ∀ n ∈ ({2 ^ k, 1} : Finset ℕ), ¬ 2 ^ N ∣ n := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact hc.ne' (node_injOn hb hi (by simp) (by simp) hx)
  · apply simple_pole hb
    rw [dirichlet_sharp]
    simp [term, mode, hN.ne']

/-- Two adjacent odd exponents. The coefficients stay at one and minus one. -/
def pair (n : ℕ) : ℚ[X] := X ^ (2 * n + 1) - X ^ (2 * n + 3)

theorem pair_tendsto (k : ℤ) : Tendsto (fun n ↦ residue 2 (pair n) k) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by change n ≤ 2 * n + 1; omega) tendsto_id
  have hd : Tendsto (fun n : ℕ ↦ (↑(2 * n + 3 : ℕ) : ℝ) / ↑(2 * n + 1 : ℕ))
      atTop (𝓝 1) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp ht
    have h' := h.const_add 1
    rw [add_zero] at h'
    refine h'.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    field_simp
    ring
  let z := mode 2 k
  have he : Tendsto (fun n : ℕ ↦ term (2 * n + 3) z / term (2 * n + 1) z)
      atTop (𝓝 1) := by
    have hh := (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuousAt_log one_ne_zero).tendsto.comp hd)).const_mul (-z))
    simp only [Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hh
    refine hh.congr fun n ↦ ?_
    simp only [Function.comp_apply, Real.log_div (by positivity : (↑(2 * n + 3 : ℕ) : ℝ) ≠ 0)
      (by positivity : (↑(2 * n + 1 : ℕ) : ℝ) ≠ 0), Complex.ofReal_sub, mul_sub,
      Complex.exp_sub, term]
  have hn := (he.sub_const 1).norm
  rw [sub_self, norm_zero] at hn
  have hf := hn.div_const ‖(Real.log 2 : ℂ)‖
  rw [zero_div] at hf
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine hf.congr fun n ↦ ?_
  rw [div_sub_one (term_ne_zero _ _), norm_div, norm_term_mode, div_one, residue,
    norm_div, pair, dirichlet_sub, dirichlet_X_pow, dirichlet_X_pow, norm_sub_rev]
  norm_num [z]

/-- At fixed base two, no finite list of modes and positive tolerance separates all
transcendental readings from zero, even at support size two with integral coefficients. -/
theorem weak_residues (K : Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (∀ k ∈ K, ‖residue 2 (pair n) k‖ < ε) ∧
      Transcendental ℚ (weighted 2 (pair n) (1 / 2 : ℝ)) ∧
      meromorphicOrderAt (quotient 2 (pair n)) (mode 2 1) = -1 := by
  have hK : ∀ᶠ n in atTop, ∀ k ∈ K, ‖residue 2 (pair n) k‖ < ε :=
    (eventually_all_finset K).mpr fun k _ ↦
      (tendsto_zero_iff_norm_tendsto_zero.mp (pair_tendsto k)).eventually_lt_const hε
  obtain ⟨n, hn⟩ := hK.exists
  have hb : 2 ≤ 2 := by decide
  have hp : (pair n).coeff 0 = 0 := by simp [pair, coeff_X_pow]
  have hd : dirichlet (pair n) (mode 2 1) ≠ 0 := by
    rw [pair, dirichlet_sub, dirichlet_X_pow, dirichlet_X_pow]
    apply sub_ne_zero.mpr
    have hS : ∀ m ∈ ({2 * n + 1, 2 * n + 3} : Finset ℕ), ¬ 2 ∣ m := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    intro he
    have h := node_injOn hb hS (show 2 * n + 1 ∈ ({2 * n + 1, 2 * n + 3} : Finset ℕ) by simp)
      (show 2 * n + 3 ∈ ({2 * n + 1, 2 * n + 3} : Finset ℕ) by simp) he
    omega
  refine ⟨n, hn, ?_, simple_pole hb hd⟩
  intro h
  have ht := (isAlgebraic_weighted_iff_chainTest hb hp (by norm_num)
    (by simpa using isAlgebraic_algebraMap (A := ℝ) (1 / 2 : ℚ))).mp h
  exact hd (dirichlet_eq_zero_of_chainTest hb hp ht _)

local notation "u" => Letter.factor 7 Letter.a

/-- The actual strict scaled endpoints with the externally selected levels of
`WindowScaleSum`. The associated quotient has a simple pole at every candidate. -/
theorem seven_readings {s : ℝ} (hs : 1.623576155884372 < s) :
    ∃ c : ℂ, IsAlgebraic ℚ c ∧ 0 < ‖c‖ ∧ ‖c‖ < 1 ∧
      ∃ y : ℕ → ℂ, (∀ j, y j = c ^ (5 * 7 ^ j) * (1 - u) ∧ y j ≠ 0 ∧
        ∃ a : Motion 7 s 0 (y j), a.slope = u) ∧
      HasSum (fun j ↦ ‖y j‖ / ‖1 - u‖) (weighted 7 (X ^ 5) ‖c‖) ∧
      Transcendental ℚ (weighted 7 (X ^ 5) ‖c‖) ∧
      ∀ k : ℤ, meromorphicOrderAt (quotient 7 (X ^ 5)) (mode 7 k) = -1 := by
  obtain ⟨c, ha, hp, hlt, hc⟩ := ReturnGermLimit.seven_scales hs
  have hroot := isPrimitiveRoot_factor (by decide : 7 ≠ 0)
  have hu : 1 - u ≠ 0 := sub_ne_zero.mpr (hroot.ne_one (by decide)).symm
  have hb : 2 ≤ 7 := by decide
  have hr : (X ^ 5 : ℚ[X]).coeff 0 = 0 := by simp [coeff_X_pow]
  refine ⟨c, ha, hp, hlt, fun j ↦ c ^ (5 * 7 ^ j) * (1 - u), fun j ↦
    ⟨rfl, mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp hp)) hu, hc _ hroot.pow_eq_one _⟩,
    ?_, ?_, ?_⟩
  · apply (hasSum_weighted hb hr (by simpa [Real.norm_of_nonneg hp.le] using hlt)).congr_fun
    intro j
    simp [norm_pow, norm_ne_zero_iff.mpr hu, mul_comm 5, pow_mul]
  · intro h
    have hz := (isAlgebraic_weighted_iff_removable hb hr ⟨hp, hlt⟩
      (IntervalWalk.isAlgebraic_norm ha) 0).mp h 0 (by simp)
    have he := (removable_iff hb).mp hz
    rw [dirichlet_X_pow] at he
    exact term_ne_zero _ _ he
  · intro k
    apply simple_pole hb
    rw [dirichlet_X_pow]
    exact term_ne_zero _ _

#print axioms empty_block
#print axioms dirichlet_X
#print axioms telescoping
#print axioms one_term
#print axioms short_block
#print axioms even_stride
#print axioms support_sharp
#print axioms dirichlet_sharp
#print axioms sharp_blocks
#print axioms pair_tendsto
#print axioms weak_residues
#print axioms seven_readings
#print axioms hasSum_quotient
#print axioms removable_iff
#print axioms decode_residue
#print axioms decode_error
#print axioms chainTest_iff_block
#print axioms chainTest_iff_entire
#print axioms pole_of_transcendental
#print axioms isAlgebraic_weighted_iff_removable
#print axioms finrank_weighted_eq_residue
#print axioms hasMellin_weighted
#print axioms tendsto_mellin_zero

end MahlerPoles
