/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Independent checks of finite mask estimates and polynomial Mahler poles
-/

open Filter Topology Polynomial
open TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Five TDCSG.Walls
open TDCSG.Walls.MaskPower TDCSG.Walls.StarModel
open TDCSG.Continuation.Mahler TDCSG.Continuation.Mahler.Poles

namespace TDCSG.MaskPoleReview

/-- The difference mask violates the actual control predicate at every smaller power. -/
theorem no_small_control {p n : ℕ} (hp : p ≤ n) (K : ℝ) :
    ¬ Control (taps n) 0 p K := by
  intro h
  obtain ⟨c, ε, -, hc, hm, he, hlt⟩ := lower hp (show 0 < |K| + 1 by positivity)
  have hε := (norm_nonneg _).trans (he 0)
  have ht := h (MaskPower.weight n) c 1 ε hc hm he 0
  rw [(taps_spec n).2.2.1, norm_one, one_mul, one_pow, mul_one] at ht
  exact hlt.not_ge (ht.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)) hε))

/-- A fixed gap in the tap norms also gives a linear estimate. -/
theorem dominant_pair {c : ℂ → ℂ} (hc : Summable c) {a b u v : ℂ} (hu : ‖v‖ < ‖u‖)
    {ε : ℝ} (he : ∀ z, ‖u * c (z - a) + v * c (z - b)‖ ≤ ε) (x : ℂ) :
    (‖u‖ - ‖v‖) * ‖c x‖ ≤ ε := by
  let M := ⨆ z, ‖c z‖
  have hM : BddAbove (Set.range fun z ↦ ‖c z‖) := by
    refine ⟨∑' z, ‖c z‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hc.norm.le_tsum z fun _ _ ↦ norm_nonneg _
  have hu' : 0 < ‖u‖ := (norm_nonneg _).trans_lt hu
  have h : ‖u‖ * M ≤ ε + ‖v‖ * M := by
    refine (le_div_iff₀' hu').mp (ciSup_le fun z ↦ (le_div_iff₀' hu').mpr ?_)
    have h₁ := he (z + a)
    rw [add_sub_cancel_right] at h₁
    have h₂ := norm_sub_norm_le (u * c z) (-(v * c (z + a - b)))
    rw [norm_neg, norm_mul, norm_mul, sub_neg_eq_add] at h₂
    exact (sub_le_iff_le_add.mp (h₂.trans h₁)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_ciSup hM _) (norm_nonneg _)))
  refine (mul_le_mul_of_nonneg_left (le_ciSup hM x) (sub_nonneg.mpr hu.le)).trans ?_
  rw [sub_mul]
  exact sub_le_iff_le_add.mpr h

/-- A single physical window with constant background attains the factor two. -/
theorem single_window_sharp {s : ℝ} (hs : necklaceRadius 5 ≤ s) :
    let r := fun _ : Unit ↦ s
    let δ := fun _ : Unit ↦ (0 : ℂ)
    let c := fun _ : Unit ↦ (1 : ℂ)
    ArcTomography.DiskCut (OrbitMeter.closedSublevel s) s {-1, 1} ∧
      (∀ p, ‖ArcTomography.reading r δ c p - 1 / 2‖ ≤ 1 / 2) ∧
      ‖ArcTomography.slice r δ c s 0‖ ^ 2 = 2 * (1 / 2 : ℝ) * ∑' i, ‖c i‖ := by
  intro r δ c
  refine ⟨necklace_cut hs, ?_, ?_⟩
  · intro p
    simp only [ArcTomography.reading, ArcTomography.measurement, tsum_fintype,
      Fintype.sum_unique, δ, c, sub_zero, r]
    by_cases hp : p ∈ OrbitMeter.closedSublevel s
    · rw [Set.indicator_of_mem hp, show (1 : ℂ) - 1 / 2 = 1 / 2 by ring]
      norm_num
    · rw [Set.indicator_of_notMem hp]
      norm_num
  · have hi : Function.Injective (fun i ↦ (r i, δ i)) := Function.injective_of_subsingleton _
    rw [show ArcTomography.slice r δ c s 0 = 1 from ArcTomography.slice_eq hi c ()]
    norm_num [tsum_fintype, c]

/-- The complement of any nonempty translated internal chart is dense. -/
theorem dense_sites_miss_chart {s : ℝ} (hs : criticalRadius 5 < s) {x : ℂ}
    (hx : seedThreshold 5 x ≤ s) (j : Fin 5) (u : ℂ) :
    let S := (fun z ↦ z + u) '' sample x j s
    S.Nonempty ∧ ∃ D : Set ℂ, Dense D ∧ ∀ p ∈ D, S.indicator (fun _ ↦ (1 : ℂ)) p = 0 := by
  intro S
  obtain ⟨_, -, h⟩ := relativelyDense_sample hs hx j
  obtain ⟨z, hz, -⟩ := h 0
  have hc : S.Countable := by
    apply (Set.countable_range (fun a : Label ↦ Label.internal a + u)).mono
    rintro _ ⟨_, ⟨a, -, rfl, -⟩, rfl⟩
    exact ⟨a, rfl⟩
  exact ⟨⟨_, z, hz, rfl⟩, Sᶜ, hc.dense_compl ℝ, fun _ hp ↦ Set.indicator_of_notMem hp _⟩

/-- The chain test ignores constant terms, so the zero constant hypothesis matters. -/
theorem constant_trap {b : ℕ} (hb : 2 ≤ b) :
    chainTest b 1 = true ∧ ∀ k : ℤ, meromorphicOrderAt (quotient b 1) (mode b k) = -1 := by
  constructor
  · apply (chainTest_eq_true_iff hb).mpr
    intro m hm _
    exact chainCoeff_eq_zero_of_lt hb (by simpa)
  · intro k
    apply simple_pole hb
    simpa using (dirichlet_X_pow 0 (mode b k)).trans_ne (term_ne_zero _ _)

/-- At the excluded input zero even the one-term series evaluates to zero. -/
theorem zero_input {b : ℕ} (hb : 2 ≤ b) (k : ℤ) :
    weighted b X (0 : ℝ) = 0 ∧ ¬ Removable (quotient b X) (mode b k) := by
  constructor
  · simp [weighted, zero_pow (pow_ne_zero _ (show b ≠ 0 by omega))]
  · rw [removable_iff hb]
    simpa using (dirichlet_X_pow 1 (mode b k)).trans_ne (term_ne_zero _ _)

/-- A bound for unscaled residue errors acquires the factor log b. -/
theorem scaled_residue_error {b : ℕ} (hb : 2 ≤ b) {p : ℚ[X]} (hp : p.coeff 0 = 0)
    {S : Finset ℕ} (hS : ∀ n ∈ S, ¬ b ∣ n) (hsub : (residual b p).support ⊆ S)
    {m : ℕ} (hm : m ∈ S) {k : ℤ} {y : ℕ → ℂ} {ε : ℝ}
    (hy : ∀ j : ℕ, j < S.card → ‖y j - residue b p (k + j)‖ ≤ ε) :
    ‖decode b S m k (fun j ↦ y j * Real.log b) - (chainCoeff b p m : ℂ)‖ ≤
      (∑ j ∈ Finset.range S.card, ‖(Lagrange.basis S (node b) m).coeff j‖) *
        (ε * Real.log b) := by
  apply decode_error hb hp hS hsub hm
  intro j hj
  have h := mul_le_mul_of_nonneg_right (hy j hj) (Poles.log_pos hb).le
  have he := Complex.norm_real (Real.log b)
  rw [Real.norm_eq_abs, abs_of_pos (Poles.log_pos hb)] at he
  rwa [← he, ← norm_mul, sub_mul, residue, div_mul_cancel₀ _ (Poles.log_ne_zero hb), he] at h

/-- Telescoping removes every lattice singularity of the quotient while gamma still diverges. -/
theorem gamma_survives {b : ℕ} (hb : 2 ≤ b) :
    let p : ℚ[X] := X - X ^ b
    (∀ k, Removable (quotient b p) (mode b k)) ∧
      ¬ Removable (fun s ↦ Complex.Gamma s * quotient b p s) 0 := by
  intro p
  have he (s : ℂ) : dirichlet p s = Poles.factor b s := by
    rw [show p = X - X ^ b from rfl, dirichlet_sub, dirichlet_X_pow,
      show dirichlet X s = 1 by simpa [term] using dirichlet_X_pow 1 s]
    rfl
  refine ⟨fun k ↦ (removable_iff hb).mpr ((he _).trans (factor_mode hb k)), ?_⟩
  rintro ⟨g, hg, h⟩
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Poles.factor b z ≠ 0 := by
    simpa [mode] using (hasDerivAt_factor hb 0).eventually_ne (c := 0) (Poles.log_ne_zero hb)
  have ht : Tendsto (fun z ↦ z * g z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    apply Complex.tendsto_self_mul_Gamma_nhds_zero.congr'
    filter_upwards [h, hn] with z hz hz'
    rw [← hz, quotient, he, div_self hz', mul_one]
  have hl : Tendsto (fun z ↦ z * g z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have ht' : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ht'.mul (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact zero_ne_one (tendsto_nhds_unique hl ht)

/-- The first Mellin moment of a monomial agrees with geometric summation. -/
theorem monomial_mellin {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    HasMellin (fun t : ℝ ↦ ((weighted b (X ^ n) (Real.exp (-t)) : ℝ) : ℂ)) 1
      ((n : ℂ)⁻¹ / (1 - (b : ℂ)⁻¹)) := by
  have hp : (X ^ n : ℚ[X]).coeff 0 = 0 := by simp [coeff_X_pow, hn.ne]
  have h := hasMellin_weighted hb hp (show 0 < (1 : ℂ).re by simp)
  simpa only [quotient, Poles.factor, dirichlet_X_pow, Complex.Gamma_one, one_mul,
    term_eq_cpow hn, term_eq_cpow (show 0 < b by omega), Complex.cpow_neg_one,
    Complex.ofReal_natCast] using h

/-- Two monomials on one chain have identical residue columns and different readings. -/
theorem one_chain {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (D : ℕ) (k : ℤ) :
    residueColumn b D k (X ^ n) = residueColumn b D k (X ^ (n * b)) ∧
      weighted b (X ^ n) x - weighted b (X ^ (n * b)) x = x ^ n := by
  constructor
  · funext j
    simp only [residueColumn, residue, dirichlet_X_pow, term_mul hn (show 0 < b by omega),
      term_mode hb, mul_one]
  · have hp : (X ^ n : ℚ[X]).coeff 0 = 0 := by simp [coeff_X_pow, hn.ne]
    have h := (hasSum_weighted hb hp (show ‖x‖ < 1 by
      simpa only [Real.norm_of_nonneg hx.1.le] using hx.2)).summable.tsum_eq_zero_add
    rw [weighted, h, weighted, sub_eq_iff_eq_add]
    simp only [pow_zero, pow_one, map_pow, aeval_X, pow_succ, pow_mul]
    congr 1
    refine tsum_congr fun j ↦ ?_
    simp only [← pow_mul]
    ring_nf

#print axioms no_small_control
#print axioms dominant_pair
#print axioms single_window_sharp
#print axioms dense_sites_miss_chart
#print axioms constant_trap
#print axioms zero_input
#print axioms scaled_residue_error
#print axioms gamma_survives
#print axioms monomial_mellin
#print axioms one_chain

end TDCSG.MaskPoleReview
