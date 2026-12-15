/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! Independent tests for crossings, mechanical words and simultaneous rotations. -/

open Set Relation TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Walls.FiniteCut
open scoped Real

namespace TDCSG.CrossingsReview

/-- Each chain has one unit step. Every pair attains the universal bound. -/
theorem crossing_equality :
    ∃ A B : Set ℂ, ∃ a b c d : ℂ, a ∈ A ∧ c ∈ B ∧
      ReflTransGen (fun p q : ℂ ↦ q ∈ A ∧ ‖q - p‖ ≤ 1) a b ∧
      ReflTransGen (fun p q : ℂ ↦ q ∈ B ∧ ‖q - p‖ ≤ 1) c d ∧
      (∀ p ∈ A, c.im < p.im ∧ p.im < d.im) ∧
      (∀ q ∈ B, a.re < q.re ∧ q.re < b.re) ∧
      (∀ p ∈ A, ∀ q ∈ B, ‖p - q‖ ^ 2 = 1 / 2) ∧
      (∃ p ∈ A, ∃ q ∈ B, ‖p - q‖ ^ 2 ≤ 1 / 2) := by
  let a : ℂ := ⟨-1 / 2, 0⟩
  let b : ℂ := ⟨1 / 2, 0⟩
  let c : ℂ := ⟨0, -1 / 2⟩
  let d : ℂ := ⟨0, 1 / 2⟩
  let A : Set ℂ := {a, b}
  let B : Set ℂ := {c, d}
  have ha : a ∈ A := .inl rfl
  have hc : c ∈ B := .inl rfl
  have hA : ReflTransGen (fun p q : ℂ ↦ q ∈ A ∧ ‖q - p‖ ≤ 1) a b := by
    refine .single ⟨.inr rfl, ?_⟩
    rw [show b - a = 1 by apply Complex.ext <;> norm_num [a, b], norm_one]
  have hB : ReflTransGen (fun p q : ℂ ↦ q ∈ B ∧ ‖q - p‖ ≤ 1) c d := by
    refine .single ⟨.inr rfl, ?_⟩
    rw [show d - c = Complex.I by apply Complex.ext <;> norm_num [c, d], Complex.norm_I]
  have hV : ∀ p ∈ A, c.im < p.im ∧ p.im < d.im := by
    rintro _ (rfl | rfl) <;> norm_num [a, b, c, d]
  have hH : ∀ q ∈ B, a.re < q.re ∧ q.re < b.re := by
    rintro _ (rfl | rfl) <;> norm_num [a, b, c, d]
  refine ⟨A, B, a, b, c, d, ha, hc, hA, hB, hV, hH, ?_, crossing_sq ha hc hA hB hV hH⟩
  rintro _ (rfl | rfl) _ (rfl | rfl) <;>
    norm_num [Complex.sq_norm, Complex.normSq_apply, a, b, c, d]

/-- The strict threshold test cannot include the first radius. -/
theorem strict_at_first :
    ∃ x, seedThreshold 5 x = criticalRadius 5 ∧ (strictOrbit 5 (criticalRadius 5) x).Infinite := by
  obtain ⟨x, _, _, _, hi, _⟩ := exists_disjoint_infinite_strictOrbits_five
  have hc := hi.mono (strictOrbit_subset_orbit 5 _ _)
  have h : (infiniteRadii 5).Nonempty := ⟨_, infinite_GG_of_infinite_orbit hc⟩
  exact ⟨x, le_antisymm ((infinite_orbit_iff_seedThreshold_le h).mp hc)
    ((isLeast_seedThreshold h).2 (mem_range_self _)), hi⟩

/-- Every nonpositive price includes the diagonal, which cannot be separated. -/
theorem certification (r : ℝ) : (∃ N, Certified 5 r N) ↔ 0 < r ∧ r ≠ criticalRadius 5 := by
  rcases lt_or_ge 0 r with hr | hr
  · rw [exists_certified_five_iff hr, and_iff_right hr]
  refine iff_of_false ?_ (fun h ↦ hr.not_gt h.1)
  rintro ⟨N, h⟩
  have hn : ¬ Within 5 r 0 0 N := fun ⟨_, hK, _⟩ ↦ hK.target hK.source
  exact hn (or_self_iff.mp (h 0 0 (by simp [ENNReal.ofReal_eq_zero.mpr hr])).2)

section AxialExample

local notation "U" => overlapSuperRadius 10 10
local notation "X" => ((√5 : ℝ) : ℂ) - 2
local notation "Y" => Five.Cyc.embed ⟨13, 2, 6, 10⟩

/-- Even the set of sites is determined at the optimal budget. -/
theorem unique_barrier :
    (∃! K, Barrier 10 U X Y K ∧ K.ncard ≤ 52) ∧ ¬ Within 10 U X Y 51 ∧
      ¬ Within 10 U Y X 52 := by
  have h : Admissible 10 10 := by unfold Admissible; decide
  have hu := zero_lt_one.trans
    ((one_lt_firstRadius h).trans_le (firstRadius_le_overlapSuperRadius h))
  obtain ⟨_, _, _, _, hn, hw⟩ := axial_ten
  have he {K} (hc : Barrier 10 U X Y K) (hk : K.ncard ≤ 52) :
      strictOrbit 10 U X = K :=
    eq_of_subset_of_ncard_le (hc.strictOrbit_subset (by decide) hu)
      (hk.trans_eq Axial.strict_orbit.2.symm) hc.finite
  obtain ⟨K, hK, hk⟩ := (hw 52).mpr le_rfl
  exact ⟨⟨K, ⟨hK, hk⟩, fun _ hL ↦ (he hL.1 hL.2).symm.trans (he hK hk)⟩,
    fun h ↦ (by decide : ¬ 52 ≤ 51) ((hw 51).mp h), fun ⟨L, hl, _⟩ ↦ hn ⟨L, hl⟩⟩

end AxialExample

local notation "T" => seedThreshold 5

/-- A seed is isolated in its own closed sublevel exactly at a local minimum. -/
theorem isolated_iff {x : ℂ} (hx : criticalRadius 5 < T x) :
    x ∉ derivedSet {z | T z ≤ T x} ↔ IsLocalMin T x := by
  rw [seed_limits hx]
  constructor
  · intro h
    have hm : (closure {z | T z < T x})ᶜ ∈ nhds x := isClosed_closure.isOpen_compl.mem_nhds h
    exact Filter.mem_of_superset hm fun z hz ↦
      show T x ≤ T z from le_of_not_gt fun hlt ↦ hz (subset_closure hlt)
  intro hmin h
  have hm : {z | T x ≤ T z} ∈ nhds x := hmin
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp h _ hm
  exact (show T x ≤ T z from hz).not_gt hz'

/-- Every infinite orbit has the same accumulation points as the whole sublevel. -/
theorem orbit_limits {r : ℝ} {x : ℂ} (hr : criticalRadius 5 < r)
    (hx : (orbit 5 5 r r x).Infinite) :
    derivedSet (orbit 5 5 r r x) = derivedSet {z | T z ≤ r} := by
  rw [common_limits hr hx, seed_limits hr]

/-- Away from finitely many radii per cutoff every infinite closed orbit
is dense in the set of seeds whose closed orbit is infinite. -/
theorem outside_finite {t : ℝ} (ht : criticalRadius 5 < t) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ r ≥ t, r ∉ E → ∀ x : ℂ, (orbit 5 5 r r x).Infinite →
      closure (orbit 5 5 r r x) = {z | T z ≤ r} := by
  refine ⟨_, (finite_minima ht).image T, fun r hr he x hx ↦ ?_⟩
  have hn : (infiniteRadii 5).Nonempty := ⟨_, infinite_GG_of_infinite_orbit hx⟩
  have h := ht.trans_le hr
  apply Subset.antisymm
  · refine closure_minimal ?_ (isClosed_le (lipschitzWith_seedThreshold hn).continuous
      continuous_const)
    intro y hy
    exact (infinite_orbit_iff_seedThreshold_le hn).mp (by rw [orbit_eq_of_mem hy]; exact hx)
  intro y hy
  apply derivedSet_subset_closure
  rw [orbit_limits h hx]
  rcases (show T y ≤ r from hy).eq_or_lt with e | hlt
  · rw [← e] at h hr ⊢
    exact by_contra fun hnot ↦ he ⟨y, ⟨hr, (isolated_iff h).mp hnot⟩, e⟩
  · rw [seed_limits h]
    exact subset_closure hlt

open Sturmian

local notation "α" => √2 - 1

private theorem slope : Irrational α ∧ α ∈ Ioo (0 : ℝ) 1 ∧ (↑(α) : ℂ) ∈ cyclotomicField 8 := by
  have h₁ : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h₂ : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by simpa using irrational_sqrt_two.sub_natCast 1, ⟨by linarith, by linarith⟩, ?_⟩
  have hq : Letter.factor 8 .a ∈ cyclotomicField 8 :=
    IntermediateField.subset_adjoin _ _ (mem_singleton _)
  have he : 2 * (Letter.factor 8 .a).re = √2 := by
    rw [Letter.factor, show -(2 * (π : ℂ) * Complex.I / (↑(8 : ℕ) : ℂ)) =
      ((-(π / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_re]
    simp [Complex.mul_re, Complex.mul_im, Real.cos_pi_div_four]
    ring
  rw [Complex.ofReal_sub, Complex.ofReal_one, ← he, ← Complex.add_conj]
  exact sub_mem (add_mem hq (conj_mem_cyclotomicField hq)) (one_mem _)

/-- A single critical seed works for all larger radii at mixed orders.
The same irrational slope is impossible for every placement at five and ten. -/
theorem slope_contrast :
    (∃ p : ℂ, ∀ r > firstRadius 4 8, ∃ d w, d ≠ 0 ∧
      (∀ x, MixedTracks 4 8 r w (bit α x) (fun i ↦ p + site d α x i)) ∧
      ∀ x i b, Walls.MixedSpelling.Active 4 8 r (w b) (p + site d α x i)) ∧
      (¬ ∃ r, SpellingReduction.Feasible 5 10 α univ r) := by
  obtain ⟨ha, hα, hk⟩ := slope
  obtain ⟨p, _, hp⟩ := hasInfinite_firstRadius (show Admissible 4 8 by unfold Admissible; decide)
  refine ⟨⟨p, fun r hr ↦ QuarticTracks.above (by decide) (by decide) hp ha hα hk hr⟩, ?_⟩
  rintro ⟨r, w, _, x, z, h⟩
  have hb := (mixedTracks_iff (by decide : 1 < 5) (by decide : 1 < 10)
    ha hα.1 hα.2 x).mp ⟨r, w, z, h⟩
  rw [Complex.ofReal_sub, Complex.ofReal_one] at hb
  exact ProjectionHeight.sqrt_two_notMem (by decide : Nat.lcm 5 10 ∣ 20)
    (by simpa using add_mem hb (one_mem (cyclotomicField (Nat.lcm 5 10))))

theorem infimum_and_criterion :
    IsGLB {r | SpellingReduction.Feasible 4 8 α univ r} (firstRadius 4 8) ∧
    (SpellingReduction.Feasible 4 8 α univ (firstRadius 4 8) ↔
      ∃ H, SpellingReduction.BoundedSize 4 8 α univ H) := by
  have h : Admissible 4 8 := by unfold Admissible; decide
  obtain ⟨ha, hα, hk⟩ := slope
  exact ⟨QuarticTracks.mixed h (by decide) ha hα hk,
    QuarticTracks.endpoint_iff h (by decide) ha hα hk⟩

open Smoothing

/-- The relation comparing two identical turns forbids a relative half turn,
even when the individual turns are irrational. -/
theorem locked (a : ℝ) :
    (fun i : Bool ↦ ((if i then a else a + 1 / 2 : ℝ) : AddCircle (1 : ℝ))) ∉
      closure (range (fun n : ℕ ↦ n • (fun _ : Bool ↦ (a : AddCircle (1 : ℝ))))) := by
  intro h
  obtain ⟨m, hm⟩ := (mem_closure_range_nsmul_coe_real_iff (fun _ : Bool ↦ a)
    (fun i ↦ if i then a else a + 1 / 2)).mp h (fun i ↦ if i then -1 else 1)
      ⟨0, by simp⟩
  norm_num [Fintype.sum_bool] at hm
  have h₁ : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
  have h₂ : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  omega

private theorem independent (u v m : ℤ) (h : u * √6 + v * (2 * √2) = (m : ℝ)) :
    u = 0 ∧ v = 0 := by
  have h₆ : Irrational (√6) := irrational_sqrt_ofNat_iff.mpr (by decide +kernel)
  have h₃ : Irrational (√3) := by simpa using Nat.prime_three.irrational_sqrt
  have h₀ : u = 0 ∨ v = 0 := by
    by_contra! hn
    have hn' : 8 * u * v ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hn.1) hn.2
    apply (h₃.intCast_mul hn').ne_int (m ^ 2 - 6 * u ^ 2 - 8 * v ^ 2)
    push_cast
    rw [← h, show √6 = √3 * √2 by rw [← Real.sqrt_mul (by norm_num)]; norm_num]
    linear_combination -(u * √3 + 2 * v) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      - 2 * (u : ℝ) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rcases h₀ with rfl | rfl
  · refine ⟨rfl, by_contra fun hv ↦ (irrational_sqrt_two.intCast_mul
      (mul_ne_zero hv (by decide : (2 : ℤ) ≠ 0))).ne_int m ?_⟩
    push_cast
    simpa [← mul_assoc] using h
  · exact ⟨by_contra fun hu ↦ (h₆.intCast_mul hu).ne_int m (by simpa using h), rfl⟩

private noncomputable def seeds (b : Bool) : ℂ := if b then (√2 : ℝ) else -1

private noncomputable def rate (r : ℝ) : ℝ := √2 * r

/-- Both initial turn vectors have a nonzero integer relation modulo one.
After a quarter turn of the second site in the left closure, the right turns are independent. -/
theorem resonant_dense :
    ‖seeds false‖ = 1 ∧ rate ‖seeds false - 1‖ + 2 * rate ‖seeds true - 1‖ = 4 ∧
      DenseRange (fun l i ↦ forwardWord id rate l (seeds i)) := by
  have h₁ : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hf : ‖seeds false - 1‖ = 2 := by
    rw [show seeds false - 1 = -2 by norm_num [seeds], norm_neg, Complex.norm_two]
  refine ⟨by simp [seeds], ?_, ?_⟩
  · rw [hf, show seeds true - 1 = ((√2 - 1 : ℝ) : ℂ) by simp [seeds],
      Complex.norm_of_nonneg (sub_nonneg.mpr h₁.le)]
    unfold rate
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hg : Continuous rate := continuous_const.mul continuous_id
  have hi : InjOn rate (Ioi 0) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ (by positivity : √2 ≠ 0) h
  have hs : ‖seeds true - 0‖ ∉ Submodule.span ℚ
      (insert 1 ((fun j ↦ ‖seeds j - 0‖) '' {false})) := by
    simp [seeds]
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
    exact irrational_sqrt_two ⟨q, by simpa [Rat.smul_def] using hq⟩
  obtain ⟨w, _, _, hw, ht, hv⟩ :=
    exists_twist_orbit_curve_of_notMem_turn_span 0 id seeds {false} true hs
  have hphase : phase (1 / 4) = Complex.I := by
    rw [phase, Circle.coe_exp, show 2 * π * (1 / 4) = π / 2 by ring]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have htrue : rate ‖w (1 / 4) true - 1‖ = √6 := by
    rw [ht, hphase, rate, show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    congr 1
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Complex.sq_norm, Real.sq_sqrt (by norm_num)]
    norm_num [seeds, Complex.normSq_apply]
  refine denseRange_forwardWord_of_mem_closure continuous_id hg
    (w := w (1 / 4)) (closure_mono ?_ (hw (1 / 4))) ?_
  · rintro _ ⟨n, rfl⟩
    refine ⟨List.replicate n false, funext fun i ↦ ?_⟩
    suffices ∀ z, forwardWord id rate (List.replicate n false) z = (twist 0 id)^[n] z from
      this (seeds i)
    induction n with
    | zero => intro; rfl
    | succ n ih => intro z; rw [List.replicate_succ, forwardWord, Function.iterate_succ_apply, ih]
  refine denseRange_forwardWord_of_right_no_relation continuous_id hg Function.injective_id.injOn hi
    _ ?_ ?_
  · rintro (_ | _)
    · rw [hv _ _ (mem_singleton _)]
      norm_num [seeds]
    · intro he
      rw [he, sub_self, norm_zero, rate, mul_zero] at htrue
      exact (by positivity : 0 < √6).ne htrue
  rintro k ⟨m, hm⟩
  rw [Fintype.sum_bool, htrue, hv _ _ (mem_singleton _), hf, rate, mul_comm (√2) 2] at hm
  obtain ⟨ht', hf'⟩ := independent _ _ _ hm
  funext b
  cases b
  · exact hf'
  · exact ht'

#print axioms crossing_equality
#print axioms strict_at_first
#print axioms certification
#print axioms unique_barrier
#print axioms two_tests
#print axioms cofinite_strict
#print axioms common_limits
#print axioms finite_minima
#print axioms seed_limits
#print axioms isolated_iff
#print axioms orbit_limits
#print axioms outside_finite
#print axioms slope_contrast
#print axioms infimum_and_criterion
#print axioms locked
#print axioms resonant_dense

#print axioms crossing_sq
#print axioms exists_strip_width
#print axioms exists_internal_diameter
#print axioms exact_five
#print axioms exists_uniform_bound_five
#print axioms exists_uniform_test_five
#print axioms infinite_strictOrbit_five_iff
#print axioms isAlgebraic_seedThreshold_five
#print axioms isAlgebraic_seedThreshold_five_of_isLocalMax
#print axioms exists_finite_minmax_five
#print axioms active_iff_radius_le_five
#print axioms exists_wordCost_eq_five
#print axioms mem_orbit_iff_endpoint_le_five
#print axioms exists_uniform_certified_five
#print axioms exists_certified_five_iff
#print axioms seedThreshold_eq_iInf_five
#print axioms exists_price_eq_seedThreshold_five
#print axioms Axial.strict_orbit
#print axioms axial_ten
#print axioms fifty_two_le_of_certified_ten

#print axioms QuarticTracks.mem_of_bounded_steps
#print axioms QuarticTracks.rankTest_quartic
#print axioms QuarticTracks.translate_span
#print axioms QuarticTracks.above
#print axioms QuarticTracks.mixed
#print axioms QuarticTracks.endpoint_iff
#print axioms QuarticTracks.equal
#print axioms QuarticTracks.algebraic
#print axioms QuarticTracks.seven_of_rank

#print axioms UnitAddTorus.mem_closure_range_nsmul_iff
#print axioms UnitAddTorus.denseRange_nsmul_of_no_relation
#print axioms closure_range_iterate_twist
#print axioms denseRange_forwardWord_of_left_no_relation
#print axioms denseRange_forwardWord_of_right_no_relation
#print axioms denseRange_forwardWord_of_mem_closure
#print axioms exists_twist_orbit_curve_of_notMem_turn_span
#print axioms exists_twist_orbit_curve_of_irrational_turn
#print axioms twist_neg_mem_closure_range_iterate_twist
#print axioms mapsTo_twist_neg_of_isClosed

end TDCSG.CrossingsReview
