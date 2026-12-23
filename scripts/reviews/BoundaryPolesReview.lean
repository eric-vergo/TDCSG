/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-! Independent tests of fivefold radius recovery and simultaneous logistic motion. -/

open Metric Set Filter
open TDCSG TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Walls.OrbitMeter
open TDCSG.Smoothing TDCSG.Smoothing.SigmoidPoles
open scoped Real Topology

namespace TDCSG.BoundaryPolesReview

local notation "F" => criticalRadius 5
local notation "S" => necklaceRadius 5
local notation "O" => orbit 5 5

/-- Arbitrary finite deletions preserve both inverse formulas, even at the first radius. -/
theorem recover_after_finite_deletions {r : ℝ} {x : ℂ}
    (hx : (O r r x).Infinite) {E : Set ℂ} (hE : E.Finite)
    {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) :
    radiusOfWidth L (width L (O r r x \ E)) = r ∧
      radiusOfDiameter (diam (O r r x \ E)) = r := by
  have hr := criticalRadius_le_of_infinite hx
  have hsub : O r r x \ E ⊆ O r r x := sdiff_subset
  have hb := isBounded_orbit hx
  have hlim (h : F < r) : strictSublevelClosure r ⊆ closure (O r r x \ E) := by
    change closure {z | seedThreshold 5 z < r} ⊆ _
    rw [← Walls.FiniteCut.common_limits h hx]
    intro z hz
    rw [← sdiff_union_inter (O r r x) E, derivedSet_union] at hz
    exact (derivedSet_subset_closure _) (hz.resolve_right fun he ↦
      Set.Infinite.of_accPt he (hE.subset inter_subset_right))
  have hb' := hb.subset hsub
  constructor
  · apply IsLeast.csInf_eq
    refine ⟨⟨hr, (width_mono L hsub hb).trans (radius_bounds_of_orbit_width hx hL).1.1.2⟩, ?_⟩
    rintro t ⟨ht, hw⟩
    rcases hr.eq_or_lt with h | h
    · exact h.ge.trans ht
    have hm := width_mono L (hlim h) hb'.closure
    rw [width_closure] at hm
    exact (radius_bounds_of_strictSublevelClosure_width h hL).1.2 ⟨ht, hm.trans hw⟩
  · apply IsLeast.csInf_eq
    refine ⟨⟨hr, (diam_mono hsub hb).trans (radius_bounds_of_orbit_diam hx).1.1.2⟩, ?_⟩
    rintro t ⟨ht, hw⟩
    rcases hr.eq_or_lt with h | h
    · exact h.ge.trans ht
    have hm := diam_mono (hlim h) hb'.closure
    rw [diam_closure] at hm
    exact (radius_bounds_of_strictSublevelClosure_diam h).1.2 ⟨ht, hm.trans hw⟩

/-- The common accumulation formula cannot be extended to the first radius. -/
theorem critical_limit_mismatch {x : ℂ} (hx : (O F F x).Infinite) :
    derivedSet (O F F x) ≠ strictSublevelClosure F := by
  obtain ⟨z, _, hz⟩ := hx.exists_accPt_of_subset_isCompact (isCompact_closure_orbit hx)
    subset_closure
  rw [strictSublevelClosure_eq_empty_of_le le_rfl]
  exact Set.Nonempty.ne_empty ⟨z, hz⟩

/-- Changing unit direction can hide a full unit of radius even for the same seed. -/
theorem changed_direction_tie {r : ℝ} (hr : S ≤ r) :
    (O r r 0).Infinite ∧ (O (r + 1) (r + 1) 0).Infinite ∧
      width Complex.reCLM (O r r 0) = width Complex.imCLM (O (r + 1) (r + 1) 0) := by
  have ha := criticalRadius_five_lt_necklaceRadius.le.trans hr
  have hb : r ≤ r + 1 := le_add_of_nonneg_right zero_le_one
  have hx := five_critical_coexistence.1.mono (orbit_mono 5 5 ha ha 0)
  have hy := hx.mono (orbit_mono 5 5 hb hb 0)
  refine ⟨hx, hy, ?_⟩
  rw [width_orbit_eq hr hx Complex.reCLM_norm, width_orbit_eq (hr.trans hb) hy Complex.imCLM_norm]
  simp
  ring

/-- The real Hausdorff distance to the empty set cannot certify coverage in Lean. -/
theorem empty_sample_fails {r : ℝ} (hr : F < r) :
    (O r r 0).Infinite ∧ hausdorffDist (∅ : Set ℂ) (O r r 0) = 0 ∧
      radiusOfDiameter (diam (∅ : Set ℂ)) < r := by
  exact ⟨five_critical_coexistence.1.mono (orbit_mono 5 5 hr.le hr.le 0), hausdorffDist_empty',
    (radiusOfDiameter_le_of_subset_orbit five_critical_coexistence.1 (empty_subset _)).trans_lt hr⟩

/-- For a single centered antipodal pair the common angular sweep gives a
dense set of nonresonant right turn vectors exactly for an irrational total pair turn. -/
theorem centered_pair_sweep_iff {s R h r : ℝ} {n : ℕ} {z : Bool → ℂ}
    (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0) (hr : 0 < r)
    (hz : ∀ i, ‖z i‖ = r) (hd : Function.Injective z) (hop : z false = -z true)
    (hR : r ^ 2 + 1 = R ^ 2) :
    Dense {t : ℝ | (∀ i, Complex.exp (t * Complex.I) * z i ≠ 1) ∧ ∀ k : Bool → ℤ,
      (∃ m : ℤ, ∑ i, (k i : ℝ) * logisticTurns (· ^ 2) s n R h
        ‖Complex.exp (t * Complex.I) * z i - 1‖ = m) → k = 0} ↔ Irrational (s / n) := by
  let g := logisticTurns (· ^ 2) s n R h
  let a (t : ℝ) (i : Bool) := g ‖Complex.exp (t * Complex.I) * z i - 1‖
  have hsum (t : ℝ) : a t true + a t false = s / n := by
    unfold a g
    rw [hop, mul_neg]
    exact antipodal_sum _ _ _ (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hz, hR])
  constructor
  · intro hdense
    obtain ⟨t, _, ht⟩ := hdense.nonempty
    rw [irrational_iff_ne_rational]
    intro p q hq he
    have hzero := ht (fun _ ↦ q) ⟨p, by
      change ∑ i, (q : ℝ) * a t i = _
      rw [Fintype.sum_bool, ← mul_add, hsum, he, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hq)]⟩
    exact hq (congrFun hzero true)
  intro hi
  let U := {t : ℝ | ∀ i, Complex.exp (t * Complex.I) * z i ≠ 1}
  have hU : Dense U := by
    apply (dense_free_angles (R := 0) hs hn hh hr hz hd (.inl (by nlinarith))).mono
    exact fun _ ht ↦ ht.1
  have hu : IsOpen U := by
    unfold U
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun (by fun_prop) continuous_const
  let T (k : Bool → ℤ) (t : ℝ) := ∑ i, (k i : ℝ) * a t i
  have hc : Continuous g := continuous_logisticTurns (continuous_id.pow 2) hn _ _ _
  have hcT (k) : Continuous (T k) := by unfold T a; fun_prop
  have hlocal (x : ℝ) (k : Bool → ℤ) (m : ℤ)
      (hm : ∀ᶠ t in 𝓝 x, T k t = m) : k = 0 := by
    have he : (k true : ℝ) = k false :=
      antipodal_coeff hs hn hh hr hz hd (by decide : true ≠ false) hop hR
        (a := fun i ↦ (k i : ℝ)) hm
    have hk : k false = 0 := by
      by_contra hnz
      have h := hm.self_of_nhds
      unfold T at h
      rw [Fintype.sum_bool, he, ← mul_add, hsum] at h
      exact (hi.intCast_mul hnz).ne_int m h
    have hk' := (Int.cast_injective (α := ℝ) he).trans hk
    funext i
    cases i <;> assumption
  apply (hU.inter_of_isOpen_left (dense_of_local_relations T Int.cast (· = 0) hcT hlocal)
    hu).mono
  exact fun _ ht ↦ ⟨ht.1, fun k ⟨m, hm⟩ ↦ ht.2 k m hm⟩

/-- Two centered pairs have a common integer relation for every multiplier. -/
theorem two_pairs_locked {r R : ℝ} (s h : ℝ) (n : ℕ) {z : Bool × Bool → ℂ}
    (hz : ∀ i, ‖z i‖ = r) (hop : ∀ b, z (b, false) = -z (b, true))
    (hR : r ^ 2 + 1 = R ^ 2) :
    ∃ k : Bool × Bool → ℤ, k ≠ 0 ∧ ∀ t : ℝ, ∑ i, (k i : ℝ) * logisticTurns (· ^ 2) s n R h
      ‖Complex.exp (t * Complex.I) * z i - 1‖ = 0 := by
  refine ⟨fun i ↦ if i.1 then 1 else -1, ?_, ?_⟩
  · intro he
    simpa using congrFun he (true, true)
  intro t
  let a (i) := logisticTurns (· ^ 2) s n R h ‖Complex.exp (t * Complex.I) * z i - 1‖
  have hsum (b) : a (b, true) + a (b, false) = s / n := by
    unfold a
    rw [hop, mul_neg]
    exact antipodal_sum _ _ _ (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hz, hR])
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, Int.cast_neg,
    Int.cast_one, one_mul, neg_mul]
  change a (true, true) + a (true, false) + (-(a (false, true)) + -(a (false, false))) = 0
  linarith [hsum true, hsum false]

/-- For this circle, repetitions among the starting sites are the only obstruction. -/
theorem dense_iff_injective {ι : Type*} [Finite ι] {z : ι → ℂ} {f : ℝ → ℝ}
    (hcf : Continuous f) (hif : InjOn f (Ioi 0)) {r : ℝ} (hr : 0 < r)
    (hz : ∀ i, ‖z i‖ = r) (hi : Irrational (f r)) {s R h : ℝ} {n : ℕ}
    (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0) :
    DenseRange (fun l i ↦ forwardWord f (logisticTurns (· ^ 2) s n R h) l (z i)) ↔
      Function.Injective z := by
  classical
  constructor
  · intro hd i j he
    have h := hd.equalizer (continuous_apply i) (continuous_apply j)
      (by funext l; simp [he])
    symm
    simpa using congrFun h (fun k ↦ if k = i then (1 : ℂ) else 0)
  · exact fun hd ↦ denseRange_forwardWord_logistic_on_circle hcf hif hd hr hz hi hs hn hh

/-- A rational left turn can trap the right center even for a continuous injective profile. -/
theorem rational_left_trap {g : ℝ → ℝ} (l : List Bool) : forwardWord id g l 1 = 1 := by
  have hp : phase 1 = 1 := phase_eq_one_iff.mpr ⟨1, by simp⟩
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [forwardWord, twist, hp, ih]

/-- A common forward word can approximate a repeated target, but never hit it exactly. -/
theorem approximate_collision {f : ℝ → ℝ} (hcf : Continuous f) (hif : InjOn f (Ioi 0))
    {r : ℝ} {z : Bool → ℂ} (hd : Function.Injective z) (hr : 0 < r)
    (hz : ∀ i, ‖z i‖ = r) (hi : Irrational (f r)) {s R h : ℝ} {n : ℕ}
    (hs : s ≠ 0) (hn : n ≠ 0) (hh : h ≠ 0) (w : ℂ) :
    (∀ ε > 0, ∃ l, ∀ i, dist (forwardWord f (logisticTurns (· ^ 2) s n R h) l (z i)) w < ε) ∧
      ¬ ∃ l, ∀ i, forwardWord f (logisticTurns (· ^ 2) s n R h) l (z i) = w := by
  constructor
  · intro ε hε
    have hdense := denseRange_forwardWord_logistic_on_circle (R := R)
      hcf hif hd hr hz hi hs hn hh
    obtain ⟨l, hl⟩ := hdense.exists_dist_lt (fun _ ↦ w) hε
    exact ⟨l, (dist_pi_lt_iff hε).mp (by rw [dist_comm]; exact hl)⟩
  · rintro ⟨l, hl⟩
    exact Bool.false_ne_true (hd (forwardWord_injective _ _ l
      ((hl false).trans (hl true).symm)))

#print axioms recover_after_finite_deletions
#print axioms critical_limit_mismatch
#print axioms changed_direction_tie
#print axioms empty_sample_fails
#print axioms centered_pair_sweep_iff
#print axioms two_pairs_locked
#print axioms dense_iff_injective
#print axioms rational_left_trap
#print axioms approximate_collision

#print axioms radius_dist_le_of_orbit_width
#print axioms radiusOfDiameter_sample_bounds
#print axioms hausdorffDist_orbit_eq_of_necklaceRadius_le
#print axioms exists_exclusive_zero
#print axioms independent
#print axioms displace_of_local
#print axioms right_opposite
#print axioms independent_left
#print axioms denseRange_forwardWord_logistic_on_circle

end TDCSG.BoundaryPolesReview
