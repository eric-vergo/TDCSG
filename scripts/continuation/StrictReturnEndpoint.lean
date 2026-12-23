/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG

/-!
# Strict returns at the sevenfold certificate radius

A rational noninteger radius cannot be the exact cost of a word from
an algebraic integer. The resulting slack depends on the word.
-/

open Set Filter Metric Topology Complex Equiv TDCSG TDCSG.Continuation
open TDCSG.Continuation.ReturnGermLimit TDCSG.CriticalRadius
open TDCSG.CriticalRadius.RotationCentres TDCSG.Family
open scoped ComplexConjugate

namespace StrictReturnEndpoint

variable {n : ℕ} {r ε : ℝ} {x y u : ℂ}

local notation "B" => (1.623576155884372 : ℝ)

private theorem integral_norm (hx : IsIntegral ℤ x) : IsIntegral ℤ ‖x‖ := by
  have hconj : IsIntegral ℤ (conj x) := hx.map (conjAe.restrictScalars ℤ)
  have hsq := hx.mul hconj
  rw [Complex.mul_conj', ← ofReal_pow] at hsq
  exact IsIntegral.of_pow (n := 2) (by decide)
    ((isIntegral_algHom_iff ((Algebra.ofId ℝ ℂ).restrictScalars ℤ) ofReal_injective).1 hsq)

/-- Each pre-letter distance is an algebraic integer, hence so is the maximum. -/
theorem wordCost_integral (hn : n ≠ 0) (hx : IsIntegral ℤ x) (w : List Letter) :
    IsIntegral ℤ (wordCost n w x) := by
  induction w generalizing x with
  | nil => exact isIntegral_zero
  | cons l w ih =>
    have hc : IsIntegral ℤ l.center := by
      cases l
      exacts [IsIntegral.neg isIntegral_one, IsIntegral.neg isIntegral_one,
        isIntegral_one, isIntegral_one]
    have hf : IsIntegral ℤ (l.factor n) := by
      apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
      rw [Exterior.factor_full_power (Nat.pos_of_ne_zero hn)]
      exact isIntegral_one
    rw [wordCost_cons]
    rcases le_total (dist x l.center) (wordCost n w (l.glob n x)) with h | h
    · rw [max_eq_right h]
      exact ih (hc.add (hf.mul (hx.sub hc)))
    rw [max_eq_left h, dist_eq_norm]
    exact integral_norm (hx.sub hc)

/-- Closed words from an integral seed have strict realizations whenever
the radius is not an algebraic integer. The slope is unchanged. -/
theorem strict_frame (hn : n ≠ 0) (hr : 0 ≤ r) (h : ¬ IsIntegral ℤ r)
    (hx : IsIntegral ℤ x) (hy : y ∈ frameEndpoints n r x u) :
    ∃ a : Motion n r x y, a.slope = u := by
  obtain ⟨w, hw, he⟩ := hy
  have hlt : wordCost n w x < r := lt_of_le_of_ne ((wordCost_le_iff hr).mpr hw)
    fun heq ↦ h (heq ▸ wordCost_integral hn hx w)
  exact ⟨⟨u, _, hlt, (mem_frameEndpoints_iff_reachableFrame hn).mp
    ⟨w, (wordCost_le_iff (wordCost_nonneg n w x)).mp le_rfl, he⟩⟩, rfl⟩

theorem nonintegral : ¬ IsIntegral ℤ B := by
  intro h
  obtain ⟨k, hk⟩ := h.mem_range_ratCast_iff.mp ⟨(1.623576155884372 : ℚ), by norm_num⟩
  have h1 : (1 : ℤ) < k := by exact_mod_cast (show (1 : ℝ) < k by rw [hk]; norm_num)
  have h2 : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < 2 by rw [hk]; norm_num)
  omega

theorem seven_scales :
    ∃ C : ℂ, IsAlgebraic ℚ C ∧ 0 < ‖C‖ ∧ ‖C‖ < 1 ∧ ∀ u : ℂ, u ^ 7 = 1 →
      ∀ k : ℕ, ∃ a : Motion 7 B 0 (C ^ k * (1 - u)), a.slope = u := by
  obtain ⟨C, g, hC, ha, hg, h⟩ := seven_copy
  exact ⟨C, ha, norm_pos_iff.mpr hC, (scaled_centres (by decide) (by norm_num)
    (by norm_num) hC hg h).1, fun u hu k ↦ strict_frame (by decide) (by norm_num)
      nonintegral isIntegral_zero (scaled_rotations (by decide) (by norm_num)
        (by norm_num) hC hg h hu k)⟩

theorem seven_slope_iff : NearSlope 7 B 0 u ↔ u ^ 7 = 1 := by
  constructor
  · intro h
    obtain ⟨_, a, rfl⟩ := (mem_closure_iff_frequently.mp h).exists
    exact a.slope_pow (by decide)
  intro hu
  obtain ⟨C, -, -, hc, h⟩ := seven_scales
  have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).mul_const (1 - u)
  rw [zero_mul] at ht
  exact mem_closure_of_tendsto ht (Eventually.of_forall (h u hu))

theorem seven_accPt : AccPt (0 : ℂ) (𝓟 (strictOrbit 7 B 0)) := by
  have h := isPrimitiveRoot_factor (by decide : 7 ≠ 0)
  apply accPt_iff_frequently.mpr
  refine (mem_closure_iff_frequently.mp (seven_slope_iff.mpr h.pow_eq_one)).mono ?_
  rintro y ⟨a, ha⟩
  refine ⟨?_, (motion_iff (by decide)).mp ⟨a⟩⟩
  rintro rfl
  rw [odd_loop (by decide) a] at ha
  exact h.ne_one (by decide) ha.symm

theorem strict_infinite : (strictOrbit 7 B 0).Infinite := .of_accPt seven_accPt

theorem seven (p : HolGerm 0) :
    PathIndependent 7 B p ∧
    (CoeffContinuous 7 B p ↔ ∀ k, p.coeff k ≠ 0 → 7 ∣ k) ∧
    (LocalRepresentative 7 B p ↔ p.val.IsConstant) := by
  have h := isPrimitiveRoot_factor (by decide : 7 ≠ 0)
  exact ⟨odd_pathIndependent (by decide) p,
    coeff_iff_of_primitive (by decide) (seven_slope_iff.mpr h.pow_eq_one) h p,
    representative_iff_of_accPt (by decide) seven_accPt p⟩

/-- A strict motion also acts at all sufficiently close seeds. -/
private theorem nearby (a : Motion n r 0 y) :
    ∀ᶠ x in 𝓝 (0 : ℂ), ∃ b : Motion n r x (a.act x), b.slope = a.slope := by
  obtain ⟨t, ht, hf⟩ := a.legal
  obtain ⟨s, hs, hsr⟩ := exists_between ht
  filter_upwards [ball_mem_nhds (0 : ℂ) (sub_pos.mpr hs)] with x hx
  refine ⟨⟨a.slope, s, hsr, ?_⟩, rfl⟩
  simpa [Motion.act] using hf.of_dist_le (s := s) (mem_ball.mp hx).le

/-- Every compatible slope occurs at punctured strict returns, even slope one.
Prepend a sufficiently small return to a nonzero one. -/
theorem seven_punctured (hu : u ^ 7 = 1) :
    ∃ᶠ y in 𝓝 (0 : ℂ), y ≠ 0 ∧ ∃ a : Motion 7 B 0 y, a.slope = u := by
  have h := isPrimitiveRoot_factor (by decide : 7 ≠ 0)
  apply frequently_iff.mpr
  intro S hS
  obtain ⟨y, ⟨a, ha⟩, hy⟩ :=
    ((mem_closure_iff_frequently.mp (seven_slope_iff.mpr h.pow_eq_one)).and_eventually
      (eventually_mem_set.mpr hS).eventually_nhds).exists
  have hy' : y ≠ 0 := by
    rintro rfl
    rw [odd_loop (by decide) a] at ha
    exact h.ne_one (by decide) ha.symm
  have hv : (u / a.slope) ^ 7 = 1 := by rw [div_pow, a.slope_pow (by decide), hu, div_one]
  obtain ⟨x, ⟨b, hb⟩, ⟨c, hc⟩, hx, h'⟩ :=
    ((mem_closure_iff_frequently.mp (seven_slope_iff.mpr hv)).and_eventually
      ((nearby a).and (a.tendsto.eventually ((eventually_ne_nhds hy').and hy)))).exists
  refine ⟨a.act x, h', hx, b.trans c, ?_⟩
  change c.slope * b.slope = _
  rw [hc, hb, mul_div_cancel₀ _ (a.slope_ne_zero (by decide))]

/-- For each accuracy, one smaller radius suffices for all fourteen phases.
The endpoints can be taken distinct from the source even for the two signs. -/
theorem seven_phases (hε : 0 < ε) :
    ∃ t ∈ Ioo 1 B, ∀ r ≥ t, ∀ z : ℂ,
      (∃ G ∈ spinLiftGroup 7 r, G.1 0 ≠ 0 ∧ dist (G.1 0) 0 < ε ∧
        spinLiftPhase G 0 = z) ↔ z ^ 14 = 1 := by
  have hn : 7 ≠ 0 := by decide
  have hall : ∀ᶠ t in 𝓝[<] B, ∀ z ∈ {z : ℂ | z ^ 14 = 1},
      ∃ y ≠ (0 : ℂ), dist y 0 < ε ∧ ReachableFrame 7 t 0 (z ^ 2, y) := by
    apply (eventually_all_finite (finite_setOf_pow_eq_one (by decide : 14 ≠ 0))).mpr
    intro z hz
    have hz' : (z ^ 2) ^ 7 = 1 := by rw [← pow_mul]; exact hz
    obtain ⟨y, ⟨hy, a, ha⟩, hd⟩ :=
      ((seven_punctured hz').and_eventually (eventually_mem_set.mpr
        (ball_mem_nhds (0 : ℂ) hε))).exists
    obtain ⟨q, hq, hf⟩ := a.legal
    rw [ha, mul_zero, sub_zero] at hf
    filter_upwards [(eventually_gt_nhds hq).filter_mono nhdsWithin_le_nhds] with t ht
    exact ⟨y, hy, mem_ball.mp hd, hf.mono ht.le⟩
  have hgt : ∀ᶠ t in 𝓝[<] B, 1 < t :=
    (eventually_gt_nhds (by norm_num : 1 < B)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hlt, h⟩ := (hgt.and (eventually_mem_nhdsWithin.and hall)).exists
  refine ⟨t, ⟨ht, hlt⟩, fun r htr z ↦ ?_⟩
  have hr := zero_lt_one.trans (ht.trans_le htr)
  constructor
  · rintro ⟨G, hG, -, -, rfl⟩
    exact spinLiftPhase_pow hn hr hG _
  intro hz
  obtain ⟨y, hy, hd, hf⟩ := h z hz
  obtain ⟨G, hG, hbase, hphase⟩ := (hf.mono htr).exists_spinLift hn hr
  have hGy : G.1 0 = y := by simpa using hbase
  have he : spinLiftPhase G 0 ^ 2 = z ^ 2 := hphase
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hp | hp
  · exact ⟨G, hG, by rwa [hGy], by rwa [hGy], hp⟩
  have h0 : (0 : ℂ) ∈ diskUnion r r :=
    .inr (by simpa [rightDisk, mem_closedBall, rightCenter] using (ht.trans_le htr).le)
  obtain ⟨H, hH, hfix, hsign⟩ := exists_fixed_spinLiftPhase_eq_neg_one hn hr h0
  refine ⟨G * H, (spinLiftGroup 7 r).mul_mem hG hH, ?_, ?_, ?_⟩
  · simpa only [Prod.fst_mul, Perm.mul_apply, hfix, Perm.one_apply, hGy] using hy
  · simpa only [Prod.fst_mul, Perm.mul_apply, hfix, Perm.one_apply, hGy] using hd
  rw [spinLiftPhase_mul hn hr hG hH, hfix, Perm.one_apply, hp, hsign, mul_neg_one, neg_neg]

#print axioms wordCost_integral
#print axioms strict_frame
#print axioms nonintegral
#print axioms seven_scales
#print axioms seven_slope_iff
#print axioms seven_accPt
#print axioms strict_infinite
#print axioms seven
#print axioms seven_punctured
#print axioms seven_phases

end StrictReturnEndpoint
