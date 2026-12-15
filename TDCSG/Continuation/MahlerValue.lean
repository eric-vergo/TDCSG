/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Continuation.MahlerAuxiliary
public import TDCSG.Continuation.MahlerHeight
public import TDCSG.Continuation.MahlerTail
public import TDCSG.Continuation.MahlerValueSeries
public import TDCSG.Continuation.PrincipalFloor

/-!
# Transcendence of polynomial sums along a power orbit
-/

@[expose] public section

noncomputable section

namespace TDCSG.Continuation.Mahler

open Filter Polynomial
open scoped Topology

variable {b : ℕ} {r q : ℚ[X]} {x : ℝ}

private theorem continuous_bivariate (P : (ℚ[X])[X]) :
    Continuous (fun w : ℝ × ℝ ↦ P.eval₂ (aeval w.1).toRingHom w.2) := by
  simp only [eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun j _ ↦
    ((P.coeff j).continuous_aeval.comp continuous_fst).mul (continuous_snd.pow _)

/-- Finite cancellation to order `L` gives the same order of decay along the full series. -/
theorem exists_auxiliary_bound (hb : 2 ≤ b) (hr : r.coeff 0 = 0)
    {L : ℕ} {P : (ℚ[X])[X]} (h : X ^ L ∣ P.eval (partialSum b r L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2),
      |P.eval₂ (aeval t).toRingHom (weighted b r t)| ≤ C * t ^ L := by
  let S := partialSum b r L
  obtain ⟨Q, hQ⟩ : X ^ L ∣ P.eval S := h
  obtain ⟨F, hF⟩ : X ∣ taylor S P - C (P.eval S) :=
    X_dvd_iff.mpr (by simp [taylor_coeff_zero])
  have hPF : taylor S P = C (P.eval S) + X * F := by rw [← hF]; abel
  obtain ⟨B, hB, hbound⟩ := exists_norm_weighted_le (A := ℝ) hb hr
  have hI : IsCompact (Set.Icc (0 : ℝ) (1 / 2)) := isCompact_Icc
  have hJ : IsCompact (Set.Icc (-B) B) := isCompact_Icc
  obtain ⟨D, hD⟩ := hI.exists_bound_of_continuousOn Q.continuous_aeval.continuousOn
  obtain ⟨E, hE⟩ := (hI.prod hJ).exists_bound_of_continuousOn
    (continuous_bivariate F).continuousOn
  refine ⟨|D| + B * |E| + 1, by positivity, fun t ht ↦ ?_⟩
  have hpos : 0 < t := ht.1
  have hhalf : t ≤ 1 / 2 := ht.2
  have ht₁ : t < 1 := hhalf.trans_lt (by norm_num)
  have hpow : t ^ b ^ L ≤ t ^ L :=
    pow_le_pow_of_le_one hpos.le ht₁.le (Nat.lt_pow_self (show 1 < b by omega)).le
  have hhalf' : t ^ b ^ L ≤ 1 / 2 := by
    apply le_trans _ hhalf
    nth_rw 2 [← pow_one t]
    exact pow_le_pow_of_le_one hpos.le ht₁.le
      (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega)))
  let v : ℝ := weighted b r (t ^ b ^ L)
  have hv : |v| ≤ B * t ^ b ^ L := by
    simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hpos _)] using
      hbound (t := t ^ b ^ L) (by rw [Real.norm_of_nonneg (pow_nonneg hpos.le _)]; exact hhalf')
  have hv' : |v| ≤ B :=
    hv.trans (mul_le_of_le_one_right hB.le (pow_le_one₀ hpos.le ht₁.le))
  have hsum : weighted b r t = v + aeval t S := by
    have htrail := trail_weighted hb hr (show t ∈ Set.Ioo (0 : ℝ) 1 from ⟨hpos, ht₁⟩) L
    rw [trail, ← aeval_partialSum, sub_eq_iff_eq_add] at htrail
    exact htrail
  have heval := congrArg (fun G : (ℚ[X])[X] ↦ G.eval₂ (aeval t).toRingHom v) hPF
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, hQ, map_mul, map_pow] at heval
  rw [taylor_apply, eval₂_comp, eval₂_add, eval₂_X, eval₂_C] at heval
  change P.eval₂ (aeval t).toRingHom (v + aeval t S) =
    (aeval t X) ^ L * aeval t Q + v * F.eval₂ (aeval t).toRingHom v at heval
  rw [aeval_X, ← hsum] at heval
  have hF' : |F.eval₂ (aeval t).toRingHom v| ≤ E := by
    simpa only [Real.norm_eq_abs] using hE (t, v) ⟨⟨hpos.le, hhalf⟩, abs_le.mp hv'⟩
  have hQ' : |aeval t Q| ≤ D := by
    simpa only [Real.norm_eq_abs] using hD t ⟨hpos.le, hhalf⟩
  rw [heval]
  calc
    |t ^ L * aeval t Q + v * F.eval₂ (aeval t).toRingHom v|
        ≤ t ^ L * |aeval t Q| + |v| * |F.eval₂ (aeval t).toRingHom v| := by
          simpa only [abs_mul, abs_of_nonneg (pow_nonneg hpos.le _)] using
            abs_add_le (t ^ L * aeval t Q) (v * F.eval₂ (aeval t).toRingHom v)
    _ ≤ t ^ L * |D| + (B * t ^ L) * |E| :=
      add_le_add (mul_le_mul_of_nonneg_left (hQ'.trans (le_abs_self D)) (pow_nonneg hpos.le _))
        (mul_le_mul (hv.trans (mul_le_mul_of_nonneg_left hpow hB.le)) (hF'.trans (le_abs_self E))
          (abs_nonneg _) (by positivity))
    _ = (|D| + B * |E|) * t ^ L := by ring
    _ ≤ (|D| + B * |E| + 1) * t ^ L :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hpos.le L)

/-- An algebraic value forces a nonzero relation on a tail of the power orbit. -/
theorem exists_zeroTail_of_weighted (hb : 2 ≤ b) (hr : r.coeff 0 = 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x)
    (hy : IsAlgebraic ℚ (weighted b r x)) :
    ∃ P : (ℚ[X])[X], P ≠ 0 ∧ zeroTail b r x (weighted b r x) P := by
  obtain ⟨H, hH, hbnd⟩ := power_bound b hb r x (weighted b r x) hxa hy
  have hH₀ : 0 < H := zero_lt_one.trans hH
  have hd₀ : ∀ᶠ d : ℕ in atTop, x ^ d < H⁻¹ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2).eventually
      (Iio_mem_nhds (inv_pos.mpr hH₀))
  obtain ⟨d, hd, hdp⟩ := (hd₀.and (eventually_ge_atTop (1 : ℕ))).exists
  have hdH : x ^ d * H < 1 :=
    (lt_div_iff₀ hH₀).mp (by simpa only [one_div] using hd)
  obtain ⟨P, hP, hdeg, hcoeff, hdiv⟩ :=
    auxiliary (d ^ 2) d (partialSum b r (d ^ 2)) (by nlinarith)
  obtain ⟨C, _, hC⟩ := exists_auxiliary_bound hb hr hdiv
  have hn : Tendsto (fun k : ℕ ↦ d * b ^ k) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_)
      (tendsto_pow_atTop_atTop_of_one_lt (show 1 < b by omega))
    simpa only [one_mul] using Nat.mul_le_mul_right (b ^ k) hdp
  have hlimit : Tendsto (fun k : ℕ ↦ C * (x ^ d * H) ^ (d * b ^ k)) atTop (𝓝 0) := by
    have hnonneg : 0 ≤ x ^ d * H := mul_nonneg (pow_nonneg hx.1.le _) hH₀.le
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hdH).comp hn)
  refine ⟨P, hP, ?_⟩
  filter_upwards [hbnd d hdp P hdeg hcoeff, hlimit.eventually (Iio_mem_nhds zero_lt_one),
    (tendsto_powerOrbit hx hb).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with k hk hk' ht
  refine hk.resolve_right fun hk₁ ↦ hk'.not_ge (hk₁.trans ?_)
  have htk : x ^ b ^ k ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨pow_pos hx.1 _, ht.le⟩
  rw [trail_weighted hb hr hx]
  calc
    |P.eval₂ (aeval (x ^ b ^ k)).toRingHom (weighted b r (x ^ b ^ k))| * H ^ (d * b ^ k)
        ≤ C * (x ^ b ^ k) ^ (d ^ 2) * H ^ (d * b ^ k) :=
          mul_le_mul_of_nonneg_right (hC _ htk) (pow_nonneg hH₀.le _)
    _ = C * (x ^ d * H) ^ (d * b ^ k) := by
      rw [mul_pow, mul_assoc, ← pow_mul, ← pow_mul]
      congr 3
      ring

/-- A polynomial difference telescopes to the value of `q - C (q.coeff 0)`. -/
theorem weighted_of_coboundary (hb : 2 ≤ b) (he : r = q - q.comp (X ^ b))
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    weighted b r x = aeval x q - aeval (0 : ℝ) q := by
  have hr : r.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, he, eval_sub, eval_comp, eval_pow, eval_X,
      zero_pow (by omega : b ≠ 0), sub_self]
  have hnorm : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx.1.le]; exact hx.2
  have hs := (hasSum_weighted hb hr hnorm).tendsto_sum_nat
  have heq (k : ℕ) : ∑ j ∈ Finset.range k, aeval (x ^ b ^ j) r =
      aeval x q - aeval (x ^ b ^ k) q := by
    have hh := trail_coboundary he x 0 k
    simp only [trail, zero_sub] at hh
    linarith
  simp_rw [heq] at hs
  exact tendsto_nhds_unique hs
    (tendsto_const_nhds.sub (q.continuousAt_aeval.tendsto.comp (tendsto_powerOrbit hx hb)))

/-- At a nonzero algebraic argument in the open unit interval, the series has algebraic
value exactly when its summand is a polynomial difference for the power map. -/
theorem isAlgebraic_weighted_iff (hb : 2 ≤ b) (hr : r.coeff 0 = 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hxa : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (weighted b r x) ↔ ∃ q : ℚ[X], r = q - q.comp (X ^ b) := by
  constructor
  · intro hy
    obtain ⟨P, hP, htail⟩ := exists_zeroTail_of_weighted hb hr hx hxa hy
    exact htail.coboundary hb hx hP
  rintro ⟨q, hq⟩
  rw [weighted_of_coboundary hb hq hx]
  apply IsAlgebraic.sub
  · by_contra h
    exact (transcendental_aeval_iff.mp h).1 hxa
  · rw [← coeff_zero_eq_aeval_zero']
    exact isAlgebraic_algebraMap _

end TDCSG.Continuation.Mahler

namespace TDCSG.Continuation.PrincipalFloor

open Mahler Polynomial

/-- The dyadic series at an algebraic weight in the open unit interval is transcendental. -/
theorem transcendental_dyadic {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (ha : IsAlgebraic ℚ x) :
    Transcendental ℚ (dyadic x) := by
  intro hy
  have he : weighted 2 X x = dyadic x := (hasSum_weighted (by decide) (coeff_X_zero)
    (by rw [Real.norm_of_nonneg hx.1.le]; exact hx.2)).unique
      ((hasSum_dyadic hx).congr_fun fun j ↦ aeval_X (x ^ 2 ^ j))
  obtain ⟨P, hP, htail⟩ := exists_zeroTail_of_weighted (by decide)
    coeff_X_zero hx ha (he.symm ▸ hy)
  exact no_zeroTail_X (by decide) hx ⟨P, hP, htail⟩

/-- The sharp infimum for principal ties is transcendental. -/
theorem transcendental_threshold : Transcendental ℚ threshold :=
  transcendental_of_mahler fun _ hx ha ↦ transcendental_dyadic hx ha

end TDCSG.Continuation.PrincipalFloor
