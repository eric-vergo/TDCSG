/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.SturmianScaleTransfer
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.CriticalRadius.Attainment

/-!
# Dense slope classes from one rational pair

A unimodular row operation makes both displacements small and aims
their ratio into a prescribed interval. The slope may vary with scale.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.Sturmian.Scale

open Set Submodule QuarticTracks CubicRank

variable {a b ε u v : ℝ}

/-- An integer change of basis of determinant one with positive denominator. -/
def Unimodular (a b : ℝ) : Prop :=
  ∃ i j k l : ℤ, i * l - j * k = 1 ∧ 0 < k * a + l ∧ b * (k * a + l) = i * a + j

theorem Unimodular.irrational (h : Unimodular a b) (ha : Irrational a) : Irrational b := by
  obtain ⟨i, j, k, l, hd, -, he⟩ := h
  by_contra h
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational h
  have ht : ((q * k - i : ℚ) : ℝ) * a = ((j - q * l : ℚ) : ℝ) := by
    push_cast
    linear_combination he
  by_cases hc : q * k - i = 0
  · have hf : (j : ℚ) - q * l = 0 := by
      rw [hc, Rat.cast_zero, zero_mul] at ht
      exact Rat.cast_eq_zero.mp ht.symm
    have hd' : (i : ℚ) * l - j * k = 1 := by exact_mod_cast hd
    rw [← sub_eq_zero.mp hc, sub_eq_zero.mp hf] at hd'
    grind
  exact ha.ne_rat ((j - q * l) / (q * k - i))
    (by rw [Rat.cast_div, eq_div_iff (Rat.cast_ne_zero.mpr hc), mul_comm]; exact ht)

private theorem primitive (ha : Irrational a) (hε : 0 < ε) :
    ∃ k l : ℤ, IsCoprime k l ∧ 0 < k * a + l ∧ k * a + l < ε := by
  have hd : Dense (AddSubgroup.closure {a, 1} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using ha)
  obtain ⟨t, ht, ht₀, htε⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hε)
  obtain ⟨x, y, he⟩ := AddSubgroup.mem_closure_pair.mp ht
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at he
  have hg : 0 < x.gcd y := by
    by_contra! hc
    obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hc)
    simp only [Int.cast_zero, zero_mul, add_zero] at he
    exact ht₀.ne he
  obtain ⟨k, hk⟩ := Int.gcd_dvd_left x y
  obtain ⟨l, hl⟩ := Int.gcd_dvd_right x y
  have hg' : 0 < (x.gcd y : ℤ) := by exact_mod_cast hg
  have hc : IsCoprime k l := by
    refine ⟨x.gcdA y, x.gcdB y, mul_left_cancel₀ hg'.ne' ?_⟩
    calc
      _ = x * x.gcdA y + y * x.gcdB y := by
        linear_combination -(x.gcdA y) * hk - (x.gcdB y) * hl
      _ = _ := by rw [← Int.gcd_eq_gcd_ab, mul_one]
  have hm : (x.gcd y : ℝ) * (k * a + l) = t := by
    have hk' : (x : ℝ) = x.gcd y * (k : ℝ) := by exact_mod_cast hk
    have hl' : (y : ℝ) = x.gcd y * (l : ℝ) := by exact_mod_cast hl
    rw [← he, mul_add, ← mul_assoc, ← hk', ← hl']
  have hg₁ : (1 : ℝ) ≤ (x.gcd y : ℝ) := by exact_mod_cast hg
  have hpos := pos_of_mul_pos_right (hm.trans_gt ht₀) (by positivity)
  exact ⟨k, l, hc, hpos, (le_mul_of_one_le_left hpos.le hg₁).trans_lt (hm.trans_lt htε)⟩

private theorem reduced (ha : Irrational a) (hε : 0 < ε) :
    ∃ i j k l : ℤ, i * l - j * k = 1 ∧ 0 < k * a + l ∧ k * a + l < ε ∧
      0 ≤ i * a + j ∧ i * a + j < k * a + l := by
  obtain ⟨k, l, ⟨x, y, hx⟩, hp, hl⟩ := primitive ha hε
  let m := ⌊(y * a - x) / (k * a + l)⌋
  have hlow := (le_div_iff₀ hp).mp (Int.floor_le ((y * a - x) / (k * a + l)))
  have hhigh := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((y * a - x) / (k * a + l)))
  refine ⟨y - m * k, -x - m * l, k, l, ?_, hp, hl, ?_, ?_⟩
  · linear_combination hx
  · unfold m
    push_cast
    linarith
  · unfold m
    push_cast
    linarith

private theorem target (huv : u < v) :
    ∃ p c q d : ℤ, p * d - c * q = 1 ∧ 0 < (q : ℝ) ∧ 0 < (d : ℝ) ∧
      u * q < p ∧ (p : ℝ) < v * q ∧ u * d < c ∧ (c : ℝ) < v * d := by
  obtain ⟨t, hu, hv⟩ := exists_rat_btwn huv
  let p := t.num
  let q := (t.den : ℤ)
  have hq : 0 < (q : ℝ) := by unfold q; positivity
  have he : (t : ℝ) = p / (q : ℝ) := by simp [p, q, Rat.cast_def]
  rw [he] at hu hv
  have hp := (lt_div_iff₀ hq).mp hu
  have hp' := (div_lt_iff₀ hq).mp hv
  obtain ⟨d, c, h⟩ := t.isCoprime_num_den
  change d * p + c * q = 1 at h
  obtain ⟨m, hm⟩ := exists_int_gt
    (max (-(d : ℝ) / q) (max ((u * d + c) / (p - u * q)) ((-v * d - c) / (v * q - p))))
  obtain ⟨hd, hl, hr⟩ := show -(d : ℝ) / q < m ∧ (u * d + c) / (p - u * q) < m ∧
      (-v * d - c) / (v * q - p) < m by simpa only [max_lt_iff] using hm
  refine ⟨p, m * p - c, q, m * q + d, ?_, hq, ?_, hp, hp', ?_, ?_⟩
  · linear_combination h
  · push_cast
    linarith [(div_lt_iff₀ hq).mp hd]
  · push_cast
    linarith [(div_lt_iff₀ (sub_pos.mpr hp)).mp hl]
  · push_cast
    linarith [(div_lt_iff₀ (sub_pos.mpr hp')).mp hr]

/-- A unimodular change with arbitrarily small positive denominator,
aiming the transformed slope into any prescribed open interval. -/
theorem aim (ha : Irrational a) (huv : u < v) (hε : 0 < ε) :
    ∃ b ∈ Ioo u v, ∃ i j k l : ℤ, i * l - j * k = 1 ∧
      0 < k * a + l ∧ k * a + l < ε ∧ b * (k * a + l) = i * a + j := by
  obtain ⟨p, c, q, d, hd, hq, hd₀, hp, hp', hc, hc'⟩ := target huv
  obtain ⟨i, j, k, l, he, hβ, hl, hη, hη'⟩ :=
    reduced ha (div_pos hε (add_pos hq hd₀))
  let β := k * a + l
  let η := i * a + j
  have hden : 0 < q * η + d * β :=
    add_pos_of_nonneg_of_pos (mul_nonneg hq.le hη) (mul_pos hd₀ hβ)
  have hsmall : q * η + d * β < ε := by
    linarith only [(lt_div_iff₀ (add_pos hq hd₀)).mp hl, mul_lt_mul_of_pos_left hη' hq]
  let b := (p * η + c * β) / (q * η + d * β)
  have hb : b ∈ Ioo u v := by
    refine ⟨(lt_div_iff₀ hden).mpr ?_, (div_lt_iff₀ hden).mpr ?_⟩
    · linarith only [mul_le_mul_of_nonneg_right hp.le hη, mul_lt_mul_of_pos_right hc hβ]
    · linarith only [mul_le_mul_of_nonneg_right hp'.le hη, mul_lt_mul_of_pos_right hc' hβ]
  refine ⟨b, hb, p * i + c * k, p * j + c * l, q * i + d * k, q * j + d * l, ?_, ?_⟩
  · linear_combination (i * l - j * k) * hd + he
  push_cast
  rw [show (q * i + d * k : ℝ) * a + (q * j + d * l) = q * η + d * β by
      unfold η β; ring]
  refine ⟨hden, hsmall, ?_⟩
  unfold b
  rw [div_mul_cancel₀ _ hden.ne']
  unfold η β
  ring

private theorem integral {S : Set ℂ} {x : ℂ} (hx : x ∈ span ℚ S) :
    ∃ n : ℕ, 0 < n ∧ n • x ∈ span ℤ S := by
  induction hx using span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using (subset_span hx : x ∈ span ℤ S)⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi, hx⟩ := hx
    obtain ⟨j, hj, hy⟩ := hy
    refine ⟨i * j, Nat.mul_pos hi hj, ?_⟩
    rw [smul_add, mul_smul, smul_comm i j, mul_smul]
    exact add_mem (nsmul_mem hx _) (nsmul_mem hy _)
  | smul r x _ hx =>
    obtain ⟨i, hi, hx⟩ := hx
    refine ⟨r.den * i, Nat.mul_pos r.den_pos hi, ?_⟩
    rw [mul_smul, smul_comm i r, ← Nat.cast_smul_eq_nsmul ℚ r.den, smul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact (span ℤ S).smul_mem _ hx

/-- One rational pair suffices for arbitrarily short integral pairs when
the slope can change by a determinant-one matrix inside a prescribed interval. -/
theorem small_of_pair {S : Set ℂ} {x : ℂ} (ha : Irrational a) (huv : u < v)
    (hε : 0 < ε) (hx : x ∈ span ℚ S) (hx₀ : x ≠ 0) (hy : a • x ∈ span ℚ S) :
    ∃ b ∈ Ioo u v, Unimodular a b ∧ ∃ d ∈ span ℤ S, d ≠ 0 ∧ ‖d‖ < ε ∧ b • d ∈ span ℤ S := by
  obtain ⟨i, hi, hi'⟩ := integral hx
  obtain ⟨j, hj, hj'⟩ := integral hy
  let y := (i * j) • x
  have h₀ : y ≠ 0 := by
    rw [show y = _ from nsmul_eq_mul _ x]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) hx₀
  have h₁ : y ∈ span ℤ S := by
    unfold y
    rw [mul_comm, mul_smul]
    exact nsmul_mem hi' _
  have h₂ : a • y ∈ span ℤ S := by
    unfold y
    rw [smul_comm, mul_smul]
    exact nsmul_mem hj' _
  have lin (m n : ℤ) : ((m : ℝ) * a + n) • y ∈ span ℤ S := by
    rw [add_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact add_mem (smul_mem _ _ h₂) (smul_mem _ _ h₁)
  have hpos := norm_pos_iff.mpr h₀
  obtain ⟨b, hb, p, q, k, l, hd, hh, hl, he⟩ := aim ha huv (div_pos hε hpos)
  refine ⟨b, hb, ⟨p, q, k, l, hd, hh, he⟩, _, lin k l, smul_ne_zero hh.ne' h₀, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hh.le]
    exact (lt_div_iff₀ hpos).mp hl
  · rw [smul_smul, he]
    exact lin p q

variable {n : ℕ} {s : ℝ} {p : ℂ}

/-- At a hypothetical nonalgebraic sextic first radius, every enlargement
realizes a dense subset of each unimodular class, with arbitrarily small scale. -/
theorem dense_at_seed (hn : 3 ≤ n) (hd : n.totient = 6)
    (ht : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite)
    (ha : Irrational a) (haK : (a : ℂ) ∈ cyclotomicField n)
    (hs : criticalRadius n < s) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hε : 0 < ε) :
    ∃ b ∈ Ioo u v, Unimodular a b ∧ ∃ d : ℂ, d ≠ 0 ∧ ‖d‖ < ε ∧
      ∃ w : Bool → List Letter, (∀ t y, globalWord n (w t) y = y + (if t then b - 1 else b) • d) ∧
        selectedCost n w b p d ≤ s := by
  have hn₀ : n ≠ 0 := by omega
  let δ := (s - criticalRadius n) / 8
  have hδ : 0 < δ := by unfold δ; linarith
  let S := shifts n n (criticalRadius n) p δ
  have hK : Module.finrank ℚ (cyclotomicField n).toSubmodule = 6 :=
    (finrank_cyclotomicField_of_ne_zero hn₀).trans hd
  let : FiniteDimensional ℚ (cyclotomicField n).toSubmodule :=
    Module.finite_of_finrank_pos (by rw [hK]; decide)
  have hle : span ℚ S ≤ (cyclotomicField n).toSubmodule := by
    simpa only [Nat.lcm_self, S] using (shifts_le (m := n) (n := n) (r := criticalRadius n)
      (p := p) (δ := δ) (Nat.lcm_ne_zero hn₀ hn₀))
  let : FiniteDimensional ℚ (span ℚ S) := finiteDimensional_of_le hle
  obtain ⟨T, hT, hc, he, -⟩ := exists_finset_span_eq_linearIndepOn ℚ S
  have hc' : (T.card : ℝ) ≤ 6 := by
    exact_mod_cast (hc.trans_le ((Submodule.finrank_mono hle).trans_eq hK))
  have hsum : ∑ w ∈ T, ‖w‖ ≤ 6 * δ := by
    refine (T.sum_le_card_nsmul (fun w ↦ ‖w‖) δ (fun _ hw ↦ (hT hw).1)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc' hδ.le
  obtain ⟨x, hx, hx₀, hy⟩ := exists_pair_at_critical hn hd ht hp hδ ha haK
  obtain ⟨b, hb, hab, d, hd, h₀, hsmall, h'⟩ := small_of_pair (S := (T : Set ℂ))
    ha huv (lt_min hδ hε) (he.symm ▸ hx) hx₀ (he.symm ▸ hy)
  have hr : 1 ≤ criticalRadius n := one_le_criticalRadius ⟨_, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hsmall
  refine ⟨b, hb, hab, d, h₀, h₂, words_of_span hn₀ ⟨hu.trans_lt hb.1, hb.2.trans_le hv⟩
    hT hd h' ?_ (by linarith)⟩
  unfold δ at hsum h₁
  linarith

/-- Every strict enlargement admits one all-phase pair with slope in the
specified interval and slope class. No single slope is fixed as the radius varies. -/
theorem dense (hn : 3 ≤ n) (hd : n.totient = 6) (ht : ¬ IsAlgebraic ℚ (criticalRadius n))
    (ha : Irrational a) (haK : (a : ℂ) ∈ cyclotomicField n)
    (hs : criticalRadius n < s) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ b ∈ Ioo u v, Unimodular a b ∧ Irrational b ∧ Supports n b s := by
  obtain ⟨p, hp⟩ := exists_infinite_orbit_criticalRadius
    (by_contra fun h ↦ ht (isAlgebraic_criticalRadius_of_not_nonempty h))
  obtain ⟨b, hb, he, d, h, -, w, hw⟩ :=
    dense_at_seed hn hd ht hp ha haK hs hu huv hv one_pos
  exact ⟨b, hb, he, he.irrational ha, (supports_iff (by omega) (he.irrational ha)
    ⟨hu.trans_lt hb.1, hb.2.trans_le hv⟩).mpr ⟨d, h, w, p, hw⟩⟩

open Filter
open scoped Topology

private theorem same_floor_right (x t : ℝ) (i : ℕ) :
    ∀ᶠ b in 𝓝[>] t, ⌊x + i * b⌋ = ⌊x + i * t⌋ := by
  have hc : Continuous fun y : ℝ ↦ x + i * y := by fun_prop
  have hu : ∀ᶠ b in 𝓝 t, x + i * b < ↑⌊x + i * t⌋ + 1 :=
    hc.continuousAt.eventually (eventually_lt_nhds (Int.lt_floor_add_one _))
  filter_upwards [eventually_mem_nhdsWithin, hu.filter_mono nhdsWithin_le_nhds] with b hb h
  exact Int.floor_eq_iff.mpr ⟨(Int.floor_le _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_of_lt hb) (Nat.cast_nonneg i))), h⟩

/-- Any finite lower mechanical prefix, at its original phase and even
with an out-of-field target slope, occurs in an all-phase placement. -/
theorem prefix_realization (hn : 3 ≤ n) (hd : n.totient = 6)
    (ht : ¬ IsAlgebraic ℚ (criticalRadius n)) (ha : Irrational a)
    (haK : (a : ℂ) ∈ cyclotomicField n) (hs : criticalRadius n < s)
    {t : ℝ} (ht' : t ∈ Ico 0 1) (x : ℝ) (N : ℕ) :
    ∃ b ∈ Ioo t 1, Unimodular a b ∧ Irrational b ∧ Supports n b s ∧
      ∀ i < N, bit b x i = bit t x i := by
  have h : ∀ᶠ b in 𝓝[>] t, ∀ i ∈ Set.Iic N, ⌊x + i * b⌋ = ⌊x + i * t⌋ :=
    (Set.finite_Iic N).eventually_all.mpr fun i _ ↦ same_floor_right x t i
  obtain ⟨v, hv, he⟩ := (nhdsGT_basis t).eventually_iff.mp h
  obtain ⟨b, hb, hu, hi, hw⟩ := dense hn hd ht ha haK hs ht'.1
    (lt_min ht'.2 hv) (min_le_left _ _)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hb.2
  have hfloor := he (show b ∈ Ioo t v from ⟨hb.1, h₂⟩)
  refine ⟨b, ⟨hb.1, h₁⟩, hu, hi, hw, fun i hi ↦ ?_⟩
  rw [bit, bit, hfloor (i + 1) hi, hfloor i hi.le]

end TDCSG.CriticalRadius.Sturmian.Scale
