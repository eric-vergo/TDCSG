/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Family.FrameChain
public import TDCSG.CriticalRadius.FrameChord
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.Family.FrameLineChord

/-!
# Chords from reflected frame endpoints

A frame that reaches near the reflection of an infinite seed produces short shifts
in two reflected directions. The sums or differences contain a collinear pair of
irrational ratio. Placing the new seed at a midpoint splits the displacement between
the original shifts and the reflected ones.
-/

@[expose] public section

open Complex Metric Set TDCSG.CriticalRadius
open scoped ComplexConjugate

namespace TDCSG.Family

variable {n : ℕ} {R r : ℝ} {x y α σ : ℂ}

private theorem norm_eq_one_of_eq_one_or_eq_neg_one (hσ : σ = 1 ∨ σ = -1) : ‖σ‖ = 1 := by
  rcases hσ with rfl | rfl <;> simp

private theorem reachableFrame_conj_mul (hn : n ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    {f : ℂ × ℂ} (hf : ReachableFrame n R x f) :
    ReachableFrame n R (σ * conj x) (conj f.1, σ * conj f.2) := by
  let a := Letter.factor n .a
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have ha : a ^ k = conj a := by
    rw [← inv_eq_conj (Letter.norm_factor n .a)]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, ← hk]
    exact exp_rotationAngle_pow_self hn
  have hnorm := norm_eq_one_of_eq_one_or_eq_neg_one hσ
  induction hf with
  | one => simpa using (ReachableFrame.one (n := n) (r := R) (p := σ * conj x))
  | @step u b c _ hc hmem ih =>
    have hc' : σ * conj c ∈ ({leftCenter, rightCenter} : Set ℂ) := by
      rcases hc with rfl | rfl <;> rcases hσ with rfl | rfl <;>
        norm_num [leftCenter, rightCenter]
    have hmem' : conj u * (σ * conj x) + σ * conj b ∈ closedBall (σ * conj c) R := by
      rw [mem_closedBall, dist_eq_norm,
        show conj u * (σ * conj x) + σ * conj b - σ * conj c =
            σ * conj (u * x + b - c) by
          simp only [map_sub, map_add, map_mul]
          ring,
        norm_mul, hnorm, one_mul, norm_conj, ← dist_eq_norm]
      exact mem_closedBall.1 hmem
    have hg := reachableFrame_rotation_pow (n := n) hc' hmem' k
    change ReachableFrame n R _ (a ^ k, σ * conj c - a ^ k * (σ * conj c)) at hg
    rw [ha] at hg
    convert ih.comp hg using 1
    apply Prod.ext
    · exact map_mul _ _ _
    · simp only [map_add, map_mul, map_sub]
      ring

private theorem frameShift_conj_mul (hn : n ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    {d : ℂ} (hd : FrameShift n R x d) : FrameShift n R (σ * conj x) (σ * conj d) := by
  obtain ⟨u, b, hf, hg⟩ := hd
  refine ⟨conj u, σ * conj b, reachableFrame_conj_mul hn hσ hf, ?_⟩
  convert reachableFrame_conj_mul hn hσ hg using 1
  apply Prod.ext
  · rfl
  · simp only [map_add, map_mul]
    ring

private theorem hasChords_of_reflected_frameShifts {t : ℝ} {p K : ℂ}
    (hn : n ≠ 0) (ht : t < r) (hK : ‖K‖ = 1)
    (hshort : ∀ ε > 0, ∃ d, FrameShift n t p d ∧ FrameShift n t p (K * conj d) ∧
      d ≠ 0 ∧ ‖d‖ < ε) : HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  let T (z : ℂ) := K * conj z
  have hK₀ : K ≠ 0 := norm_ne_zero_iff.1 (hK.trans_ne one_ne_zero)
  have hT (z : ℂ) : T (T z) = z := by
    simp only [T, map_mul, conj_conj, ← mul_assoc, ← inv_eq_conj hK,
      mul_inv_cancel₀ hK₀, one_mul]
  have hTnorm (z : ℂ) : ‖T z‖ = ‖z‖ := by simp only [T, norm_mul, hK, one_mul, norm_conj]
  have hex : ∃ τ : ℂ, (τ = 1 ∨ τ = -1) ∧
      ∀ ε > 0, ∃ d, FrameShift n t p d ∧ FrameShift n t p (T d) ∧
        ‖d‖ < ε ∧ d + τ * T d ≠ 0 := by
    by_cases hplus : ∀ ε > 0, ∃ d, FrameShift n t p d ∧ FrameShift n t p (T d) ∧
        ‖d‖ < ε ∧ d + T d ≠ 0
    · refine ⟨1, .inl rfl, fun ε hε ↦ ?_⟩
      simpa only [one_mul] using hplus ε hε
    · push Not at hplus
      obtain ⟨η, hη, hzero⟩ := hplus
      refine ⟨-1, .inr rfl, fun ε hε ↦ ?_⟩
      obtain ⟨d, h₁, h₂, hd₀, hd⟩ := hshort (min ε η) (lt_min hε hη)
      have hdη := hd.trans_le (min_le_right ε η)
      refine ⟨d, h₁, h₂, hd.trans_le (min_le_left ε η), fun hneg ↦ hd₀ ?_⟩
      linear_combination (1 / 2 : ℂ) * hzero d h₁ h₂ hdη + (1 / 2 : ℂ) * hneg
  obtain ⟨τ, hτ, hsmall⟩ := hex
  let S (z : ℂ) := z + τ * T z
  have hτnorm := norm_eq_one_of_eq_one_or_eq_neg_one hτ
  have hSnorm (z : ℂ) : ‖S z‖ ≤ 2 * ‖z‖ := by
    simpa only [S, norm_mul, hτnorm, one_mul, hTnorm, two_mul] using norm_add_le z (τ * T z)
  have hST (z : ℂ) : T (S z) = τ * S z := by
    have hτconj : conj τ = τ := by rcases hτ with rfl | rfl <;> simp
    have hτsq : τ * τ = 1 := by rcases hτ with rfl | rfl <;> simp
    change K * conj (z + τ * T z) = τ * (z + τ * T z)
    simp only [map_add, map_mul, hτconj, mul_add, mul_left_comm K τ,
      show K * conj (T z) = z from hT z, ← mul_assoc τ τ, hτsq, one_mul]
    exact add_comm _ _
  have hSIntegral {z : ℂ} (h₁ : FrameShift n t p z) (h₂ : FrameShift n t p (T z)) :
      IsIntegral ℤ (S z) := by
    rcases hτ with he | he
    · simpa only [S, he, one_mul] using (h₁.isIntegral hn).add (h₂.isIntegral hn)
    · simpa only [S, he, neg_one_mul] using (h₁.isIntegral hn).add (h₂.isIntegral hn).neg
  let η := (r - t) / 16
  have hη : 0 < η := by
    dsimp only [η]
    positivity
  obtain ⟨d, hd, hTd, hdη, hd₀⟩ := hsmall η hη
  obtain ⟨δ, hδ, hratio⟩ := exists_irrational_smul_of_small_integral (hSIntegral hd hTd) hd₀
  obtain ⟨e, he, hTe, he', he₀⟩ := hsmall (min η (δ / 2)) (lt_min hη (half_pos hδ))
  have hcollinear : determinant (S d) (S e) = 0 := by
    have hmul : S d * conj (S e) = S e * conj (S d) := by
      apply mul_left_cancel₀ hK₀
      calc
        K * (S d * conj (S e)) = S d * T (S e) := by dsimp only [T]; ring
        _ = S e * T (S d) := by
          rw [hST e, hST d]
          ring
        _ = K * (S e * conj (S d)) := by dsimp only [T]; ring
    have him := congrArg Complex.im hmul
    simp only [mul_im, conj_im, conj_re] at him
    unfold determinant
    linear_combination -him
  obtain ⟨c, hc, hce⟩ :=
    hratio (S e) (hSIntegral he hTe) he₀
      ((hSnorm e).trans_lt (by linarith [he'.trans_le (min_le_right η (δ / 2))])) hcollinear
  let v : Fin 4 → ℂ := ![d, T d, e, T e]
  have hv (i : Fin 4) : FrameShift n t p (v i) := by
    fin_cases i <;> first | exact hd | exact hTd | exact he | exact hTe
  have hvη (i : Fin 4) : ‖v i‖ < η := by
    have heη := he'.trans_le (min_le_left η (δ / 2))
    fin_cases i
    · exact hdη
    · change ‖T d‖ < η
      rwa [hTnorm]
    · exact heη
    · change ‖T e‖ < η
      rwa [hTnorm]
  let G := AddSubgroup.closure (range v)
  have hG {z : ℂ} (hz : z ∈ G) (hTz : T z ∈ G) : S z ∈ G := by
    rcases hτ with he | he
    · simpa only [S, he, one_mul] using G.add_mem hz hTz
    · simpa only [S, he, neg_one_mul] using G.add_mem hz (G.neg_mem hTz)
  have hdG : S d ∈ G := hG (AddSubgroup.subset_closure ⟨0, rfl⟩)
    (AddSubgroup.subset_closure ⟨1, rfl⟩)
  have heG : c • S d ∈ G := hce ▸ hG (AddSubgroup.subset_closure ⟨2, rfl⟩)
    (AddSubgroup.subset_closure ⟨3, rfl⟩)
  exact ⟨hasAlgebraicChord_of_small_frameShifts hn ht hv hvη hd₀ hc hdG heG,
    exists_hasSplitChord_of_small_frameShifts ht hv hvη hd₀ hc hdG heG⟩

/-- A reachable endpoint less than twice the radius increase from a reflected infinite
seed yields an algebraic chord and a split chord with one word per translation. -/
theorem hasAlgebraicChord_and_hasSplitChord_of_dist_reflect_lt (hx : (orbit n n R R x).Infinite)
    (hσ : σ = 1 ∨ σ = -1) (hy : y ∈ frameEndpoints n R x α)
    (hd : dist y (σ * conj x) < 2 * (r - R)) :
    HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hx⟩
  have hf := (mem_frameEndpoints_iff_reachableFrame hn).mp hy
  have ha : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one (hf.pow_fst_eq_one hn) hn
  have ha₀ : α ≠ 0 := norm_ne_zero_iff.1 (ha.trans_ne one_ne_zero)
  let z := σ * conj x
  let d := α⁻¹ * (z - y) / 2
  let p := x + d
  obtain ⟨t, hRt, htr⟩ := exists_between (show R + dist y z / 2 < r by linarith)
  have hmargin : dist y z / 2 ≤ t - R := by linarith
  have hp : dist p x ≤ t - R := by
    rw [dist_eq_norm, show p - x = α⁻¹ * (z - y) / 2 by simp only [p, d, add_sub_cancel_left],
      norm_div, norm_mul, norm_inv, ha, inv_one, one_mul, Complex.norm_ofNat, ← dist_eq_norm,
      dist_comm z y]
    exact hmargin
  have heval : α * p + (y - α * x) = y + (z - y) / 2 := by
    dsimp only [p, d]
    rw [mul_add, ← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ ha₀, one_mul]
    ring
  have hp' : dist (α * p + (y - α * x)) z ≤ t - R := by
    rw [heval, dist_eq_norm, show y + (z - y) / 2 - z = (y - z) / 2 by ring,
      norm_div, Complex.norm_ofNat, ← dist_eq_norm]
    exact hmargin
  let K := α⁻¹ * σ
  have hK : ‖K‖ = 1 := by
    dsimp only [K]
    rw [norm_mul, norm_inv, ha, inv_one, one_mul, norm_eq_one_of_eq_one_or_eq_neg_one hσ]
  refine hasChords_of_reflected_frameShifts (p := p) hn htr hK fun ε hε ↦ ?_
  obtain ⟨u, hu, hu₀, huε⟩ := exists_nonzero_frameShift_norm_lt hn hx hε
  have h₁ := hu.prepend hn (ReachableFrame.one (n := n) (p := p))
    (by simpa only [Prod.fst, Prod.snd, one_mul, add_zero] using hp)
  have h₂ := (frameShift_conj_mul hn hσ hu).prepend hn (hf.of_dist_le hp) hp'
  refine ⟨u, by simpa only [Prod.fst, div_one] using h₁, ?_, hu₀, huε⟩
  simpa only [K, Prod.fst, div_eq_mul_inv, mul_comm α⁻¹, mul_assoc] using h₂

/-- A prescribed frame factor with endpoints accumulating at a reflection of an infinite
seed yields both kinds of chords at every larger radius. -/
theorem hasAlgebraicChord_and_hasSplitChord_of_reflect_mem_closure_frameEndpoints
    (hx : (orbit n n R R x).Infinite) (hσ : σ = 1 ∨ σ = -1)
    (h : σ * conj x ∈ closure (frameEndpoints n R x α)) (hr : R < r) :
    HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 h (2 * (r - R)) (by positivity)
  exact hasAlgebraicChord_and_hasSplitChord_of_dist_reflect_lt hx hσ hy (by rwa [dist_comm])

/-- An infinite seed on the real or imaginary axis yields both kinds of chords at every
larger radius. -/
theorem hasAlgebraicChord_and_hasSplitChord_of_re_eq_zero_or_im_eq_zero
    (hx : (orbit n n R R x).Infinite) (haxis : x.re = 0 ∨ x.im = 0) (hr : R < r) :
    HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  have hd : (0 : ℝ) < 2 * (r - R) := by positivity
  rcases haxis with hre | him
  · have he : (-1 : ℂ) * conj x = x := by
      apply Complex.ext <;> simp [hre]
    exact hasAlgebraicChord_and_hasSplitChord_of_dist_reflect_lt hx (.inr rfl)
      (mem_frameEndpoints_self n R x) (by simpa only [he, dist_self] using hd)
  · have he : (1 : ℂ) * conj x = x := by
      apply Complex.ext <;> simp [him]
    exact hasAlgebraicChord_and_hasSplitChord_of_dist_reflect_lt hx (.inl rfl)
      (mem_frameEndpoints_self n R x) (by simpa only [he, dist_self] using hd)

/-- An infinite orbit of zero yields both kinds of chords at every larger radius. -/
theorem hasAlgebraicChord_and_hasSplitChord_of_infinite_orbit_zero
    (hx : (orbit n n R R 0).Infinite) (hr : R < r) :
    HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  exact hasAlgebraicChord_and_hasSplitChord_of_re_eq_zero_or_im_eq_zero hx (by simp) hr

/-- A chain to a reflected seed yields both kinds of chords once the radius increase
covers its jump bound. -/
theorem FrameChain.hasAlgebraicChord_and_hasSplitChord_of_reflect {δ : ℝ}
    (h : FrameChain n R δ x (σ * conj x) α) (hσ : σ = 1 ∨ σ = -1)
    (hδ : 0 < δ) (hr : R + δ ≤ r) :
    HasAlgebraicChord n r ∧ ∃ ε > 0, HasSplitChord n r 1 ε := by
  by_cases hb : ∀ z, (orbit n n R R z).Infinite → HasSmallFrameBasis n R z
  · obtain ⟨η, hη, h'⟩ := h.exists_lt hδ
    obtain ⟨t, ht, htr⟩ := exists_between (show R + η < r by linarith [hη.2])
    have hRt : R ≤ t := by linarith [hη.1]
    exact hasAlgebraicChord_and_hasSplitChord_of_reflect_mem_closure_frameEndpoints
      (h.infinite_left.mono (orbit_mono n n hRt hRt x)) hσ
      (h'.mem_closure_frameEndpoints hb hη.1 ht) htr
  · push Not at hb
    obtain ⟨z, hz, hzb⟩ := hb
    exact hasAlgebraicChord_and_hasSplitChord_of_not_hasSmallFrameBasis hz hzb (by linarith)

end TDCSG.Family

end
