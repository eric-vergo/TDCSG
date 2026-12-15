/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.MarkerTiltBasic
import Mathlib.Tactic

/-! # Improved ten-column encoding with a marker guess -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace TDCSG.Physics.MarkerTilt

open MarkerRate PairedLoss PairedLoss.Examples LossCirculation

/-- Entanglement fidelity multiplied by 100 for the two adjustable modes,
as a function of the error probability of the marker guess. -/
def rating (q u v b c : ℝ) : ℝ :=
  (8 * Real.sqrt (1 / 2) + b + u) ^ 2 +
    (1 - q) * (8 * Real.sqrt (1 / 2) + c + v) ^ 2 +
    q * (8 * Real.sqrt (1 / 2) + c - v) ^ 2

/-- Entanglement infidelity attained by varying the antisymmetric mode alone. -/
def loss (q : ℝ) : ℝ := 9 / 50 * (1 - Real.sqrt ((1 + (1 - 2 * q) ^ 2) / 2))

/-- Amplitude on erased sector zero for the optimized antisymmetric mode. -/
def preferred (q : ℝ) : ℝ := 1 / Real.sqrt (1 + (1 - 2 * q) ^ 2)

theorem preferred_pos (q : ℝ) : 0 < preferred q := by
  unfold preferred
  positivity

theorem preferred_normalized (q : ℝ) : preferred q ^ 2 + ((1 - 2 * q) * preferred q) ^ 2 = 1 := by
  rw [preferred, mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
    ← mul_div_assoc, mul_one, ← add_div, div_self (by positivity)]

theorem loss_lt (q : ℝ) (hq : 0 < q) : loss q < 9 / 50 * q := by
  have h : 1 - q < Real.sqrt ((1 + (1 - 2 * q) ^ 2) / 2) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith only [sq_pos_of_pos hq]
  unfold loss
  linarith only [h]

private theorem rating_preferred (q : ℝ) :
    rating q (preferred q) ((1 - 2 * q) * preferred q) (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) =
      82 + 18 * Real.sqrt ((1 + (1 - 2 * q) ^ 2) / 2) := by
  let t := 1 - 2 * q
  let d := Real.sqrt (1 / 2)
  let L := Real.sqrt (1 + t ^ 2)
  let u := preferred q
  let v := t * u
  have hL : 0 < L := by unfold L; positivity
  have hL' : L ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hd : d ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hu : u ^ 2 + v ^ 2 = 1 := preferred_normalized q
  have h : u + t * v = L := by
    calc
      _ = (1 + t ^ 2) * (1 / L) := by change u + t * (t * u) = (1 + t ^ 2) * u; ring
      _ = L := by rw [← hL', div_eq_mul_inv, one_mul, pow_two, mul_assoc,
        mul_inv_cancel₀ hL.ne', mul_one]
  have hr : d * L = Real.sqrt ((1 + t ^ 2) / 2) := by
    dsimp only [L, d]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    ring
  change rating q u v d d = 82 + 18 * Real.sqrt ((1 + t ^ 2) / 2)
  rw [← hr, ← h]
  unfold rating
  change (8 * d + d + u) ^ 2 + (1 - q) * (8 * d + d + v) ^ 2 +
    q * (8 * d + d - v) ^ 2 = 82 + 18 * (d * (u + (1 - 2 * q) * v))
  linarith only [hu, hd]

/-- With the antisymmetric amplitudes fixed at their one-mode optimum ratio,
normalizing the two coefficients of the symmetric mode strictly improves the score. -/
theorem symmetric_gain (q u : ℝ) (hu : 0 < u) (hq : 0 < q) (hq' : q < 1) :
    let v := (1 - 2 * q) * u
    ∃ b c : ℝ, b ^ 2 + c ^ 2 = 1 ∧
      rating q u v (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) < rating q u v b c := by
  intro v
  let d := Real.sqrt (1 / 2)
  let A := 8 * d + u
  let B := 8 * d + (1 - 2 * q) * v
  have hBA : B < A := by
    dsimp only [A, B, v]
    have h := mul_pos (mul_pos hq (sub_pos.mpr hq')) hu
    linarith only [h]
  let L := Real.sqrt (A ^ 2 + B ^ 2)
  have hA : 0 < A := by unfold A d; positivity
  have hL : 0 < L := by unfold L; positivity
  have hL' : L ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  have hd : d ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hunit : (A / L) ^ 2 + (B / L) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hL', div_self (by positivity)]
  have hlt : d * (A + B) < L := by
    unfold L
    apply Real.lt_sqrt_of_sq_lt
    rw [mul_pow, hd]
    nlinarith only [sq_pos_of_neg (sub_neg.mpr hBA)]
  have he : A * (A / L) + B * (B / L) = L := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← sq, ← sq, ← hL', sq,
      mul_div_cancel_right₀ _ hL.ne']
  refine ⟨A / L, B / L, hunit, ?_⟩
  change rating q u v d d < _
  unfold rating
  have hgain := hlt.trans_eq he.symm
  generalize A / L = b, B / L = c at hgain hunit ⊢
  dsimp only [A, B] at hgain
  linarith only [hgain, hunit, hd]

variable {Z S : Type*} [Fintype Z] [DecidableEq Z] [Fintype S]

/-- The total probability of a wrong route guess under the route and marker experiment. -/
def guessError (a : Bool → ℂ) (z : Bool → Z → ℂ) (w : S → Z → ℂ) (g : S → Bool) : ℝ :=
  ∑ r, ‖a r‖ ^ 2 * miss w g z r

private theorem correct_score (r g : Bool) (u v b c : ℝ) :
    (∑ e, ∑ d, ‖(correct g d * (lossBranch (lost r) (kept r) e * both u v b c)).trace‖ ^ 2) =
      (8 * Real.sqrt (1 / 2) + b + u) ^ 2 +
        (if r = g then (8 * Real.sqrt (1 / 2) + c + v) ^ 2
          else (8 * Real.sqrt (1 / 2) + c - v) ^ 2) := by
  have h (e : Bool) :
      (∑ d, ‖(correct g d * (lossBranch (lost r) (kept r) e * both u v b c)).trace‖ ^ 2) =
        ‖(shift ((r != g) && e) * (if e then weights v c else weights u b)).trace‖ ^ 2 := by
    rw [Finset.sum_eq_single (Sum.inl e)]
    · rw [correct_both, ite_eq_left rfl]
    · intro d _ hd
      simp [correct_both, hd]
    · simp
  simp only [h, Fintype.sum_bool, eq_self, Bool.false_eq_true, ite_true, ite_false,
    trace_shift_weights, Complex.norm_real]
  cases r <;> cases g <;> simp [sub_eq_add_neg] <;> ring

private theorem route_score {w : S → Z → ℂ} (hw : Frame w) (g : S → Bool)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1) (r : Bool) (u v b c : ℝ) :
    (∑ e, ∑ d, ‖(blocks (guessDecoder w g) (z r)
      (lossBranch (lost r) (kept r) e * both u v b c) d).trace‖ ^ 2) =
        rating (miss w g z r) u v b c := by
  have he (e : Bool) (s : S) (i : Bool ⊕ Fin 27) :
      ‖(blocks (guessDecoder w g) (z r) (lossBranch (lost r) (kept r) e * both u v b c)
        (s, i)).trace‖ ^ 2 = prob (w s) (z r) *
        ‖(correct (g s) i * (lossBranch (lost r) (kept r) e * both u v b c)).trace‖ ^ 2 := by
    simp only [blocks, guessDecoder, prob, Matrix.mul_assoc (correct _ _) (tag _ _)ᴴ,
      tag_gram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul,
      smul_eq_mul, norm_mul, mul_pow]
  let A := (8 * Real.sqrt (1 / 2) + b + u) ^ 2
  let B := (8 * Real.sqrt (1 / 2) + c + v) ^ 2
  let C := (8 * Real.sqrt (1 / 2) + c - v) ^ 2
  simp only [Fintype.sum_prod_type, he, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s, ((A + B) * prob (w s) (z r) + (C - B) *
        (if r = g s then 0 else prob (w s) (z r))) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.mul_sum, correct_score]
      change prob (w s) (z r) * (A + (if r = g s then B else C)) = _
      split <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw.total (z r) (hz r)]
      change (A + B) * 1 + (C - B) * miss w g z r = _
      unfold rating
      change (A + B) * 1 + (C - B) * miss w g z r =
        A + (1 - miss w g z r) * B + miss w g z r * C
      ring

/-- Exact score on the reflected channel with both amplitudes adjustable
in each erased sector and with the same marker-first decoder. -/
theorem both_infidelity {w : S → Z → ℂ} (hw : Frame w) (g : S → Bool)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1) (u v b c : ℝ) :
    infidelity lost kept a z (both u v b c) (guessDecoder w g) =
      1 - rating (guessError a z w g) u v b c / 100 := by
  simp only [infidelity, route_score hw g z hz, Fintype.card_fin, Nat.cast_ofNat,
    rating, guessError, Fintype.sum_bool]
  linear_combination -(1 / 100) *
    ((8 * Real.sqrt (1 / 2) + b + u) ^ 2 + (8 * Real.sqrt (1 / 2) + c + v) ^ 2) * prob_sum a ha

/-- Any marker test with error `q` attains `loss q` using the same decoder and
tilting the antisymmetric amplitudes to the ratio `1 : (1 - 2 * q)`. -/
theorem singleMode_infidelity {w : S → Z → ℂ} (hw : Frame w) (g : S → Bool)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1) :
    let q := guessError a z w g
    infidelity lost kept a z (singleMode (preferred q) ((1 - 2 * q) * preferred q))
      (guessDecoder w g) = loss q := by
  dsimp only [singleMode]
  rw [both_infidelity hw g a ha z hz, rating_preferred, loss]
  ring

/-- For a marker test with error strictly between zero and one, adjusting both
modes gives strictly lower infidelity than the optimized antisymmetric mode alone. -/
theorem both_improve {w : S → Z → ℂ} (hw : Frame w) (g : S → Bool)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1) :
    let q := guessError a z w g
    0 < q → q < 1 →
    ∃ b c : ℝ, (both (preferred q) ((1 - 2 * q) * preferred q) b c)ᴴ *
        both (preferred q) ((1 - 2 * q) * preferred q) b c = 1 ∧
      infidelity lost kept a z (both (preferred q) ((1 - 2 * q) * preferred q) b c)
        (guessDecoder w g) < loss q := by
  intro q hq hq'
  obtain ⟨b, c, hbc, hgain⟩ := symmetric_gain q (preferred q) (preferred_pos q) hq hq'
  have he := singleMode_infidelity hw g a ha z hz
  change infidelity lost kept a z (both (preferred q) ((1 - 2 * q) * preferred q)
    (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2))) (guessDecoder w g) = loss q at he
  refine ⟨b, c, both_isometry (preferred_normalized q) hbc, ?_⟩
  rw [both_infidelity hw g a ha z hz] at he ⊢
  linarith only [he, hgain]

/-- The same marker test and conditional decoder perform strictly better after
tilting the encoder whenever the guess can be wrong. -/
theorem singleMode_improves {w : S → Z → ℂ} (hw : Frame w) (g : S → Bool)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1) :
    let q := guessError a z w g
    0 < q →
      infidelity lost kept a z (singleMode (preferred q) ((1 - 2 * q) * preferred q))
        (guessDecoder w g) < infidelity lost kept a z encoder (guessDecoder w g) := by
  intro q hq
  rw [singleMode_infidelity hw g a ha z hz, guess_infidelity hw g a ha z hz]
  exact loss_lt q hq

private theorem rating_le_preferred (q : ℝ) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    rating q u v (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) ≤
      82 + 18 * Real.sqrt ((1 + (1 - 2 * q) ^ 2) / 2) := by
  let t := 1 - 2 * q
  let d := Real.sqrt (1 / 2)
  have hd : d ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h := congrArg (fun x : ℝ ↦ (1 + t ^ 2) * x) huv
  have hbound : u + t * v ≤ Real.sqrt (1 + t ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith only [h, sq_nonneg (t * u - v)])
  have hr : d * Real.sqrt (1 + t ^ 2) = Real.sqrt ((1 + t ^ 2) / 2) := by
    unfold d
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    ring
  have hscore : rating q u v d d = 82 + 18 * (d * (u + t * v)) := by
    unfold rating t
    change (8 * d + d + u) ^ 2 + (1 - q) * (8 * d + d + v) ^ 2 +
      q * (8 * d + d - v) ^ 2 = 82 + 18 * (d * (u + (1 - 2 * q) * v))
    linarith only [huv, hd]
  rw [← hr, hscore]
  have hmul := mul_le_mul_of_nonneg_left hbound (show 0 ≤ d from Real.sqrt_nonneg _)
  linarith only [hmul]

/-- The attained error is least within the normalized one-mode family for this
fixed marker test and conditional decoder. -/
theorem singleMode_optimal {w : S → Z → ℂ} (hw : Frame w) (g : S → Bool)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1) :
    IsLeast {e | ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧
      e = infidelity lost kept a z (singleMode u v) (guessDecoder w g)}
      (loss (guessError a z w g)) := by
  let q := guessError a z w g
  refine ⟨⟨preferred q, (1 - 2 * q) * preferred q, preferred_normalized q,
    (singleMode_infidelity hw g a ha z hz).symm⟩, ?_⟩
  rintro _ ⟨u, v, huv, rfl⟩
  have h := rating_le_preferred q huv
  rw [singleMode, both_infidelity hw g a ha z hz, loss]
  linarith only [h]

universe u

/-- The single-mode construction is among the admissible isometric codes with
complete finite decoders on the full receiver register. -/
theorem loss_mem {Y T : Type u} [Fintype Y] [DecidableEq Y] [Fintype T]
    {w : T → Y → ℂ} (hw : Frame w) (g : T → Bool)
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Y → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1) :
    loss (guessError a z w g) ∈ errors a z := by
  let q := guessError a z w g
  exact ⟨_, singleMode_isometry (preferred_normalized q), _, inferInstance, _,
    guess_complete hw g, (singleMode_infidelity hw g a ha z hz).symm⟩

/-- The ray test of the more probable marker gives an attained upper bound
that improves the earlier encoder at every positive `pMin a * overlap z ^ 2`. -/
theorem upper_mem (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1) :
    loss (pMin a * overlap z ^ 2) ∈ errors a z := by
  obtain ⟨t, ht⟩ : ∃ t : Bool, ‖a (!t)‖ ^ 2 = pMin a := by
    rcases le_total (‖a false‖ ^ 2) (‖a true‖ ^ 2) with h | h
    · exact ⟨true, (min_eq_left h).symm⟩
    · exact ⟨false, (min_eq_right h).symm⟩
  have hm := (miss_other (z t) t z).trans (cross_prob t z)
  have hh := miss_hit (z t) (hz t) t z hz
  rw [prob, hz, norm_one, one_pow, sub_self] at hh
  have he : guessError a z (ray (z t)) (guess t) = pMin a * overlap z ^ 2 := by
    rw [← ht, guessError]
    cases t <;> simp_all only [Fintype.sum_bool, Bool.not_true, Bool.not_false, mul_zero, add_zero,
      zero_add]
  rw [← he]
  exact loss_mem (ray_frame (z t) (hz t)) _ a ha z hz

end TDCSG.Physics.MarkerTilt
