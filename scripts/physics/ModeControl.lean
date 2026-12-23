/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
import TDCSG.Physics.ModeControl
import Mathlib.Tactic

/-! # Endpoints, signs and a rational certificate for the two-mode minimum -/

set_option autoImplicit false

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix

namespace TDCSG.Physics.ModeControlCheck

open MarkerRate MarkerTilt MarkerOptimum ModeControl PairedLoss.Examples

/-- The deterministic tests agree in value and have opposite second
antisymmetric amplitudes. -/
theorem endpoints :
    let d := Real.sqrt (1 / 2)
    Best 0 d d d d ∧ Best 1 d (-d) d d ∧
      rating 0 d d d d = 100 ∧ rating 1 d (-d) d d = 100 := by
  intro d
  have hd : d ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hk : K - 1 ≤ 9 := by
    change 8 * d - 1 ≤ 9
    nlinarith only [hd]
  have hk' : K = 8 * d := rfl
  have hr : Real.sqrt (1 / 2) = d := rfl
  refine ⟨⟨?_, ?_, 9, 9, hk, hk, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, 9, 9, hk, hk, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩ <;> (try simp only [rating, hk', hr]) <;> linarith only [hd]

/-- Equal priors with coincident rays retain a strict second-mode tilt. -/
theorem midpoint :
    let L := Real.sqrt ((K + 1) ^ 2 + K ^ 2)
    Best (1 / 2) 1 0 ((K + 1) / L) (K / L) ∧
      rating (1 / 2) 1 0 ((K + 1) / L) (K / L) = (L + 1) ^ 2 := by
  intro L
  have hL : K + 1 ≤ L := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg K])
  have hk : 0 < K := by linarith only [two_lt_K]
  have hp : 0 < L := by linarith only [hk, hL]
  have he : L ^ 2 = (K + 1) ^ 2 + K ^ 2 := Real.sq_sqrt (by positivity)
  let b := (K + 1) / L
  let c := K / L
  have hb : L * b = K + 1 := mul_div_cancel₀ _ hp.ne'
  have hc : L * c = K := mul_div_cancel₀ _ hp.ne'
  have hbc : b ^ 2 + c ^ 2 = 1 := by
    unfold b c
    rw [div_pow, div_pow, ← add_div, ← he, div_self (by positivity)]
  have hm : K - 1 ≤ K + b := by linarith only [show 0 < b by unfold b; positivity]
  refine ⟨⟨by norm_num, hbc, K + b, L, hm, by linarith only [hL], by ring,
    by ring, hb, by simpa using hc⟩, ?_⟩
  have hd : (K + 1) * b + K * c = L := by
    rw [← hb, ← hc]
    linear_combination L * hbc
  change (K + b + 1) ^ 2 + (1 - 1 / 2) * (K + c + 0) ^ 2 +
      1 / 2 * (K + c - 0) ^ 2 = _
  linarith only [he, hd, hbc]

/-- Unit vectors from the rational circle parameters 349409313/10⁹ and 401059627/10⁹.
The residual and exact square of the trace constant suffice for the interval. -/
theorem certificate {u v b c : ℝ} (h : Best (1 / 10) u v b c) :
    0.016958223116560597 < 1 - rating (1 / 10) u v b c / 100 ∧
      1 - rating (1 / 10) u v b c / 100 < 0.016958223116560598 := by
  let x : ℝ := 877913131988868031 / 1122086868011131969
  let y : ℝ := 698818626000000000 / 1122086868011131969
  let s : ℝ := 839151175590620871 / 1160848824409379129
  let t : ℝ := 802119254000000000 / 1160848824409379129
  have hxy : x ^ 2 + y ^ 2 = 1 := by norm_num [x, y]
  have hst : s ^ 2 + t ^ 2 = 1 := by norm_num [s, t]
  have hk : K ^ 2 = 32 := by
    rw [K, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hl : 5.65685424949238019520675 < K := by nlinarith only [hk, two_lt_K]
  have hr : K < 5.65685424949238019520676 := by nlinarith only [hk]
  have hq : (1 / 10 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have he : (K + s - 8.154124416 * x) ^ 2 + ((1 - 2 * (1 / 10)) * (K + t) -
      8.154124416 * y) ^ 2 + (K + x - 8.907802368 * s) ^ 2 +
      (K + (1 - 2 * (1 / 10)) * y - 8.907802368 * t) ^ 2 < 3 / 10 ^ 17 := by
    unfold x y s t
    linarith only [hk, hl, hr]
  have hg := residual hq (show K - 1 ≤ 8.154124416 by linarith only [hr])
    (show K - 1 ≤ 8.907802368 by linarith only [hr]) hxy hst h.1 h.2.1
  have hm := h.maximal hq hxy hst
  have hf : 0.0169582231165605974 < 1 - rating (1 / 10) x y s t / 100 ∧
      1 - rating (1 / 10) x y s t / 100 < 0.0169582231165605975 := by
    simp only [rating, show 8 * Real.sqrt (1 / 2) = K from rfl, x, y, s, t]
    constructor <;> linarith only [hk, hl, hr]
  have hw : (3 : ℝ) ≤ K - 2 := by linarith only [hl]
  have hh := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hm)
  constructor
  · linarith only [hh, hg.trans_lt he, hf.1]
  · linarith only [hm, hf.2]

def fair (r : Bool) : ℂ := if r then Complex.I * amplitude else amplitude

theorem fair_unit : ∑ r, fair r * conj (fair r) = 1 := by
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_num [fair]
  rw [← Complex.ofReal_pow, amplitude_sq]
  norm_num

def marker (r i : Bool) : ℂ :=
  if r then (if i then 4 / 5 else 3 * Complex.I / 5) else if i then 0 else 1

theorem marker_unit (r : Bool) : ∑ i, conj (marker r i) * marker r i = 1 := by
  simp only [Complex.conj_mul']
  cases r <;> norm_num [marker]

/-- Fair complex routes and marker inner product 3i/5. The decoder ranges over
complete Kraus families on the full joint marker and receiver space. -/
theorem complex_pair :
    ∃ e : ℝ, IsLeast {f | ∃ u v b c : ℝ, u ^ 2 + v ^ 2 = 1 ∧ b ^ 2 + c ^ 2 = 1 ∧
        ∃ (D : Type) (_ : Fintype D) (d : D → Matrix (Fin 10) (Bool × Fin 27) ℂ),
          (∑ i, (d i)ᴴ * d i = 1) ∧ f = infidelity lost kept fair marker (both u v b c) d} e ∧
      0.016958223116560597 < e ∧ e < 0.016958223116560598 := by
  have he : (1 - bias fair marker) / 2 = 1 / 10 := by
    norm_num [bias, overlap, marker, fair, amplitude_sq]
  obtain ⟨⟨u, v, b, c⟩, h, -⟩ := existsUnique_best (q := 1 / 10) (by norm_num)
  change Best (1 / 10) u v b c at h
  have hi := isLeast_family fair fair_unit marker marker_unit (he.symm ▸ h)
  rw [he] at hi
  exact ⟨_, hi, certificate h⟩

/-- Independent sign changes preserve optimality, while keeping the last
symmetric amplitudes equal cannot attain the optimum at positive error. -/
theorem signs {Z : Type*} [Fintype Z] [DecidableEq Z]
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1)
    {u v b c : ℝ} (h : Best ((1 - bias a z) / 2) u v b c) (hp : 0 < (1 - bias a z) / 2) :
    let e := 1 - rating ((1 - bias a z) / 2) u v b c / 100
    e ∈ costs a z (both (-u) v b (-c)) ∧ e ∉ costs a z (singleMode u v) := by
  have hq := error_mem a ha z hz
  obtain ⟨hu, hv, hb, hc⟩ := h.nonneg hq
  constructor
  · apply (attain_iff a ha z hz h (by simpa using h.1) (by simpa using h.2.1)).mpr
    simp [abs_of_pos hu, abs_of_nonneg hv, abs_of_pos hb, abs_of_pos hc]
  · intro he
    exact (lt_irrefl _ (improves_single a ha z hz h hp h.1 he))

/-- An extreme signed starting point still converges on the entire scalar range. -/
theorem from_negative {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    ∃ u v b c : ℝ, Best q u v b c ∧
      Filter.Tendsto (fun n : ℕ ↦ (step q)^[n] (-1, 0)) Filter.atTop (nhds (b, c)) := by
  obtain ⟨⟨u, v, b, c⟩, h, -⟩ := existsUnique_best hq
  exact ⟨u, v, b, c, h, (h.tendsto (w := (-1, 0)) hq (by norm_num)).snd_nhds⟩

/-- At a tie every maximizing quadruple zeros the second antisymmetric entry. -/
theorem tie_unique {u v b c : ℝ} (h : Best (1 / 2) u v b c) :
    u = 1 ∧ v = 0 ∧ c < b := by
  have h₀ := midpoint.1
  have hq : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have he := h₀.eq_of_ge hq h.1 h.2.1 (h.maximal hq h₀.1 h₀.2.1)
  exact ⟨he.1, he.2.1, h.c_lt_b (by norm_num) (by norm_num)⟩

/-- Orthogonal markers give zero minimum, including degenerate priors. -/
theorem orthogonal {Z : Type*} [Fintype Z] [DecidableEq Z]
    (a : Bool → ℂ) (ha : ∑ r, a r * conj (a r) = 1)
    (z : Bool → Z → ℂ) (hz : ∀ r, ∑ i, conj (z r i) * z r i = 1)
    (ho : overlap z = 0) : IsLeast (family a z) 0 := by
  obtain ⟨e, h, he⟩ := ModeControl.leading a ha z hz
  simp [ho] at he
  simpa [he] using h

/-- The fair tie gives the exact value on a one-dimensional marker register. -/
theorem coincident :
    let L := Real.sqrt ((K + 1) ^ 2 + K ^ 2)
    IsLeast (family fair (fun (_ : Bool) (_ : Unit) ↦ (1 : ℂ))) (1 - (L + 1) ^ 2 / 100) := by
  intro L
  let z (_ : Bool) (_ : Unit) : ℂ := 1
  have hz : ∀ r, ∑ i, conj (z r i) * z r i = 1 := by simp [z]
  have hq : (1 - bias fair z) / 2 = 1 / 2 := by
    norm_num [bias, overlap, fair, amplitude_sq, z]
  have h := isLeast_family fair fair_unit z hz (hq.symm ▸ midpoint.1)
  rw [hq, midpoint.2] at h
  exact h

#print axioms ModeControl.Best.c_lt_b
#print axioms ModeControl.Best.eq_of_ge
#print axioms ModeControl.Best.first_eq
#print axioms ModeControl.Best.gain
#print axioms ModeControl.Best.gap
#print axioms ModeControl.Best.iterate_bound
#print axioms ModeControl.Best.lt_loss
#print axioms ModeControl.Best.maximal
#print axioms ModeControl.Best.nonneg
#print axioms ModeControl.Best.second_eq
#print axioms ModeControl.Best.single_gap
#print axioms ModeControl.Best.tendsto
#print axioms ModeControl.abs_le_one
#print axioms ModeControl.attain_iff
#print axioms ModeControl.best_iff
#print axioms ModeControl.coeff_sq_le
#print axioms ModeControl.error_mem
#print axioms ModeControl.existsUnique_best
#print axioms ModeControl.family_subset_errors
#print axioms ModeControl.first_bound
#print axioms ModeControl.first_unit
#print axioms ModeControl.improves_single
#print axioms ModeControl.isLeast_family
#print axioms ModeControl.iterate_unit
#print axioms ModeControl.joint_gap
#print axioms ModeControl.leading
#print axioms ModeControl.lower
#print axioms ModeControl.normalize_bound
#print axioms ModeControl.residual
#print axioms ModeControl.second_bound
#print axioms ModeControl.second_unit
#print axioms ModeControl.step_bound
#print axioms ModeControl.two_lt_K
#print axioms endpoints
#print axioms midpoint
#print axioms certificate
#print axioms fair_unit
#print axioms marker_unit
#print axioms complex_pair
#print axioms signs
#print axioms from_negative
#print axioms tie_unique
#print axioms orthogonal
#print axioms coincident

end TDCSG.Physics.ModeControlCheck
