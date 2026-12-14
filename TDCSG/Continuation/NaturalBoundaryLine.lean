/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Continuation.NaturalBoundaryTaylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A natural line even for meromorphic continuation

Every punctured neighbourhood of a point on the line contains a dyadic
phase on that line. An isolated pole cannot account for these obstructions.
-/

@[expose] public section

open Filter Set Topology

namespace TDCSG.Continuation.NaturalBoundary

noncomputable section

variable {a : ℝ} {s : ℂ} {f P R : ℂ → ℂ}

private theorem phase (a : ℝ) (m : ℤ) (k n : ℕ) :
    let y := (m : ℝ) * (2 * Real.pi / 2 ^ k)
    Complex.exp (((⟨a, y⟩ : ℂ) - a) * freq (n + k)) = 1 := by
  intro y
  have hy : (⟨a, y⟩ : ℂ) - a = (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hy, show freq (n + k) = 2 ^ k * 2 ^ (n + 1) by
    rw [freq, ← pow_add, Nat.add_comm n k, Nat.add_assoc]]
  have h : (y : ℂ) * Complex.I * ↑((2 : ℝ) ^ k * 2 ^ (n + 1)) =
      ↑((2 : ℕ) ^ (n + 1)) * ((m : ℂ) * (2 * Real.pi * Complex.I)) := by
    unfold y
    push_cast
    field_simp
  rw [h, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, one_pow]

/-- There are arbitrarily close *distinct* points on the same vertical line where
every phase in some tail equals one. -/
theorem near_phase (s : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ w : ℂ, dist w s < r ∧ w ≠ s ∧ w.re = s.re ∧
      ∃ k : ℕ, ∀ n, Complex.exp ((w - s.re) * freq (n + k)) = 1 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * Real.pi / r) (by norm_num : (1 : ℝ) < 2)
  let d := 2 * Real.pi / 2 ^ k
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < r := by
    rw [div_lt_iff₀ hr, mul_comm _ r] at hk
    exact (div_lt_iff₀ (by positivity)).mpr hk
  let m := ⌊s.im / d⌋ + 1
  let y := (m : ℝ) * d
  have h₁ : s.im < y := by
    rw [show y = (↑⌊s.im / d⌋ + 1) * d by simp [m, y], ← div_lt_iff₀ hd]
    exact Int.lt_floor_add_one _
  have h₂ : y - s.im ≤ d := by
    have h := (le_div_iff₀ hd).mp (Int.floor_le (s.im / d))
    simp only [y, m, Int.cast_add, Int.cast_one]
    linarith
  refine ⟨⟨s.re, y⟩, ?_, fun h ↦ h₁.ne (congrArg Complex.im h.symm), rfl, k,
    phase s.re m k⟩
  change dist (⟨s.re, y⟩ : ℂ) ⟨s.re, s.im⟩ < r
  rw [Complex.dist_mk, sub_self, zero_pow (by decide), zero_add,
    Real.sqrt_sq (sub_nonneg.mpr h₁.le)]
  exact h₂.trans_lt hd'

/-- No meromorphic germ agrees with the series on the left of any point of the line. -/
theorem no_meromorphic (hs : s.re = a) (hf : MeromorphicAt f s) :
    ¬ f =ᶠ[𝓝[{z | z.re < a}] s] series a := by
  subst a
  intro he
  rw [EventuallyEq, eventually_nhdsWithin_iff] at he
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_nhdsWithin_iff.mp hf.eventually_analyticAt).and he.eventually_nhds)
  obtain ⟨w, hw, hne, hs, k, hp⟩ := near_phase s hr
  exact no_extension_of_phase hs hp ((hr' hw).1 hne)
    (eventually_nhdsWithin_iff.mpr (hr' hw).2)

/-- A meromorphic correction and a meromorphic multiplier nonzero as a punctured germ
preserve the obstruction, even when the multiplier vanishes at the marked point. -/
theorem no_meromorphic_mul_add (hs : s.re = a) (hP : MeromorphicAt P s)
    (hne : ¬ ∀ᶠ z in 𝓝[≠] s, P z = 0) (hR : MeromorphicAt R s) (hf : MeromorphicAt f s) :
    ¬ f =ᶠ[𝓝[{z | z.re < a}] s] (fun z ↦ P z * series a z + R z) := by
  intro he
  apply no_meromorphic hs ((hf.sub hR).div hP)
  have h := hP.eventually_eq_zero_or_eventually_ne_zero.resolve_left hne
  have hsub : {z : ℂ | z.re < a} ⊆ {s}ᶜ := by
    rintro z hz (rfl : z = s)
    exact (show z.re < a from hz).ne hs
  filter_upwards [he, nhdsWithin_mono s hsub h] with z hz hz'
  rw [Pi.div_apply, Pi.sub_apply, hz, add_sub_cancel_right, mul_div_cancel_left₀ _ hz']

end

end TDCSG.Continuation.NaturalBoundary
