/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PulseOrdinary
public import TDCSG.Physics.PulseRecovery
public import TDCSG.Physics.PulseSubgroup
public import TDCSG.Continuation.CotangentSpectrumEquation

/-!
# Arithmetic continuation from one binary disk record

The seed exists at every overlapping radius. Only the left generator acts.
Postprocessing the measured table supplies the character to the spin
interpolation and to both parities of the entire functional equation.
-/

@[expose] public section

open Filter Topology Complex
open scoped Real

namespace TDCSG.Physics.Pulse

open Continuation Continuation.PeriodicSeries Continuation.SpinGerm
open Continuation.ThermalCover Continuation.CotangentSpectrum

variable {p : ℕ} [Fact p.Prime] {s : ZMod p → Prop}

/-- At any overlapping radius the same strict forward orbit supplies every stride,
including after a change of origin or direction. -/
theorem disk (hp : 2 < p) {R : ℝ} (hR : 1 < R) :
    ∃ z : ℂ, (∀ m : ℕ, dist ((genA p R)^[m] z) leftCenter < R ∧
      dist ((genA p R)^[m] z) rightCenter ≠ R ∧
      (dist ((genA p R)^[m] z) rightCenter < R ↔ record p R z m)) ∧
      Single (record p R z) ∧
      (∀ b, table (fun i ↦ record p R z (b + i)) = table (record p R z) ∧
        table (fun i ↦ record p R z (b - i)) = table (record p R z)) ∧
      ∀ n : ℤ, (table (record p R z) n).det = legendreSym p n := by
  obtain ⟨z, hz, h, g⟩ := exists_record hp hR
  exact ⟨z, hz, h, fun b ↦ ⟨(h.shift b).congr h, (reverse g b).congr h⟩, h.legendre hp⟩

/-- A translated series crosses the point one precisely for strides divisible by the prime. -/
theorem Single.path (h : Single s) (hp : 2 < p) (n : ℤ)
    {x y : ℂ} (γ : Path x y) (hx : 1 < x.re) :
    (series 0 (fun m ↦ twist (dual h.character) (-n) m) : Germ (𝓝 x) ℂ) ∈
        AnalyticPath.domain γ ↔ (p : ℤ) ∣ n ∨ ∀ v, γ v ≠ 1 := by
  have hc := centered (by omega : 1 < p) (h.primitive hp)
  rw [sample_path hc (by norm_num : (1 : ℝ) ≠ 0) n γ hx, readout_int hc,
    h.character_apply, h.quadratic hp]
  have hn : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [Complex.ofReal_one, one_mul, mul_eq_zero, or_iff_right hn, Int.cast_eq_zero,
    quadraticChar_eq_zero_iff, neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The measured determinants themselves are the imaginary-time power series coefficients. -/
theorem Single.series (h : Single s) (hp : 2 < p) {ε u : ℝ} (hε : ε ≠ 0) (hu : 0 < u) :
    HasSum (fun n : ℕ ↦ ((table s (↑(n + 1 : ℕ))).det : ℂ) *
      exp (-2 * π * u / p) ^ (n + 1))
      (readout h.character ε (-I * u) / (2 * ε * sinh (π * u) * residue h.character (-1))) := by
  have hs := (imaginary_series (by omega : 1 < p) (h.primitive hp) hε hu).1
  rw [h.self_dual] at hs
  exact hs

/-- The parity of the last measured stride selects the trigonometric factor.
The L-function on both sides is the same. -/
theorem Single.equation (h : Single s) (hp : 2 < p) (z : ℂ) :
    (2 * (if (table s (-1)).det = 1 then cos (π * (z / 2)) else sin (π * (z / 2)))) *
        (residue h.character (-1) * (decay p : ℂ)⁻¹ ^ z * h.character.LFunction z) =
      (if (table s (-1)).det = 1 then 1 else -I) * h.character.LFunction (1 - z) / Gamma z := by
  have hN : 1 < p := by omega
  rw [h.quadratic hp]
  rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) with he | he
  · have hh : h.character (-1) = 1 := by rw [h.character_apply, h.quadratic hp, he]; simp
    simpa only [he, ↓reduceIte, one_mul, h.self_dual] using
      functional_equation_even_entire _ hN (h.primitive hp) hh z
  · have hh : h.character (-1) = -1 := by rw [h.character_apply, h.quadratic hp, he]; simp
    simpa only [he, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, h.self_dual] using
      functional_equation_odd_entire _ hN (h.primitive hp) hh z

end TDCSG.Physics.Pulse
