/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.PulsePrime
public import TDCSG.Continuation.CotangentSpectrumRational

/-!
# Ordinary partial sums of the delay determinants

This layer uses the two direct Mellin evaluations on their common strip.
-/

@[expose] public section

open Filter Topology Complex Finset
open scoped Real

namespace TDCSG.Physics.Pulse

open Continuation.ThermalCover Continuation.CotangentSpectrum

variable {p : ℕ} [Fact p.Prime] {s : ZMod p → Prop}

/-- Ordinary convergence of the measured Dirichlet series throughout the right half-plane. -/
theorem Single.ordinary_limit (h : Single s) (hp : 2 < p) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ range K,
      ((table s (↑(n + 1 : ℕ))).det : ℂ) / ((n : ℂ) + 1) ^ z)
      atTop (𝓝 (ordinaryL h.character z)) :=
  ordinary_dirichlet_limit h.character
    (primitive_ne_one (by omega : 1 < p) (h.primitive hp)) hz

/-- The two ordinary partial-sum limits are related by the measured parity on the strip. -/
theorem Single.equation_ordinary (h : Single s) (hp : 2 < p) {z : ℂ}
    (hz : 0 < z.re) (hz' : z.re < 1) :
    residue h.character (-1) * (decay p : ℂ)⁻¹ ^ z * Gamma z * ordinaryL h.character z =
      (if (table s (-1)).det = 1 then (2 * cos (π * (z / 2)))⁻¹
       else -I / (2 * sin (π * (z / 2)))) * ordinaryL h.character (1 - z) := by
  have hN : 1 < p := by omega
  rw [h.quadratic hp]
  rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) with he | he
  · have hh : h.character (-1) = 1 := by rw [h.character_apply, h.quadratic hp, he]; simp
    simpa only [he, ↓reduceIte, h.self_dual] using
      functional_equation_even_ordinary _ hN (h.primitive hp) hh hz hz'
  · have hh : h.character (-1) = -1 := by rw [h.character_apply, h.quadratic hp, he]; simp
    simpa only [he, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, h.self_dual] using
      functional_equation_odd_ordinary _ hN (h.primitive hp) hh hz hz'

end TDCSG.Physics.Pulse
