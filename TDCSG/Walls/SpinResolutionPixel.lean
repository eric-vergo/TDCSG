/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.SpinResolution
public import Mathlib.LinearAlgebra.Matrix.PosDef
import all TDCSG.Walls.PhaseSeparationTen

/-!
# Minimax fidelity with a classical pixel record

The decoder receives the pixel label and the spin projector. A pixel containing
a nonempty relatively open patch of the active core admits opposite slopes
from any fixed active seed. With all lifted words allowed, the optimal
worst-case fidelity over pure inputs is one half. For countable measurable
pixel records the same bound holds at almost every active seed.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory Set TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical
open scoped ComplexConjugate ComplexOrder

namespace TDCSG.SpinDoublet

open GoldenBridge

variable {r : ℝ} {p : ℂ} {ι : Type*}

/-- A qubit state as a positive semidefinite complex matrix of trace one. -/
def DensityMatrix := {ρ : Matrix (Fin 2) (Fin 2) ℂ // ρ.PosSemidef ∧ ρ.trace = 1}

/-- A unit vector in the two-component moving frame. -/
def IsPure (v : SpinFiber) : Prop := ∑ i, Complex.normSq (v i) = 1

/-- The rank-one spin record, which discards global phase for unit spinors. -/
def spinProjector (v : SpinFiber) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ v i * conj (v j)

/-- Fidelity with a pure input, evaluated against the decoder's density matrix. -/
def pureFidelity (v : SpinFiber) (ρ : DensityMatrix) : ℝ :=
  (∑ i, conj (v i) * (ρ.val *ᵥ v) i).re

/-- A pixel contains a nonempty relatively open patch of the active core. -/
def HasCorePatch (r : ℝ) (pixel : ℂ → ι) (k : ι) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ (U ∩ activeCore 10 10 r).Nonempty ∧
    U ∩ activeCore 10 10 r ⊆ pixel ⁻¹' {k}

/-- Two actual lifts from the same active seed reach the pixel with slopes
one and minus one. The patch may include points on the rim of the core. -/
theorem exists_opposite_lifts (hr : overlapSuperRadius 10 10 ≤ r)
    (hp : p ∈ activeCore 10 10 r) (pixel : ℂ → ι) {k : ι} (hk : HasCorePatch r pixel k) :
    ∃ G H : spinLiftGroup 10 r,
      pixel (G.val.1 p) = k ∧ pixel (H.val.1 p) = k ∧
        spinLiftPhase G.val p ^ 2 = 1 ∧ spinLiftPhase H.val p ^ 2 = -1 := by
  obtain ⟨U, hU, ⟨y, hyU, hy⟩, hUk⟩ := hk
  have hrpos : 0 < r := zero_lt_one.trans (one_lt_of_ten hr)
  have hit (i : ℕ) : ∃ G : spinLiftGroup 10 r,
      pixel (G.val.1 p) = k ∧ spinLiftPhase G.val p ^ 2 = η ^ i := by
    obtain ⟨z, hz, ⟨G, hG, rfl, hs⟩⟩ :=
      (mem_closure_iff_nhds.mp (dense_slope hr hp i hy)) U (hU.mem_nhds hyU)
    exact ⟨⟨G, hG⟩, hUk ⟨hz, orbit_subset_activeCore hp (mem_orbit (by decide) hrpos hG p)⟩, hs⟩
  obtain ⟨G, hG, hg⟩ := hit 0
  obtain ⟨H, hH, hh⟩ := hit 5
  exact ⟨G, H, hG, hH, hg.trans (pow_zero _), hh.trans η_pow_five⟩

private theorem spinProjector_smul {s : ℂ} (hs : ‖s‖ = 1) (v : SpinFiber) :
    spinProjector (s • v) = spinProjector v := by
  have h : s * conj s = 1 := by simp [Complex.mul_conj', hs]
  ext i j
  simp only [spinProjector, Pi.smul_apply, smul_eq_mul, map_mul]
  linear_combination (v i * conj (v j)) * h

private def amplitude : ℂ := (1 + Complex.I) / 2

private theorem normSq_amplitude : Complex.normSq amplitude = 1 / 2 := by
  norm_num [amplitude, Complex.normSq_apply, Complex.div_re, Complex.div_im]

private def probe (a : ℂ) : SpinFiber := ![amplitude, a * amplitude]

private theorem isPure_probe (a : ℂ) (ha : Complex.normSq a = 1) :
    IsPure (probe a) := by
  norm_num [IsPure, probe, Fin.sum_univ_two, map_mul, ha, normSq_amplitude]

private theorem transport_probe {s a : ℂ} (hs : ‖s‖ = 1) (ha : s ^ 2 = a) :
    transport s (probe a) = s • probe 1 := by
  have h : s * conj s = 1 := by simp [Complex.mul_conj', hs]
  ext i
  fin_cases i <;> simp [probe, transport, mulVec_diagonal, ← ha]
  linear_combination (s * amplitude) * h

private theorem pureFidelity_probe_add (ρ : DensityMatrix) :
    pureFidelity (probe 1) ρ + pureFidelity (probe (-1)) ρ = 1 := by
  have htrace := congrArg Complex.re ρ.property.2
  rw [trace_fin_two, Complex.one_re] at htrace
  unfold pureFidelity
  rw [← Complex.add_re]
  refine Eq.trans (congrArg Complex.re ?_) htrace
  have h : conj amplitude * amplitude = (1 / 2 : ℂ) := by
    rw [mul_comm, Complex.mul_conj, normSq_amplitude]
    norm_num
  simp [probe, Fin.sum_univ_two, mulVec, dotProduct]
  linear_combination (2 * (ρ.val 0 0 + ρ.val 1 1)) * h

/-- The maximally mixed qubit state, which scores one half on each pure input. -/
def mixedQubit : DensityMatrix := by
  refine ⟨(1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ),
    Matrix.PosSemidef.one.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num), ?_⟩
  simp

theorem pureFidelity_mixedQubit {v : SpinFiber} (hv : IsPure v) :
    pureFidelity v mixedQubit = 1 / 2 := by
  have h (i : Fin 2) : conj (v i) * (((1 / 2 : ℝ) : ℂ) * v i) =
      ((Complex.normSq (v i) / 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, mul_left_comm, mul_comm (conj (v i)),
      Complex.mul_conj]
    norm_num
    ring
  simp only [pureFidelity, mixedQubit, smul_mulVec, one_mulVec, Pi.smul_apply,
    Complex.real_smul, h, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.sum_div]
  exact congrArg (· / 2) hv

private theorem pixel_fidelity_iff_of_opposite (hr : overlapSuperRadius 10 10 ≤ r)
    (pixel : ℂ → ι) {G H : spinLiftGroup 10 r} (hkey : pixel (G.val.1 p) = pixel (H.val.1 p))
    (hGphase : spinLiftPhase G.val p ^ 2 = 1) (hHphase : spinLiftPhase H.val p ^ 2 = -1)
    (b : ℝ) :
    (∃ decode : ι → Matrix (Fin 2) (Fin 2) ℂ → DensityMatrix,
      ∀ (G : spinLiftGroup 10 r) (v : SpinFiber), IsPure v →
        b ≤ pureFidelity v (decode (pixel (G.val.1 p))
          (spinProjector (transport (spinLiftPhase G.val p) v)))) ↔ b ≤ 1 / 2 := by
  constructor
  · rintro ⟨decode, hdecode⟩
    have hrpos : 0 < r := zero_lt_one.trans (one_lt_of_ten hr)
    have hGnorm := norm_phase (by decide) hrpos G.property p
    have hHnorm := norm_phase (by decide) hrpos H.property p
    have h₁ := hdecode G (probe 1) (isPure_probe 1 (by simp))
    have h₂ := hdecode H (probe (-1)) (isPure_probe (-1) (by simp))
    rw [hkey, transport_probe hGnorm hGphase, spinProjector_smul hGnorm] at h₁
    rw [transport_probe hHnorm hHphase, spinProjector_smul hHnorm] at h₂
    linarith [pureFidelity_probe_add (decode (pixel (H.val.1 p)) (spinProjector (probe 1)))]
  · exact fun hb ↦ ⟨fun _ _ ↦ mixedQubit, fun _ _ hv ↦ (pureFidelity_mixedQubit hv) ▸ hb⟩

/-- A decoder that sees only a pixel and the observed spin projector can
guarantee a bound for every lifted word and pure input exactly up to one half. -/
theorem pixel_fidelity_iff (hr : overlapSuperRadius 10 10 ≤ r)
    (hp : p ∈ activeCore 10 10 r) (pixel : ℂ → ι) {k : ι} (hk : HasCorePatch r pixel k)
    (b : ℝ) :
    (∃ decode : ι → Matrix (Fin 2) (Fin 2) ℂ → DensityMatrix,
      ∀ (G : spinLiftGroup 10 r) (v : SpinFiber), IsPure v →
        b ≤ pureFidelity v (decode (pixel (G.val.1 p))
          (spinProjector (transport (spinLiftPhase G.val p) v)))) ↔ b ≤ 1 / 2 := by
  obtain ⟨G, H, hG, hH, hGphase, hHphase⟩ := exists_opposite_lifts hr hp pixel hk
  exact pixel_fidelity_iff_of_opposite hr pixel (hG.trans hH.symm) hGphase hHphase b

/-- The same sharp bound holds at almost every active seed for any measurable
countable pixel record, regardless of the geometry of the fibres. -/
theorem ae_pixel_fidelity_iff (hr : overlapSuperRadius 10 10 ≤ r)
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (pixel : ℂ → ι) (hpixel : Measurable pixel) :
    ∀ᵐ p ∂volume.restrict (activeCore 10 10 r), ∀ b : ℝ,
      (∃ decode : ι → Matrix (Fin 2) (Fin 2) ℂ → DensityMatrix,
        ∀ (G : spinLiftGroup 10 r) (v : SpinFiber), IsPure v →
          b ≤ pureFidelity v (decode (pixel (G.val.1 p))
            (spinProjector (transport (spinLiftPhase G.val p) v)))) ↔ b ≤ 1 / 2 := by
  filter_upwards [ae_exists_same_pixel_slopes hr pixel hpixel] with p hp b
  obtain ⟨G, hG, hGphase⟩ := hp 0
  obtain ⟨H, hH, hHphase⟩ := hp 5
  exact pixel_fidelity_iff_of_opposite hr pixel (hG.trans hH.symm)
    (hGphase.trans (pow_zero _)) (hHphase.trans η_pow_five) b

end TDCSG.SpinDoublet
