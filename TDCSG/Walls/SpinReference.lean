/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.SpinReferenceAverage
public import TDCSG.Walls.SpinReferenceDecoder
import all TDCSG.Walls.PhaseSeparationTen

/-!
# Quantum reference spins restore a tenfold qubit

From a known active seed, a single pixel containing a core patch realizes
all ten slopes. With an independent reference and any decoding isometry
on the charge basis, the sharp worst-case fidelity is (1 + cos(π/(m+2)))/2
through eight reference spins and one from nine onwards.
-/

@[expose] public noncomputable section

open TDCSG.CriticalRadius TDCSG.Family TDCSG.Supercritical
open scoped ComplexConjugate

namespace TDCSG.SpinDoublet.Reference

open GoldenBridge

open MeasureTheory Set

variable {m : ℕ} {r : ℝ} {p : ℂ} {ι : Type*} {k : ι}

/-- The scalar on a physical basis word with w zeros. The common factor
does not depend on the charge index or on the data bit. -/
theorem collective_phase (hr : 0 < r) (G : spinLiftGroup 10 r) (p : ℂ)
    {w : ℕ} (hw : w ≤ m + 1) (j : Charge) (hj : w % 10 = (j + 1).val) :
    let s := spinLiftPhase G.val p
    s ^ w * conj s ^ (m + 1 - w) =
      conj s ^ (m + 1) * s ^ 2 * (s ^ 2) ^ j.val := by
  let s := spinLiftPhase G.val p
  have h : s * conj s = 1 := by
    simp [s, Complex.mul_conj', norm_phase (by decide) hr G.property]
  have hp : (s ^ 2) ^ 10 = 1 := by
    rw [← pow_mul]
    exact spinLiftPhase_pow (by decide) hr G.property p
  have hm (i : ℕ) : (s ^ 2) ^ (i % 10) = (s ^ 2) ^ i := by
    conv_rhs => rw [← Nat.mod_add_div i 10, pow_add, pow_mul, hp, one_pow, mul_one]
  have he : (s ^ 2) ^ w = s ^ 2 * (s ^ 2) ^ j.val := by
    rw [← hm w, hj, Fin.val_add]
    change (s ^ 2) ^ ((j.val + 1) % 10) = _
    rw [hm, pow_succ']
  change s ^ w * conj s ^ (m + 1 - w) = conj s ^ (m + 1) * s ^ 2 * (s ^ 2) ^ j.val
  rw [mul_assoc, ← he]
  nth_rw 2 [← Nat.add_sub_of_le hw]
  rw [pow_add, sq s, mul_pow]
  have hw' : s ^ w * conj s ^ w = 1 := by rw [← mul_pow, h, one_pow]
  linear_combination -s ^ w * conj s ^ (m + 1 - w) * hw'

/-- Existence of ten actual lifted words sharing one pixel record. -/
def FullPixel (r : ℝ) (p : ℂ) (pixel : ℂ → ι) (k : ι) : Prop :=
  ∀ i : Charge, ∃ G : spinLiftGroup 10 r, pixel (G.val.1 p) = k ∧
    spinLiftPhase G.val p ^ 2 = η ^ i.val

theorem fullPixel_of_patch (hr : overlapSuperRadius 10 10 ≤ r)
    (hp : p ∈ activeCore 10 10 r) {pixel : ℂ → ι} (hk : HasCorePatch r pixel k) :
    FullPixel r p pixel k := by
  obtain ⟨U, hU, ⟨y, hyU, hy⟩, hUk⟩ := hk
  have hrpos : 0 < r := zero_lt_one.trans (one_lt_of_ten hr)
  intro i
  obtain ⟨z, hz, ⟨G, hG, rfl, hs⟩⟩ :=
    (mem_closure_iff_nhds.mp (dense_slope hr hp i.val hy)) U (hU.mem_nhds hyU)
  exact ⟨⟨G, hG⟩, hUk ⟨hz, orbit_subset_activeCore hp (mem_orbit (by decide) hrpos hG p)⟩, hs⟩

/-- Sharp uniform bound for a given pure reference, even if the decoder
can depend arbitrarily on the pixel. -/
theorem fixed_iff (hr : 0 < r) {pixel : ℂ → ι} (hk : FullPixel r p pixel k)
    (A : Profile m) (b : ℝ) :
    (∃ D, Guarantees r p pixel A D b) ↔ b ≤ (1 + A.overlap) / 2 := by
  constructor
  · rintro ⟨D, hD⟩
    refine score_bound A (D k) fun i v hv ↦ ?_
    obtain ⟨G, hG, hz⟩ := hk i
    simpa only [hG, hz] using hD G v hv
  · intro h
    refine ⟨fun _ ↦ keep, fun G _ hv ↦ h.trans (keep_lower A ?_ hv)⟩
    rw [norm_pow, norm_phase (by decide) hr G.property, one_pow]

/-- Perfect recovery requires and suffices that every charge amplitude
agree with its neighbour. -/
theorem fixed_perfect_iff (hr : 0 < r) {pixel : ℂ → ι} (hk : FullPixel r p pixel k)
    (A : Profile m) :
    (∃ D, Guarantees r p pixel A D 1) ↔ ∀ j, A.a j = A.a (j + 1) := by
  rw [fixed_iff hr hk]
  constructor
  · intro h j
    have ht : ∑ j, (A.a j - A.a (j + 1)) ^ 2 = 0 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc (2 : ℝ),
        ← Finset.mul_sum, A.unit, A.shift_unit]
      unfold Profile.overlap at h
      have hh := A.overlap_le_one
      unfold Profile.overlap at hh
      linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp ht j (Finset.mem_univ _)))
  · intro h
    have ht : A.overlap = 1 := by
      unfold Profile.overlap
      exact Eq.trans (Finset.sum_congr rfl (fun j _ ↦ by rw [← h j, sq])) A.unit
    rw [ht]
    norm_num

/-- Sharp minimax fidelity in the independent charge reference model. -/
theorem fidelity_iff (hr : 0 < r) {pixel : ℂ → ι} (hk : FullPixel r p pixel k)
    (m : ℕ) (b : ℝ) :
    (∃ (A : Profile m) (D : ι → Decoder), Guarantees r p pixel A D b) ↔
      b ≤ (1 + optimum m) / 2 := by
  constructor
  · rintro ⟨A, D, h⟩
    have hb := (fixed_iff hr hk A b).mp ⟨D, h⟩
    linarith [A.overlap_le_optimum]
  · intro h
    obtain ⟨A, hA⟩ := exists_optimal m
    exact ⟨A, (fixed_iff hr hk A b).mpr (by rwa [hA])⟩

/-- The same upper bound holds for a finite random preparation with a
decoder for each label, using mean fidelity at every word and input. -/
theorem mixture_bound {pixel : ℂ → ι} (hk : FullPixel r p pixel k)
    {n : ℕ} (q : Fin n → ℝ) (hq : ∀ t, 0 ≤ q t) (hu : ∑ t, q t = 1)
    (A : Fin n → Profile m) (D : Fin n → ι → Decoder) {b : ℝ}
    (h : ∀ (G : spinLiftGroup 10 r) (v : SpinFiber), IsPure v →
      b ≤ ∑ t, q t * score (A t) (D t (pixel (G.val.1 p))) (spinLiftPhase G.val p ^ 2) v) :
    b ≤ (1 + optimum m) / 2 := by
  refine ensemble_bound q hq hu A (fun t ↦ D t k) fun i v hv ↦ ?_
  obtain ⟨G, hG, hz⟩ := hk i
  simpa only [hG, hz] using h G v hv

/-- From nine spins, a single reference and isometry give the identity
on every logical matrix unit for every lifted word. -/
theorem exists_identity (hr : 0 < r) (p : ℂ) (hm : 9 ≤ m) :
    ∃ A : Profile m, ∀ (G : spinLiftGroup 10 r) (b c o t : Fin 2),
      entry A keep (spinLiftPhase G.val p ^ 2) b c o t =
        if b = o ∧ c = t then 1 else 0 := by
  obtain ⟨A, hA⟩ := exists_optimal m
  refine ⟨A, fun G b c o t ↦ ?_⟩
  have hz : ‖spinLiftPhase G.val p ^ 2‖ = 1 := by
    rw [norm_pow, norm_phase (by decide) hr G.property, one_pow]
  simp [keep_entry A hz, hA, (optimum_eq_one_iff m).mpr hm, apply_ite]

/-- The threshold for a perfect guarantee from an independent reference. -/
theorem perfect_iff (hr : 0 < r) {pixel : ℂ → ι} (hk : FullPixel r p pixel k) (m : ℕ) :
    (∃ (A : Profile m) (D : ι → Decoder), Guarantees r p pixel A D 1) ↔ 9 ≤ m := by
  rw [fidelity_iff hr hk, ← optimum_eq_one_iff]
  obtain ⟨A, hA⟩ := exists_optimal m
  rw [← hA]
  constructor <;> intro h <;> linarith [A.overlap_le_one]

/-- One nonempty relatively open patch suffices for any active seed. -/
theorem patch_fidelity_iff (hr : overlapSuperRadius 10 10 ≤ r) (hp : p ∈ activeCore 10 10 r)
    {pixel : ℂ → ι} (hk : HasCorePatch r pixel k) (m : ℕ) (b : ℝ) :
    (∃ (A : Profile m) (D : ι → Decoder), Guarantees r p pixel A D b) ↔
      b ≤ (1 + optimum m) / 2 :=
  fidelity_iff (zero_lt_one.trans (one_lt_of_ten hr)) (fullPixel_of_patch hr hp hk) m b

/-- For countable measurable records the seed's own pixel suffices almost
everywhere, with a single exceptional null set for every spin count. -/
theorem ae_fidelity_iff (hr : overlapSuperRadius 10 10 ≤ r)
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (pixel : ℂ → ι) (hpixel : Measurable pixel) :
    ∀ᵐ p ∂volume.restrict (activeCore 10 10 r), ∀ (m : ℕ) (b : ℝ),
      (∃ (A : Profile m) (D : ι → Decoder), Guarantees r p pixel A D b) ↔
        b ≤ (1 + optimum m) / 2 := by
  filter_upwards [ae_exists_same_pixel_slopes hr pixel hpixel] with p hp m b
  exact fidelity_iff (zero_lt_one.trans (one_lt_of_ten hr)) hp m b

end TDCSG.SpinDoublet.Reference
