/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.HeightField

/-!
# Critical slice heights affine in the radius

If one signed height in a finite family of parallel critical slices is affine in the
radius with real algebraic coefficients, all heights have the same property with the
same slope. For a nonzero slope, an extremal offset allows just one half-width radical
to become imaginary after changing the radius. Its coefficient in a rational relation
of positive half-widths must then vanish.
-/

public section

open Complex Filter IntermediateField Polynomial Set
open scoped Real Topology

namespace TDCSG.CriticalRadius

private theorem exists_single_affine_boundary {a r m : ℝ} {b : ℝ → ℝ} {T : Finset ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) (hb : Function.Injective b) (hm : m ∈ T) (hm₀ : b m ≠ 0)
    (hmax : ∀ z ∈ T, |b z| ≤ |b m|) (hsmall : ∀ z ∈ T, |a * r + b z| < r) :
    ∃ u : ℝ, (a * u + b m = u ∨ a * u + b m = -u) ∧
      ∀ z ∈ T, z ≠ m → (a * u + b z) ^ 2 < u ^ 2 := by
  rcases lt_or_ge a 1 with ha₁ | ha₁
  · -- Cross the upper endpoint at a radius with the sign of the extremal offset.
    let u := b m / (1 - a)
    have hu : u * (1 - a) = b m := div_mul_cancel₀ _ (sub_pos.mpr ha₁).ne'
    refine ⟨u, .inl (by linarith), fun z hz hne ↦ sq_lt_sq.mpr ?_⟩
    have hzb := hb.ne hne
    have hzle := hmax z hz
    rcases lt_or_gt_of_ne hm₀ with hmneg | hmpos
    · have huneg : u < 0 := div_neg_of_neg_of_pos hmneg (sub_pos.mpr ha₁)
      rw [abs_of_neg hmneg] at hzle
      rw [abs_of_neg huneg, abs_lt]
      obtain ⟨hl, hh⟩ := abs_le.mp hzle
      have hlt := (show b m ≤ b z by linarith).lt_of_ne hzb.symm
      constructor <;> linarith [mul_neg_of_pos_of_neg ha huneg]
    · have hupos : 0 < u := div_pos hmpos (sub_pos.mpr ha₁)
      rw [abs_of_pos hmpos] at hzle
      rw [abs_of_pos hupos, abs_lt]
      obtain ⟨hl, hh⟩ := abs_le.mp hzle
      have hlt := hh.lt_of_ne hzb
      constructor <;> linarith [mul_pos ha hupos]
  · -- Now all offsets are negative. The most negative one meets the lower endpoint first.
    have hneg (z : ℝ) (hz : z ∈ T) : b z < 0 := by
      linarith [(abs_lt.mp (hsmall z hz)).2, mul_le_mul_of_nonneg_right ha₁ hr]
    let u := -b m / (1 + a)
    have hu : u * (1 + a) = -b m := div_mul_cancel₀ _ (by positivity)
    have hupos : 0 < u := div_pos (neg_pos.mpr (hneg m hm)) (by positivity)
    have hur : u < r := by
      apply (div_lt_iff₀ (by positivity : 0 < 1 + a)).mpr
      linarith [(abs_lt.mp (hsmall m hm)).1]
    refine ⟨u, .inr (by linarith), fun z hz hne ↦ sq_lt_sq.mpr ?_⟩
    have hzle := hmax z hz
    rw [abs_of_neg (hneg m hm), abs_of_neg (hneg z hz)] at hzle
    have hlt := (neg_le_neg_iff.mp hzle).lt_of_ne (hb.ne hne).symm
    rw [abs_of_pos hupos, abs_lt]
    exact ⟨by linarith, by linarith [(abs_lt.mp (hsmall z hz)).2,
      mul_le_mul_of_nonneg_left hur.le (sub_nonneg.mpr ha₁)]⟩

private theorem exists_single_negative_radicand (K : IntermediateField ℚ ℝ)
    {r a u m : ℝ} {b : ℝ → ℝ} {T : Finset ℝ} (hr : Transcendental K r) (hm₀ : b m ≠ 0)
    (hroot : a * u + b m = u ∨ a * u + b m = -u)
    (hother : ∀ z ∈ T, z ≠ m → (a * u + b z) ^ 2 < u ^ 2) :
    ∃ t : ℝ, Transcendental K t ∧ t ^ 2 < (a * t + b m) ^ 2 ∧
      ∀ z ∈ T, z ≠ m → (a * t + b z) ^ 2 < t ^ 2 := by
  classical
  let D (v : ℝ) := (1 - a ^ 2) * (v + u) - 2 * a * b m
  have hD : D u ≠ 0 := by
    dsimp only [D]
    intro he
    apply hm₀
    rcases hroot with h | h
    · linear_combination he / 2 + (a + 1) * h
    · linear_combination -he / 2 + (1 - a) * h
  have hfact (v : ℝ) : v ^ 2 - (a * v + b m) ^ 2 = (v - u) * D v := by
    dsimp only [D]
    linear_combination -(sq_eq_sq_iff_eq_or_eq_neg.mpr hroot)
  have hnear : ∀ᶠ v in 𝓝 u, ∀ z ∈ T.erase m, (a * v + b z) ^ 2 < v ^ 2 := by
    apply (T.erase m).eventually_all.mpr
    intro z hz
    obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (hother z hz hne)
  have hcont : ContinuousAt D u := by dsimp only [D]; fun_prop
  rcases lt_or_gt_of_ne hD with hneg | hpos
  · obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp
      (hnear.and (hcont.eventually_lt continuousAt_const hneg))
    obtain ⟨t, ht₁, ht₂, ht⟩ := exists_transcendental_between K hr (lt_add_of_pos_right u hε)
    obtain ⟨h₁, h₂⟩ := h (y := t) (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁)]; linarith)
    refine ⟨t, ht, sub_neg.mp ?_, fun z hz hne ↦ h₁ z (Finset.mem_erase.mpr ⟨hne, hz⟩)⟩
    rw [hfact]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr ht₁) h₂
  · obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp
      (hnear.and (continuousAt_const.eventually_lt hcont hpos))
    obtain ⟨t, ht₁, ht₂, ht⟩ := exists_transcendental_between K hr (sub_lt_self u hε)
    obtain ⟨h₁, h₂⟩ := h (y := t) (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₂)]; linarith)
    refine ⟨t, ht, sub_neg.mp ?_, fun z hz hne ↦ h₁ z (Finset.mem_erase.mpr ⟨hne, hz⟩)⟩
    rw [hfact]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr ht₂) h₂

private theorem isAlgebraic_of_radical_relation {r a : ℝ} {b : ℝ → ℝ} {T : Finset ℝ}
    {q : ℝ → ℚ} (hr : 0 ≤ r) (ha : 0 < a) (ha' : IsAlgebraic ℚ a)
    (hb : Function.Injective b) (hb' : ∀ z ∈ T, IsAlgebraic ℚ (b z))
    (hsq : ∀ z ∈ T, (a * r + b z) ^ 2 = z ^ 2) (hlt : ∀ z ∈ T, z ^ 2 < r ^ 2)
    (hq₀ : ∀ z ∈ T, q z ≠ 0) (hq : ∑ z ∈ T, q z = 1)
    (hcomb : IsAlgebraic ℚ (∑ z ∈ T, (q z : ℝ) * √(r ^ 2 - z ^ 2))) :
    IsAlgebraic ℚ r := by
  classical
  have hT : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hq
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image T (fun z ↦ |b z|) hT
  by_cases hm₀ : b m = 0
  · -- Every offset vanishes, so there is just one term.
    have hsingle : T = {m} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hm, fun z hz ↦ hb ?_⟩
      have h := hmax z hz
      rw [hm₀, abs_zero, abs_nonpos_iff] at h
      exact h.trans hm₀.symm
    rw [hsingle, Finset.sum_singleton] at hq hcomb
    rw [hq, Rat.cast_one, one_mul] at hcomb
    have hw := hcomb.pow 2
    rw [Real.sq_sqrt (sub_nonneg.mpr (hlt m hm).le)] at hw
    have he : r ^ 2 - m ^ 2 = (1 - a ^ 2) * r ^ 2 := by
      rw [← hsq m hm, hm₀, add_zero, mul_pow]
      ring
    have hne : 1 - a ^ 2 ≠ 0 := fun h ↦ (sub_pos.mpr (hlt m hm)).ne' (by
      rw [he, h, zero_mul])
    rw [he] at hw
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using
      (isAlgebraic_one.sub (ha'.pow 2)).inv.mul hw
  have habs (z : ℝ) (hz : z ∈ T) : |a * r + b z| < r := by
    simpa only [abs_of_nonneg hr] using sq_lt_sq.mp ((hsq z hz).trans_lt (hlt z hz))
  obtain ⟨u, hroot, hother⟩ := exists_single_affine_boundary ha hr hb hm hm₀ hmax habs
  let K := algebraicClosure ℚ ℝ
  by_contra hr'
  have hrK : Transcendental K r := Transcendental.algebraicClosure hr'
  obtain ⟨t, ht, hneg, hpos⟩ := exists_single_negative_radicand K hrK hm₀ hroot hother
  obtain ⟨L, hLK, hL⟩ := exists_polynomial_radical_separator K hrK ht
  have hL_sqrt (z : ℝ) (hz : z ∈ T) :
      L (√(r ^ 2 - z ^ 2)) = 0 ↔ 0 ≤ t ^ 2 - (a * t + b z) ^ 2 := by
    let P : Polynomial K := X ^ 2 - (C ⟨a, mem_algebraicClosure_iff.mpr ha'⟩ * X +
      C ⟨b z, mem_algebraicClosure_iff.mpr (hb' z hz)⟩) ^ 2
    have heval (v : ℝ) : aeval v P = v ^ 2 - (a * v + b z) ^ 2 := by simp [P]
    have heval_r : aeval r P = r ^ 2 - z ^ 2 := by rw [heval, hsq z hz]
    have hP : 0 ≤ aeval r P := by rw [heval_r]; exact sub_nonneg.mpr (hlt z hz).le
    simpa only [heval_r, heval t] using hL P hP
  have hsum : ∑ z ∈ T, (q z : ℝ) * L (√(r ^ 2 - z ^ 2)) = 0 := by
    simp only [← Rat.smul_def, ← map_smul, ← map_sum]
    apply hLK
    simp only [Rat.smul_def]
    exact mem_algebraicClosure_iff.mpr hcomb
  rw [Finset.sum_eq_single m (fun z hz hne ↦ ?_) (fun h ↦ (h hm).elim)] at hsum
  · exact (sub_neg.mpr hneg).not_ge ((hL_sqrt m hm).mp
      ((mul_eq_zero.mp hsum).resolve_left (Rat.cast_ne_zero.mpr (hq₀ m hm))))
  · rw [(hL_sqrt z hz).mpr (sub_nonneg.mpr (hpos z hz hne).le), mul_zero]

/-- Suppose the signed heights are affine in the radius with a common nonzero algebraic
slope and algebraic offsets. An algebraic rational affine combination of their positive
half-widths forces the radius to be algebraic, even when the combination is zero. -/
theorem isAlgebraic_of_affine_heights {r A : ℝ} {S : Finset ℝ} {q : ℝ → ℚ}
    (hr : 0 ≤ r) (hA₀ : A ≠ 0) (hA : IsAlgebraic ℚ A)
    (hb : ∀ z ∈ S, IsAlgebraic ℚ (z - A * r)) (hlt : ∀ z ∈ S, z ^ 2 < r ^ 2)
    (hq : ∑ z ∈ S, q z = 1)
    (hcomb : IsAlgebraic ℚ (∑ z ∈ S, (q z : ℝ) * √(r ^ 2 - z ^ 2))) :
    IsAlgebraic ℚ r := by
  classical
  let T := S.filter fun z ↦ q z ≠ 0
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hq₀ : ∀ z ∈ T, q z ≠ 0 := fun _ hz ↦ (Finset.mem_filter.mp hz).2
  have hq' : ∑ z ∈ T, q z = 1 := by simpa only [T, Finset.sum_filter_ne_zero] using hq
  have hc : IsAlgebraic ℚ (∑ z ∈ T, (q z : ℝ) * √(r ^ 2 - z ^ 2)) := by
    rwa [Finset.sum_subset hTS (fun z hz hzT ↦ ?_)]
    have hqz : q z = 0 := by simpa [T, hz] using hzT
    simp [hqz]
  rcases lt_or_gt_of_ne hA₀ with h | h
  · refine isAlgebraic_of_radical_relation (b := fun z ↦ -(z - A * r)) hr
      (neg_pos.mpr h) hA.neg (fun _ _ he ↦ by simpa using he)
      (fun z hz ↦ (hb z (hTS hz)).neg) (fun z _ ↦ ?_)
      (fun z hz ↦ hlt z (hTS hz)) hq₀ hq' hc
    ring
  · exact isAlgebraic_of_radical_relation (b := fun z ↦ z - A * r) hr h hA
      (fun _ _ he ↦ by simpa using he) (fun z hz ↦ hb z (hTS hz))
      (fun z _ ↦ by rw [add_sub_cancel]) (fun z hz ↦ hlt z (hTS hz)) hq₀ hq' hc

/-- One signed height affine in the critical radius with real algebraic coefficients
suffices for algebraicity on an infinite critical parallel slice walk. -/
theorem isAlgebraic_criticalRadius_of_affine_slice_height {n : ℕ} (hn : n ≠ 0)
    {p V : ℂ} (hV : ‖V‖ = 1) {a c : ℕ → ℂ} (hinf : (range a).Infinite)
    (hcenter : ∀ i, c i ∈ ({leftCenter, rightCenter} : Set ℂ))
    (hactive : ∀ i, dist p (a i) ≤ criticalRadius n)
    (hstep : ∀ i, ∃ k : ℕ,
      exp (-(2 * π * I / n)) ^ k * (a (i + 1) - a i) = c (i + 1) - c i)
    (hf : (range fun i ↦ ((a i - p) / V).im).Finite) (j : ℕ)
    {A : ℝ} (hA : IsAlgebraic ℚ A)
    (hj : IsAlgebraic ℚ (((a j - p) / V).im - A * criticalRadius n)) :
    IsAlgebraic ℚ (criticalRadius n) := by
  by_cases hA₀ : A = 0
  · rw [hA₀, zero_mul, sub_zero] at hj
    exact (isAlgebraic_criticalRadius_iff_isAlgebraic_slice_height hn hV hinf hcenter
      hactive hstep hf j).mpr hj
  obtain ⟨S, q, hS, hq, hcomb⟩ :=
    exists_isAlgebraic_affine_boundary_slice_width_of_parallel_slices hn hV hinf
      hcenter hactive hstep hf
  have hVa := isAlgebraic_direction_of_parallel_slices hn hV hinf hcenter hstep hf
  refine isAlgebraic_of_affine_heights (dist_nonneg.trans (hactive 0)) hA₀ hA
    (fun z hz ↦ ?_) (fun z hz ↦ (hS z hz).2) hq hcomb
  obtain ⟨i, hi, -⟩ := ((hS z hz).1 1 zero_lt_one).exists
  rw [← hi]
  simpa only [sub_add_sub_cancel] using
    (isAlgebraic_sub_slice_heights (p := p) hn hVa hcenter hstep i j).add hj

end TDCSG.CriticalRadius
