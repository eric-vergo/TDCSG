/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.CubicRank
public import TDCSG.CriticalRadius.QuarticTracks
import TDCSG.CriticalRadius.Algebraicity
import TDCSG.CriticalRadius.FrameRateExamples
import TDCSG.CriticalRadius.SmallFrameRank
import TDCSG.CriticalRadius.SmallGenerators

/-!
# The sextic obstruction at the first radius

At a nonalgebraic first radius, each rational span of short shifts contains a
real cubic line or has rank at least four. Failure of the all-phase conclusion
then forces persistent rank four at every infinite critical seed.
-/

@[expose] public noncomputable section

open Set Submodule Complex Metric TDCSG.Supercritical

namespace TDCSG.CriticalRadius.Sturmian.CubicRank

open QuarticTracks ProjectionHeight
open scoped ComplexConjugate

variable {n : ℕ} {p d : ℂ} {r δ : ℝ}

private theorem frameShift_mem_shifts (hn : n ≠ 0) (hd : FrameShift n r p d)
    (hδ : ‖d‖ ≤ δ) : d ∈ shifts n n r p δ := by
  obtain ⟨u, b, hb, hd⟩ := hd
  have hu : u ≠ 0 := by
    have hp : u ^ n = 1 := hb.pow_fst_eq_one hn
    intro he
    rw [he, zero_pow hn] at hp
    exact zero_ne_one hp
  refine ⟨hδ, (u, b + u * d), ?_, (u, b), ?_, rfl, ?_⟩
  · rw [FrameRate.frames_equal hn]
    exact hd
  · rw [FrameRate.frames_equal hn]
    exact hb
  · change d = (b + u * d) / u - b / u
    rw [add_div, mul_comm u d, mul_div_cancel_right₀ d hu]
    ring

private theorem shifts_mono {δ₀ : ℝ} (hδ : δ ≤ δ₀) :
    shifts n n r p δ ⊆ shifts n n r p δ₀ :=
  fun _ hx ↦ ⟨hx.1.trans hδ, hx.2⟩

private theorem shiftSpan_le (hn : n ≠ 0) :
    span ℚ (shifts n n r p δ) ≤ (cyclotomicField n).toSubmodule := by
  simpa only [Nat.lcm_self] using (shifts_le (m := n) (n := n) (r := r) (p := p) (δ := δ)
    (by simpa only [Nat.lcm_self] using hn))

private theorem shift_size (hn : n ≠ 0) (hd : d ∈ shifts n n r p δ) :
    ∃ H, CyclotomicSize n H d := by
  simpa only [Nat.lcm_self] using shifts_size (by simpa only [Nat.lcm_self] using hn) hd

private theorem exists_nsmul_mem {D : Set ℂ} {H : AddSubgroup ℂ} (hD : D ⊆ H) {x : ℂ}
    (hx : x ∈ span ℚ D) : ∃ k : ℕ, 0 < k ∧ k • x ∈ H := by
  induction hx using span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using hD hx⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi, hx⟩ := hx
    obtain ⟨j, hj, hy⟩ := hy
    refine ⟨i * j, Nat.mul_pos hi hj, ?_⟩
    rw [smul_add, mul_smul, smul_comm i j, mul_smul]
    exact H.add_mem (H.nsmul_mem hx _) (H.nsmul_mem hy _)
  | smul q x _ hx =>
    obtain ⟨i, hi, hx⟩ := hx
    refine ⟨q.den * i, Nat.mul_pos q.den_pos hi, ?_⟩
    rw [mul_smul, smul_comm i q, ← Nat.cast_smul_eq_nsmul ℚ q.den, smul_smul,
      Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    exact H.zsmul_mem hx _

private theorem no_proper_height (hn : n ≠ 0)
    (ht : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) (hδ : 0 < δ)
    {D : Set ℂ} (hD : span ℚ (shifts n n (criticalRadius n) p δ) ≤ span ℚ D)
    {H : AddSubgroup ℂ} (h : H →+ ℤ)
    (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
    (hDH : D ⊆ H) : False := by
  have hi : (infiniteRadii n).Nonempty :=
    by_contra fun h ↦ ht (isAlgebraic_criticalRadius_of_not_nonempty h)
  obtain ⟨e, he, heδ, hnsmul⟩ :=
    exists_small_frameShift_not_torsion_mod_of_not_isAlgebraic hi ht hp hproper hδ
  obtain ⟨k, hk, hke⟩ := exists_nsmul_mem hDH
    (hD (subset_span (frameShift_mem_shifts hn he heδ.le)))
  exact hnsmul k hk hke

/-- At a nonalgebraic sextic critical radius, a short shift span of rank
below four is a full real cubic line. -/
theorem line_or_rank (hn : 3 ≤ n) (hd : n.totient = 6)
    (ht : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) (hδ : 0 < δ) :
    Line n (span ℚ (shifts n n (criticalRadius n) p δ)) ∨
      4 ≤ Module.finrank ℚ (span ℚ (shifts n n (criticalRadius n) p δ)) := by
  classical
  let S := shifts n n (criticalRadius n) p δ
  let K := (cyclotomicField n).toSubmodule
  have hn₀ : n ≠ 0 := by omega
  have hK : Module.finrank ℚ K = 6 := (finrank_cyclotomicField_of_ne_zero hn₀).trans hd
  let : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [hK]; decide)
  have hS : span ℚ S ≤ K := shiftSpan_le hn₀
  let : FiniteDimensional ℚ (span ℚ S) := finiteDimensional_of_le hS
  by_cases hbig : 4 ≤ Module.finrank ℚ (span ℚ S)
  · exact Or.inr hbig
  left
  obtain ⟨D, _, hDc, hDs, _⟩ := exists_finset_span_eq_linearIndepOn ℚ S
  have hbound : (D : Set ℂ).ncard ≤ 3 := by rw [ncard_coe_finset, hDc]; omega
  have hno {H : AddSubgroup ℂ} (h : H →+ ℤ)
      (hproper : ∀ (B : ℤ) (R : ℝ), {z : H | |h z| ≤ B ∧ ‖(z : ℂ)‖ ≤ R}.Finite)
      (hDH : (D : Set ℂ) ⊆ H) : False :=
    no_proper_height hn₀ ht hp hδ hDs.ge h hproper hDH
  have hlow : 3 ≤ Module.finrank ℚ (span ℚ S) := by
    by_contra h
    have ht : (D : Set ℂ).ncard ≤ 2 := by rw [ncard_coe_finset, hDc]; omega
    obtain ⟨H, h, hh, hDH⟩ := exists_proper_height_of_ncard_le_two D.finite_toSet ht
    exact hno h hh hDH
  rcases exists_proper_height_or_line_of_ncard_le_three D.finite_toSet hbound with
    ⟨H, h, hh, hDH⟩ | ⟨v, hv, hm⟩
  · exact (hno h hh hDH).elim
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hline : span ℚ S ≤ (span ℝ ({v} : Set ℂ)).restrictScalars ℚ := by
    rw [← hDs]
    apply span_le.mpr
    intro z hz
    have hre : ((z / v).re : ℂ) = z / v := by
      simpa only [hm z hz, ofReal_zero, zero_mul, add_zero] using Complex.re_add_im (z / v)
    exact mem_span_singleton.mpr ⟨(z / v).re, by
      rw [Complex.real_smul, hre, div_mul_cancel₀ _ hv₀]⟩
  let q := Letter.factor n .a
  let a := 2 * q.re
  have ha : Irrational a := irrational_two_mul_re_factor (by omega)
  have haK : (a : ℂ) ∈ cyclotomicField n := by
    have hq : q ∈ cyclotomicField n := IntermediateField.subset_adjoin _ _ (mem_singleton _)
    change ((2 * q.re : ℝ) : ℂ) ∈ cyclotomicField n
    rw [← Complex.add_conj, ← Complex.inv_eq_conj (Letter.norm_factor n .a)]
    exact add_mem hq (inv_mem hq)
  exact (hasTriple_iff_line hn hd ha haK).mp
    ((rankTest_of_line hn hv₀ hS haK (fun _ hx ↦ hline hx) (by omega)).triple ha.ne_zero)

/-- At every positive cutoff of every infinite critical seed at a nonalgebraic
sextic first radius, all irrational real slopes in the field have a rational pair. -/
theorem exists_pair_at_critical (hn : 3 ≤ n) (hd : n.totient = 6)
    (ht : ¬ IsAlgebraic ℚ (criticalRadius n))
    (hp : (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite) (hδ : 0 < δ)
    {a : ℝ} (ha : Irrational a) (haK : (a : ℂ) ∈ cyclotomicField n) :
    ∃ x ∈ span ℚ (shifts n n (criticalRadius n) p δ), x ≠ 0 ∧
      a • x ∈ span ℚ (shifts n n (criticalRadius n) p δ) := by
  rcases line_or_rank hn hd ht hp hδ with ⟨x, hx, hx₀, hm⟩ | hdim
  · exact ⟨x, hx, hx₀, hm a haK⟩
  · exact exists_pair_of_rank (by omega) hd (shiftSpan_le (by omega)) haK ha.ne_zero hdim

/-- Every irrational rotation-field slope strictly between zero and one has
all-phase placement infimum equal to the first radius. -/
def Placement (n : ℕ) : Prop :=
  ∀ a : ℝ, Irrational a → a ∈ Ioo 0 1 → (a : ℂ) ∈ cyclotomicField n →
    IsGLB {r : ℝ | ∃ w, ∀ x, ∃ z, Tracks n r w (bit a x) z} (firstRadius n n)

/-- A sextic first radius is algebraic, is the all-phase placement infimum
for every irrational real field slope, or has an eventual rank-four obstruction
at every infinite critical seed. The gap at the largest cutoff bounds the paired
shifts at every smaller cutoff as well. -/
theorem firstRadius_trichotomy (hn : 3 ≤ n) (hd : n.totient = 6) :
    IsAlgebraic ℚ (firstRadius n n) ∨ Placement n ∨
      ∀ p : ℂ, (orbit n n (criticalRadius n) (criticalRadius n) p).Infinite →
        ∃ δ₀ > (0 : ℝ),
          (∀ δ ∈ Ioc 0 δ₀, let S := shifts n n (criticalRadius n) p δ
            Module.finrank ℚ (span ℚ S) = 4 ∧ ¬ Line n (span ℚ S)) ∧
          ∀ a : ℝ, Irrational a → Gap (shifts n n (criticalRadius n) p δ₀) a := by
  rw [firstRadius_eq_criticalRadius]
  by_cases ht : IsAlgebraic ℚ (criticalRadius n)
  · exact Or.inl ht
  right
  by_cases he : Placement n
  · exact Or.inl he
  right
  intro p hp
  let S (δ : ℝ) := shifts n n (criticalRadius n) p δ
  obtain ⟨δ₀, hδ₀, hline, hrank⟩ :
      ∃ δ₀ > (0 : ℝ), ¬ Line n (span ℚ (S δ₀)) ∧ Module.finrank ℚ (span ℚ (S δ₀)) < 5 := by
    by_contra h
    apply he
    intro a ha ha' haK
    rw [firstRadius_eq_criticalRadius]
    apply equal_of_triple (p := p) (by omega) ha ha'
    intro δ hδ
    by_cases hl : Line n (span ℚ (S δ))
    · exact (hasTriple_iff_line hn hd ha haK).mpr hl
    · have hb : 5 ≤ Module.finrank ℚ (span ℚ (S δ)) :=
        le_of_not_gt fun hlt ↦ h ⟨δ, hδ, hl, hlt⟩
      exact (rankTest_of_degree (by omega) (shiftSpan_le (by omega)) haK
        (show 2 * n.totient < 3 * Module.finrank ℚ (span ℚ (S δ)) by omega)).triple ha.ne_zero
  have hsize : ∀ x ∈ S δ₀, ∃ H, CyclotomicSize n H x :=
    fun _ hz ↦ shift_size (by omega) hz
  refine ⟨δ₀, hδ₀, ?_, fun a ha ↦ ?_⟩
  swap
  · by_cases haK : (a : ℂ) ∈ cyclotomicField n
    · exact (gap_iff_not_line hn hd hsize ha haK).mpr hline
    · exact gap_of_not_mem_field hsize haK
  intro δ hδ
  change Module.finrank ℚ (span ℚ (S δ)) = 4 ∧ ¬ Line n (span ℚ (S δ))
  have hle : span ℚ (S δ) ≤ span ℚ (S δ₀) := span_mono (shifts_mono hδ.2)
  have hl : ¬ Line n (span ℚ (S δ)) := fun h ↦ hline (h.mono hle)
  have hlo : 4 ≤ Module.finrank ℚ (span ℚ (S δ)) :=
    (line_or_rank hn hd ht hp hδ.1).resolve_left hl
  have hK : Module.finrank ℚ (cyclotomicField n).toSubmodule = 6 :=
    (finrank_cyclotomicField_of_ne_zero (by omega)).trans hd
  let : FiniteDimensional ℚ (cyclotomicField n).toSubmodule :=
    Module.finite_of_finrank_pos (by rw [hK]; decide)
  let : FiniteDimensional ℚ (span ℚ (S δ₀)) :=
    finiteDimensional_of_le (shiftSpan_le (by omega))
  have hhi := Submodule.finrank_mono hle
  exact ⟨by omega, hl⟩

end TDCSG.CriticalRadius.Sturmian.CubicRank
