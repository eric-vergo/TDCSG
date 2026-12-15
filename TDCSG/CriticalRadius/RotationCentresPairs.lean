/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.RotationCentresBasic
public import TDCSG.CriticalRadius.SturmianScaleHolonomy
import TDCSG.Family.SpinReturnChord

/-!
# Short translations from two legal rotations

At a legal centre the span of short shifts is invariant under the real
trace. For two centres with equal factor it suffices to keep five shifts.
Their sum of lengths controls placement independently of the lengths of
the rotation words.
-/

@[expose] public noncomputable section

namespace TDCSG.CriticalRadius.RotationCentres

open Set Submodule Complex Family Sturmian QuarticTracks CubicRank

variable {n : ℕ} {r s δ ε a : ℝ} {p q u v : ℂ}

/-- Prepend the inverse loop to rotate a shift without changing its cutoff. -/
theorem mul_mem_shifts (hn : n ≠ 0) (hp : p ∈ sites n r u)
    (hv : v ∈ shifts n n r p δ) : u * v ∈ shifts n n r p δ := by
  obtain ⟨hle, hf⟩ := (Scale.mem_shifts_iff hn).mp hv
  have hi := mem_frameEndpoints_symm hn (show p ∈ frameEndpoints n r p u from hp)
  have ht := hf.prepend hn ((mem_frameEndpoints_iff_reachableFrame hn).mp hi) (by simp)
  rw [Scale.mem_shifts_iff hn, norm_mul, norm_eq_one_of_pow_eq_one (pow_eq_one hn hp) hn, one_mul]
  exact ⟨hle, by simpa [div_eq_mul_inv, mul_comm] using ht⟩

/-- The short-shift space at a centre is stable under multiplication by the trace. -/
theorem trace_smul_mem (hn : n ≠ 0) (hp : p ∈ sites n r u)
    (hv : v ∈ Scale.space n r p δ) : (2 * u.re) • v ∈ Scale.space n r p δ := by
  have hi : p ∈ sites n r u⁻¹ := mem_frameEndpoints_symm hn hp
  have he : ((2 * u.re : ℝ) : ℂ) = u + u⁻¹ := by
    rw [inv_eq_conj (norm_eq_one_of_pow_eq_one (pow_eq_one hn hp) hn), add_conj]
  rw [real_smul, he]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rw [add_mul]
    exact add_mem (subset_span (mul_mem_shifts hn hp hx)) (subset_span (mul_mem_shifts hn hi hx))
  | zero => simp
  | add x y _ _ ihx ihy => rw [mul_add]; exact add_mem ihx ihy
  | smul b x _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ b ih

private theorem trace_mem (hn : n ≠ 0) (hp : p ∈ sites n r u) :
    ((2 * u.re : ℝ) : ℂ) ∈ cyclotomicField n := by
  have h := (mem_frameEndpoints_iff_reachableFrame hn).mp
    (show p ∈ frameEndpoints n r p u from hp)
  have hk : u ∈ cyclotomicField n := h.mem_cyclotomicField_fst
  rw [← add_conj, ← inv_eq_conj (norm_eq_one_of_pow_eq_one (pow_eq_one hn hp) hn)]
  exact add_mem hk (inv_mem hk)

private theorem five_shifts (hn : n ≠ 0) (hp : p ∈ sites n r u)
    (hv : v ∈ shifts n n r p δ) (hv₀ : v ≠ 0) :
    ∃ T : Finset ℂ, (T : Set ℂ) ⊆ shifts n n r p δ ∧ T.card ≤ 5 ∧
      HasTriple (2 * u.re) (span ℚ (T : Set ℂ)) := by
  classical
  have hi : p ∈ sites n r u⁻¹ := mem_frameEndpoints_symm hn hp
  have h₁ := mul_mem_shifts hn hp hv
  have h₂ := mul_mem_shifts hn hi hv
  let T : Finset ℂ := {v, u * v, u⁻¹ * v, u * (u * v), u⁻¹ * (u⁻¹ * v)}
  have ht : (T : Set ℂ) ⊆ shifts n n r p δ := by
    simp only [T, Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
    exact ⟨hv, h₁, h₂, mul_mem_shifts hn hp h₁, mul_mem_shifts hn hi h₂⟩
  let V := span ℚ (T : Set ℂ)
  have hm : v ∈ V := subset_span (by simp [T])
  have hu := norm_eq_one_of_pow_eq_one (pow_eq_one hn hp) hn
  have hu₀ := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have he : ((2 * u.re : ℝ) : ℂ) = u + u⁻¹ := by rw [inv_eq_conj hu, add_conj]
  refine ⟨T, ht, Finset.card_le_five, v, hm, hv₀, ?_, ?_⟩
  · rw [real_smul, he, add_mul]
    exact add_mem (subset_span (by simp [T])) (subset_span (by simp [T]))
  · rw [real_smul, real_smul, he, add_mul, add_mul, mul_add, mul_add,
      mul_inv_cancel_left₀ hu₀, inv_mul_cancel_left₀ hu₀]
    exact add_mem (add_mem (subset_span (by simp [T])) hm)
      (add_mem hm (subset_span (by simp [T])))

/-- The two centres furnish at most five shifts. Their rational span contains
a nonzero vector, its trace multiple and its squared-trace multiple. -/
theorem generators (hn : n ≠ 0) (hu : u ≠ 1) (hp : p ∈ sites n r u)
    (hq : q ∈ sites n r u) (hne : p ≠ q) :
    ∃ T : Finset ℂ, (T : Set ℂ) ⊆ shifts n n (r + dist p q) p (‖1 - u‖ * dist p q) ∧
      T.card ≤ 5 ∧ HasTriple (2 * u.re) (span ℚ (T : Set ℂ)) := by
  have hnorm := norm_eq_one_of_pow_eq_one (pow_eq_one hn hp) hn
  apply five_shifts hn (mono (le_add_of_nonneg_right dist_nonneg) hp)
    (v := (1 - u) * (q - p) / u)
  · refine (Scale.mem_shifts_iff hn).mpr ⟨?_, frameShift hn hp hq⟩
    rw [norm_div, norm_mul, hnorm, div_one, ← dist_eq_norm q p, dist_comm q p]
  · exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu.symm) (sub_ne_zero.mpr hne.symm))
      (norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero))

/-- At sextic orders two centres of the same factor give a full line over
the real cubic subfield, at the cutoff of the initial shift. -/
theorem line_of_pair (hn : 3 ≤ n) (hd : n.totient = 6) (hu : u ^ 12 ≠ 1)
    (hp : p ∈ sites n r u) (hq : q ∈ sites n r u) (hne : p ≠ q)
    (hδ : ‖1 - u‖ * dist p q ≤ δ) (hs : r + dist p q ≤ s) :
    Line n (Scale.space n s p δ) := by
  have hn₀ : n ≠ 0 := by omega
  have hi := irrational_two_mul_re_of_pow_eq_one_of_pow_twelve_ne_one hn₀ (pow_eq_one hn₀ hp) hu
  obtain ⟨T, ht, -, htr⟩ := generators hn₀ (fun h ↦ hu (by rw [h, one_pow])) hp hq hne
  apply ((hasTriple_iff_line hn hd hi (trace_mem hn₀ hp)).mp htr).mono
  apply span_mono
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := (Scale.mem_shifts_iff hn₀).mp (ht hx)
  exact (Scale.mem_shifts_iff hn₀).mpr ⟨hx₁.trans hδ, hx₂.mono hs⟩

/-- Arbitrarily small all-phase placements with the prescribed base point.
The words and displacement may depend on the cutoff, but are fixed across phases. -/
def Anchored (n : ℕ) (s : ℝ) (p : ℂ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ (d : ℂ) (w : Bool → List Letter), d ≠ 0 ∧ ‖d‖ < ε ∧
    ∀ x, Tracks n s w (bit a x) (fun i ↦ p + site d a x i)

/-- At phase zero the track starts at the specified base. Every neighborhood
of the base contains infinitely many orbit points. -/
theorem Anchored.infinite_ball (h : Anchored n s p a) (hε : 0 < ε) :
    (orbit n n s s p ∩ Metric.ball p ε).Infinite := by
  obtain ⟨d, w, -, hd, hw⟩ := h ε hε
  obtain ⟨-, step, hi⟩ := hw 0
  apply hi.mono
  rintro _ ⟨i, rfl⟩
  constructor
  · induction i with
    | zero => simpa [site] using mem_orbit_self n n s s p
    | succ i ih => rw [step]; exact applyWord_mem_orbit _ ih
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, site, norm_smul,
      Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le).trans_lt hd

/-- Discard the displacement and the base. -/
theorem Anchored.supports (h : Anchored n s p a) : Scale.Supports n a s := by
  obtain ⟨d, w, -, -, hw⟩ := h 1 one_pos
  exact ⟨w, fun x ↦ ⟨_, hw x⟩⟩

theorem Anchored.mono (h : Anchored n r p a) (hrs : r ≤ s) : Anchored n s p a := by
  intro ε hε
  obtain ⟨d, w, hd, hl, hw⟩ := h ε hε
  refine ⟨d, w, hd, hl, fun x ↦ ⟨fun i ↦ ((hw x).1 i).mono hrs, ?_, (hw x).2.2⟩⟩
  intro i
  rw [(hw x).2.1 i, IntervalWalk.applyWord_eq_globalWord_of_valid ((hw x).1 i),
    IntervalWalk.applyWord_eq_globalWord_of_valid (((hw x).1 i).mono hrs)]

private theorem anchored_of_triple (hn : n ≠ 0) (ha : Irrational a) (ha' : a ∈ Ioo 0 1)
    {T : Finset ℂ} (ht : (T : Set ℂ) ⊆ shifts n n r p δ) (hc : T.card ≤ 5)
    (h : HasTriple a (span ℚ (T : Set ℂ))) (hδ : 0 ≤ δ)
    (hs₀ : 0 ≤ s) (hs : r + 5 * δ < s) : Anchored n s p a := by
  have hb : ∑ v ∈ T, ‖v‖ ≤ 5 * δ := by
    refine (T.sum_le_card_nsmul (fun v ↦ ‖v‖) δ (fun _ hv ↦ (ht hv).1)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hδ
  intro ε hε
  obtain ⟨d, hd, hd₀, hsmall, had⟩ := small_pair_of_triple ha h
    (lt_min hε (half_pos (sub_pos.mpr hs)))
  obtain ⟨hl, hs'⟩ := lt_min_iff.mp hsmall
  obtain ⟨w, hw, hc⟩ := Scale.words_of_span hn ha' ht hd had (by linarith) hs₀
  exact ⟨d, w, hd₀, hl, fun x ↦ (tracks_iff_selectedCost hn ha ha'.1 ha'.2 hs₀ w _).mpr
    ⟨p, d, hd₀, hw, hc, fun _ ↦ rfl⟩⟩

private theorem fract_triple {V : Submodule ℚ ℂ} (h : HasTriple a V) :
    HasTriple (Int.fract a) V := by
  obtain ⟨v, hv, hv₀, h₁, h₂⟩ := h
  have step {x : ℂ} (hx : x ∈ V) (ha : a • x ∈ V) : Int.fract a • x ∈ V := by
    rw [Int.fract, sub_smul, Int.cast_smul_eq_zsmul]
    exact sub_mem ha (V.smul_of_tower_mem _ hx)
  refine ⟨v, hv, hv₀, step hv h₁, step (step hv h₁) ?_⟩
  rw [smul_comm]
  exact step h₁ h₂

private theorem radius_nonneg (hu : u ≠ 1) (hp : p ∈ sites n r u)
    (hs : r + (1 + 5 * ‖1 - u‖) * dist p q < s) : 0 ≤ s := by
  have hr : 0 ≤ r := by
    rcases subset_disks hu hp with h | h <;> exact dist_nonneg.trans (Metric.mem_closedBall.mp h)
  exact le_trans (by positivity) hs.le

/-- For every order, the fractional part of the trace works as a slope
when the factor has order not dividing twelve. -/
theorem anchored_trace (hn : n ≠ 0) (hu : u ^ 12 ≠ 1)
    (hp : p ∈ sites n r u) (hq : q ∈ sites n r u) (hne : p ≠ q)
    (hs : r + (1 + 5 * ‖1 - u‖) * dist p q < s) :
    Anchored n s p (Int.fract (2 * u.re)) := by
  have hu₁ : u ≠ 1 := fun h ↦ hu (by rw [h, one_pow])
  have hirr := irrational_two_mul_re_of_pow_eq_one_of_pow_twelve_ne_one hn (pow_eq_one hn hp) hu
  have hi : Irrational (Int.fract (2 * u.re)) := hirr.sub_intCast _
  obtain ⟨T, ht, hc, htr⟩ := generators hn hu₁ hp hq hne
  exact anchored_of_triple hn hi ⟨lt_of_le_of_ne (Int.fract_nonneg _) hi.ne_zero.symm,
    Int.fract_lt_one _⟩ ht hc (fract_triple htr) (by positivity) (radius_nonneg hu₁ hp hs)
    (by linarith)

/-- At sextic orders every irrational real field slope in the open unit interval
works, at a price governed by the rotation chord and centre separation. -/
theorem anchored_of_pair (hn : 3 ≤ n) (hd : n.totient = 6) (hu : u ^ 12 ≠ 1)
    (hp : p ∈ sites n r u) (hq : q ∈ sites n r u) (hne : p ≠ q)
    (hs : r + (1 + 5 * ‖1 - u‖) * dist p q < s)
    (ha : Irrational a) (ha' : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ cyclotomicField n) :
    Anchored n s p a := by
  have hn₀ : n ≠ 0 := by omega
  have hu₁ : u ≠ 1 := fun h ↦ hu (by rw [h, one_pow])
  have hi := irrational_two_mul_re_of_pow_eq_one_of_pow_twelve_ne_one hn₀ (pow_eq_one hn₀ hp) hu
  obtain ⟨T, ht, hc, htr⟩ := generators hn₀ hu₁ hp hq hne
  have hline := (hasTriple_iff_line hn hd hi (trace_mem hn₀ hp)).mp htr
  exact anchored_of_triple hn₀ ha ha' ht hc ((hasTriple_iff_line hn hd ha hk).mpr hline)
    (by positivity) (radius_nonneg hu₁ hp hs) (by linarith)

/-- The antipodal case cannot occur, giving strict slack at eleven times
the centre separation. -/
theorem price_lt (hn : n ≠ 0) (hu : u ^ 12 ≠ 1) (hp : p ∈ sites n r u) (hne : p ≠ q) :
    r + (1 + 5 * ‖1 - u‖) * dist p q < r + 11 * dist p q := by
  have hne' : 1 + u ≠ 0 := by
    intro h
    apply hu
    rw [show u = -1 by linear_combination h]
    norm_num
  have he := parallelogram_law_with_norm ℝ (1 : ℂ) u
  rw [norm_one, norm_eq_one_of_pow_eq_one (pow_eq_one hn hp) hn] at he
  have hlt : ‖1 - u‖ < 2 := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hne')]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (by linarith) (dist_pos.mpr hne)) _

/-- A uniform all-slope bound, with arbitrarily short displacements at the first centre. -/
theorem anchored_eleven (hn : 3 ≤ n) (hd : n.totient = 6) (hu : u ^ 12 ≠ 1)
    (hp : p ∈ sites n r u) (hq : q ∈ sites n r u) (hne : p ≠ q)
    (ha : Irrational a) (ha' : a ∈ Ioo 0 1) (hk : (a : ℂ) ∈ cyclotomicField n) :
    Anchored n (r + 11 * dist p q) p a :=
  anchored_of_pair hn hd hu hp hq hne (price_lt (by omega) hu hp hne) ha ha' hk

/-- No restriction on the degree is needed for infinitude of the orbit at the first centre. -/
theorem infinite_orbit (hn : n ≠ 0) (hu : u ^ 12 ≠ 1) (hp : p ∈ sites n r u)
    (hq : q ∈ sites n r u) (hne : p ≠ q) :
    (orbit n n (r + 11 * dist p q) (r + 11 * dist p q) p).Infinite :=
  ((anchored_trace hn hu hp hq hne (price_lt hn hu hp hne)).infinite_ball one_pos).mono
    inter_subset_left

end TDCSG.CriticalRadius.RotationCentres
