/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.CriticalRadius.FrameChord
public import TDCSG.Family.FiveFrameReturn
import TDCSG.Family.ApproximateSpinReturn
import TDCSG.Family.FrameReturn
import TDCSG.Family.FrameSet
import TDCSG.Family.WideWord
import TDCSG.Family.ShiftWord
import TDCSG.Family.RepeatWord
import TDCSG.Family.SplitChordExamples
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# Local cyclotomic translations

* A return with phase α turns a short shift d into uniform translations by every short
  integer combination of d, αd, α²d, α³d at a larger radius.
* At order five the critical chord gives shifts 2E(φ−1)^k for every positive k.
  As φ−1 is a unit, all short elements of 2E ℤ[ζ] act by strict words near −E.
* Every finite subset of ℤ[ζ] therefore occurs in the orbit of −E at all sufficiently
  deep golden deflations, with the same translation word for equal directed edges.
-/

@[expose] public section

open Set Filter TDCSG.CriticalRadius TDCSG.Family
open scoped goldenRatio Topology

namespace TDCSG.Family

variable {n : ℕ} {p α d : ℂ} {R t r : ℝ}

/-- Displacements obtainable as integer combinations of the first four rotated copies of d. -/
noncomputable def fourShifts (α d : ℂ) : AddSubgroup ℂ :=
  AddSubgroup.closure (range fun i : Fin 4 ↦ α ^ (i : ℕ) * d)

/-- A sufficiently short shift and a returning phase give local translations by the
whole bounded part of their four-generator span. -/
theorem word_of_fourShifts (hn : n ≠ 0) (h : p ∈ closure (frameEndpoints n R p α))
    (ht : R < t) (hd : FrameShift n R p d) (hs : ‖d‖ < (r - t) / 16)
    {v : ℂ} (hv : v ∈ fourShifts α d) (hb : ‖v‖ ≤ (r - t) / 4) :
    ∃ w, (∀ z, globalWord n w z = z + v) ∧
      ∀ y : ℂ, ‖y‖ ≤ (r - t) / 4 → WordValid n r w (p + y) (p + y) := by
  obtain ⟨z, hz, -⟩ := Metric.mem_closure_iff.1 h 1 one_pos
  have ha : α ^ n = 1 := ((mem_frameEndpoints_iff_reachableFrame hn).1 hz).pow_fst_eq_one hn
  have hnorm := Complex.norm_eq_one_of_pow_eq_one ha hn
  have hi : (α ^ (n - 1))⁻¹ = α := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn), ha]
  obtain ⟨u, hu, hut⟩ := exists_between ht
  refine exists_word_of_mem_frameShift_closure (s := t)
    (v := fun i ↦ α ^ (i : ℕ) * d) ?_ ?_ hv hb
  · intro i
    have hp := mem_closure_frameEndpoints_pow_of_lt hn h hu ((n - 1) * i.val)
    have H := (hd.mono hu.le).inv_mul_of_mem_closure_frameEndpoints hn hp hut
    rwa [pow_mul, ← inv_pow, hi] at H
  · intro i
    simpa only [norm_mul, norm_pow, hnorm, one_pow, one_mul] using hs

/-- In an infinite orbit the starting shift can be chosen nonzero and arbitrarily small. -/
theorem exists_fourShifts_words (hp : (orbit n n R R p).Infinite)
    (h : p ∈ closure (frameEndpoints n R p α)) (ht : R < t) (hr : t < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℂ, d ≠ 0 ∧ ‖d‖ < ε ∧ ∀ v ∈ fourShifts α d, ‖v‖ ≤ (r - t) / 4 →
      ∃ w, (∀ z, globalWord n w z = z + v) ∧
        ∀ y : ℂ, ‖y‖ ≤ (r - t) / 4 → WordValid n r w (p + y) (p + y) := by
  have hn := order_ne_zero_of_nonempty ⟨R, infinite_GG_of_infinite_orbit hp⟩
  obtain ⟨d, hd, hne, hs⟩ := exists_nonzero_frameShift_norm_lt hn hp
    (lt_min hε (show 0 < (r - t) / 16 by positivity))
  exact ⟨d, hne, (lt_min_iff.mp hs).1, fun _ ↦ word_of_fourShifts hn h ht hd
    (lt_min_iff.mp hs).2⟩

end TDCSG.Family

namespace TDCSG.Five

open Cyc

local notation "E" => embed pointE
local notation "τ" => (φ - 1 : ℝ)
local notation "R" => criticalRadius 5

private def Move (x v : ℂ) : Prop :=
  ∃ w, (∀ y, globalWord 5 w y = y + v) ∧ WordValid 5 R w x x

private theorem Move.sub {x u v : ℂ} (hu : Move x u) (hv : Move (x + (u - v)) v) :
    Move x (u - v) := by
  obtain ⟨f, hf, hfv⟩ := hu
  obtain ⟨g, hg, hgv⟩ := hv
  refine ⟨f ++ g.reverse.map inverseLetter, fun y ↦ ?_, ?_⟩
  · have he := globalWord_reverse_inverse 5 g (y + (u - v))
    rwa [hg, add_assoc, sub_add_cancel, ← hf, ← globalWord_append] at he
  · refine (wordValid_append_iff _ _ _).2 ⟨hfv, ?_⟩
    rw [hf]
    have hi := wordValid_reverse_inverse hgv
    rwa [hg, add_assoc, sub_add_cancel] at hi

private theorem tau_bounds : 0 < τ ∧ τ < 1 :=
  ⟨sub_pos.mpr Real.one_lt_goldenRatio, by linarith [Real.goldenRatio_lt_two]⟩

private theorem tau_sq : τ ^ 2 = 1 - τ := by
  linear_combination Real.goldenRatio_sq

private def Pair (u : ℂ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) τ, Move (-E + t • u) u) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, Move (-E + t • u) (τ • u)

private theorem Pair.step {u : ℂ} (h : Pair u) : Pair (τ • u) := by
  constructor
  · intro t ht
    rw [smul_smul]
    exact h.2 _ ⟨mul_nonneg ht.1 tau_bounds.1.le,
      (mul_le_of_le_one_left tau_bounds.1.le (ht.2.trans tau_bounds.2.le)).trans tau_bounds.2.le⟩
  · intro t ht
    have ht' : t * τ ∈ Icc (0 : ℝ) τ :=
      ⟨mul_nonneg ht.1 tau_bounds.1.le, mul_le_of_le_one_left tau_bounds.1.le ht.2⟩
    rw [smul_smul, smul_smul, ← sq, tau_sq, sub_smul, one_smul]
    apply (h.1 _ ht').sub
    rw [add_assoc]
    convert h.2 (t * τ + (1 - τ)) ⟨by linarith [ht'.1, tau_bounds.2], by linarith [ht'.2]⟩ using 1
    module

private theorem first_pair : Pair ((2 * φ - 2) • E) := by
  let u := (2 * φ - 2) • E
  have hseg (b : ℝ) (hb : 0 ≤ b) :
      (fun t : ℝ ↦ -E + t • u) '' Icc 0 b = segment ℝ (-E) (-E + b • u) := by
    have hm := image_segment ℝ
      (AffineMap.const ℝ ℝ (-E) + (LinearMap.toSpanSingleton ℝ ℂ u).toAffineMap) 0 b
    rw [segment_eq_Icc hb] at hm
    change (fun t : ℝ ↦ -E + t • u) '' Icc 0 b = segment ℝ (-E + (0 : ℝ) • u) (-E + b • u) at hm
    simpa only [zero_smul, add_zero] using hm
  obtain ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ := five_chord_wordCovers
  constructor
  · intro t ht
    obtain ⟨w, _, hw⟩ := ha _ ((hseg τ tau_bounds.1.le) ▸ mem_image_of_mem _ ht)
    exact ⟨w, hw⟩
  · intro t ht
    have hm := (hseg 1 zero_le_one).le (mem_image_of_mem _ ht)
    rw [one_smul] at hm
    obtain ⟨w, _, hw⟩ := hb _ hm
    exact ⟨w, hw⟩

/-- The complex multiplier for the k-th golden deflation of the critical chord. -/
noncomputable def chordScale (k : ℕ) : ℂ := (τ : ℂ) ^ k * (2 * E)

theorem chordScale_ne_zero (k : ℕ) : chordScale k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr tau_bounds.1.ne'))
    (mul_ne_zero two_ne_zero embed_pointE_ne_zero)

theorem tendsto_chordScale : Tendsto chordScale atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one tau_bounds.1.le tau_bounds.2
  simpa only [Function.comp_def, Complex.ofReal_pow, Complex.ofReal_zero, zero_mul]
    using! (Complex.continuous_ofReal.continuousAt.tendsto.comp h).mul_const (2 * E)

/-- Golden deflations are actual critical translations from the negative endpoint. -/
theorem chordScale_word (k : ℕ) :
    ∃ w, (∀ z, globalWord 5 w z = z + chordScale (k + 1)) ∧ WordValid 5 R w (-E) (-E) := by
  have h : Pair (chordScale (k + 1)) := by
    induction k with
    | zero =>
      convert first_pair using 1
      simp only [chordScale, Complex.real_smul]
      push_cast
      ring
    | succ k ih =>
      convert ih.step using 1
      rw [chordScale, chordScale, Complex.real_smul, pow_succ']
      ring
  simpa only [zero_smul, add_zero] using! h.1 0 ⟨le_rfl, tau_bounds.1.le⟩

theorem chordScale_frameShift (k : ℕ) : FrameShift 5 R (-E) (chordScale (k + 1)) := by
  obtain ⟨w, hw, hv⟩ := chordScale_word k
  have h₁ : -E ∈ frameEndpoints 5 R (-E) 1 := ⟨[], trivial, by simp [globalWord]⟩
  have h₂ : -E + chordScale (k + 1) ∈ frameEndpoints 5 R (-E) 1 :=
    ⟨w, hv, fun z ↦ by rw [hw, one_mul]; abel⟩
  simpa only [add_sub_cancel_left, div_one] using frameShift_of_mem_frameEndpoints (by decide) h₁ h₂

local notation "O" => Algebra.adjoin ℤ (Singleton.singleton zeta : Set ℂ)

private theorem zeta_mem : zeta ∈ O := Algebra.subset_adjoin (mem_singleton _)

private theorem tau_mem : (τ : ℂ) ∈ O := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, ← zeta_add_zeta_pow_four]
  exact add_mem zeta_mem (pow_mem zeta_mem _)

private theorem phi_mem : (φ : ℂ) ∈ O := by
  rw [← neg_neg (φ : ℂ), ← zeta_sq_add_zeta_cube]
  exact neg_mem (add_mem (pow_mem zeta_mem _) (pow_mem zeta_mem _))

private theorem mul_mem_fourShifts {x d : ℂ} (hx : x ∈ O) : x * d ∈ fourShifts zeta d := by
  let G := fourShifts zeta d
  have gen (i : Fin 4) : zeta ^ (i : ℕ) * d ∈ G := AddSubgroup.subset_closure ⟨i, rfl⟩
  have h₀ : d ∈ G := by simpa using gen 0
  have hz (y : ℂ) (hy : y ∈ G) : zeta * y ∈ G := by
    unfold G fourShifts at hy
    induction hy using AddSubgroup.closure_induction with
    | mem y h =>
      obtain ⟨i, rfl⟩ := h
      rw [← mul_assoc, ← pow_succ']
      fin_cases i
      · exact gen 1
      · exact gen 2
      · exact gen 3
      · have he : zeta ^ 4 = -(1 + zeta + zeta ^ 2 + zeta ^ 3) :=
          eq_neg_of_add_eq_zero_right one_add_zeta_add
        change zeta ^ 4 * d ∈ G
        rw [he, neg_mul, add_mul, add_mul, add_mul, one_mul]
        exact G.neg_mem (G.add_mem (G.add_mem (G.add_mem h₀ (by simpa using gen 1))
          (gen 2)) (gen 3))
    | zero => rw [mul_zero]; exact G.zero_mem
    | add _ _ _ _ ha hb => rw [mul_add]; exact G.add_mem ha hb
    | neg _ _ ha => rw [mul_neg]; exact G.neg_mem ha
  suffices ∀ y ∈ G, x * y ∈ G from this _ h₀
  induction hx using Algebra.adjoin_induction with
  | mem x h => rw [mem_singleton_iff.mp h]; exact hz
  | algebraMap a =>
    intro y hy
    simpa only [zsmul_eq_mul, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
      using G.zsmul_mem hy a
  | add _ _ _ _ ha hb =>
    intro y hy
    rw [add_mul]
    exact G.add_mem (ha y hy) (hb y hy)
  | mul _ _ _ _ ha hb =>
    intro y hy
    rw [mul_assoc]
    exact ha _ (hb y hy)

private theorem mem_deflated_span {x : ℂ} (hx : x ∈ O) (k : ℕ) :
    2 * E * x ∈ fourShifts zeta (chordScale k) := by
  have hunit : (φ : ℂ) * (τ : ℂ) = 1 := by
    norm_cast
    linear_combination Real.goldenRatio_sq
  have he : ((φ : ℂ) ^ k * x) * chordScale k = 2 * E * x := by
    rw [chordScale, show (φ : ℂ) ^ k * x * ((τ : ℂ) ^ k * (2 * E)) =
      ((φ : ℂ) * (τ : ℂ)) ^ k * (2 * E * x) by rw [mul_pow]; ring,
      hunit, one_pow, one_mul]
  rw [← he]
  exact mul_mem_fourShifts (mul_mem (pow_mem phi_mem _) hx)

/-- The entire bounded slice of the fixed module 2E ℤ[ζ] acts by translations.
The same smaller test radius and the same ball work for all these words. -/
private theorem small_words {r ρ : ℝ} (hρ : 0 < ρ) (hr : 4 * ρ < r - R) :
    ∃ s < r, ∀ x ∈ O, ‖2 * E * x‖ ≤ ρ →
      ∃ w, (∀ z, globalWord 5 w z = z + 2 * E * x) ∧
        ∀ y : ℂ, ‖y‖ ≤ ρ → WordValid 5 s w (-E + y) (-E + y) := by
  obtain ⟨s, hs, hsr⟩ := exists_between (show R + 4 * ρ < r by linarith)
  let t := s - 4 * ρ
  have ht : R < t := by unfold t; linarith
  have he : (s - t) / 4 = ρ := by unfold t; ring
  have hsmall : ∀ᶠ k in atTop, ‖chordScale k‖ < (s - t) / 16 :=
    tendsto_chordScale.norm.eventually_lt_const (by rw [norm_zero]; linarith)
  obtain ⟨k, hk⟩ := (eventually_atTop.1 hsmall)
  refine ⟨s, hsr, fun x hx hb ↦ ?_⟩
  have hw := word_of_fourShifts (by decide : 5 ≠ 0)
    five_neg_pointE_mem_closure_frameEndpoints_zeta ht (chordScale_frameShift k)
    (hk _ (Nat.le_succ k)) (mem_deflated_span hx _) (he.symm ▸ hb)
  rwa [he] at hw

/-- One translation word works at every starting point for which both endpoints
lie in the closed ball of radius ρ about −E, whenever R + ρ < r. -/
theorem cyclotomic_lens {r ρ : ℝ} (hr : ρ < r - R) :
    ∃ s < r, ∀ x ∈ O, ∃ w, (∀ z, globalWord 5 w z = z + 2 * E * x) ∧
      ∀ y : ℂ, ‖y‖ ≤ ρ → ‖y + 2 * E * x‖ ≤ ρ → WordValid 5 s w (-E + y) (-E + y) := by
  obtain ⟨δ, hδ, hδr⟩ := exists_between (show 0 < (r - ρ - R) / 4 by linarith)
  obtain ⟨s, hs, hw⟩ := small_words hδ (show 4 * δ < r - ρ - R by linarith)
  refine ⟨s + ρ, by linarith, fun x hx ↦ ?_⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one tau_bounds.1.le tau_bounds.2
  obtain ⟨k, hk⟩ := ((ht.mul_const ‖2 * E * x‖).eventually_lt_const
    (show 0 * ‖2 * E * x‖ < δ by rwa [zero_mul])).exists
  change τ ^ k * ‖2 * E * x‖ < δ at hk
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_mul] at hk
    obtain ⟨w, hg, hv⟩ := hw x hx hk.le
    refine ⟨w, hg, fun y hy _ ↦ ?_⟩
    have h₀ := hv 0 (by simpa using hδ.le)
    rw [add_zero] at h₀
    exact (wordValid_add h₀).mono (by linarith)
  | succ k ih =>
    let a := (τ : ℂ) * x
    let b := x - a
    have ha : a ∈ O := mul_mem tau_mem hx
    have hb : b ∈ O := sub_mem hx ha
    have he : 2 * E * a = τ • (2 * E * x) := by rw [Complex.real_smul]; unfold a; ring
    have he' : 2 * E * b = (1 - τ) • (2 * E * x) := by
      unfold b
      rw [mul_sub, he]; module
    have hka : τ ^ k * ‖2 * E * a‖ < δ := by
      rw [he, norm_smul, Real.norm_of_nonneg tau_bounds.1.le, ← mul_assoc, ← pow_succ]
      exact hk
    have hkb : τ ^ k * ‖2 * E * b‖ < δ := by
      rw [he', norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr tau_bounds.2.le)]
      apply lt_of_le_of_lt _ hka
      rw [he, norm_smul, Real.norm_of_nonneg tau_bounds.1.le]
      have hτ : 1 - τ ≤ τ := by
        rw [← tau_sq, sq]
        exact mul_le_of_le_one_left tau_bounds.1.le tau_bounds.2.le
      have := tau_bounds.1
      gcongr
    obtain ⟨u, hu, hu'⟩ := ih a ha hka
    obtain ⟨v, hv, hv'⟩ := ih b hb hkb
    have hadd : 2 * E * a + 2 * E * b = 2 * E * x := by unfold b; ring
    refine ⟨u ++ v, fun z ↦ by rw [globalWord_append, hv, hu, add_assoc, hadd], ?_⟩
    intro y hy hy'
    have hm : ‖y + 2 * E * a‖ ≤ ρ := by
      rw [he, show y + τ • (2 * E * x) =
        (1 - τ) • y + τ • (y + 2 * E * x) by module]
      exact (convex_closedBall (0 : ℂ) ρ (by simpa using hy) (by simpa using hy')
        (sub_nonneg.mpr tau_bounds.2.le) tau_bounds.1.le (sub_add_cancel 1 τ) |>
        Metric.mem_closedBall.mp) |>.trans_eq' (dist_zero_right _)
    refine (wordValid_append_iff _ _ _).mpr ⟨hu' y hy hm, ?_⟩
    rw [hu, add_assoc]
    exact hv' _ hm (by rwa [add_assoc, hadd])

/-- The entire bounded slice of the fixed module 2E ℤ[ζ] acts by translations.
The same smaller test radius and the same ball work for all these words. -/
theorem cyclotomic_words {r ρ : ℝ} (hr : 2 * ρ < r - R) :
    ∃ s < r, ∀ x ∈ O, ‖2 * E * x‖ ≤ ρ →
      ∃ w, (∀ z, globalWord 5 w z = z + 2 * E * x) ∧
        ∀ y : ℂ, ‖y‖ ≤ ρ → WordValid 5 s w (-E + y) (-E + y) := by
  obtain ⟨s, hs, hw⟩ := cyclotomic_lens hr
  refine ⟨s, hs, fun x hx hb ↦ ?_⟩
  obtain ⟨w, hg, hv⟩ := hw x hx
  exact ⟨w, hg, fun y hy ↦ hv y (by linarith [norm_nonneg y])
    ((norm_add_le _ _).trans (by linarith))⟩

/-! ### Local classification

Every global word has the form ζ^k (z + 1) − 1 + 2E x with x in ℤ[ζ].
Conversely, each such affine map sending −E sufficiently near itself is realized
by a word strictly valid there. This gives an exact description of the orbit locally.
-/

private theorem letter_form (l : Letter) :
    ∃ k : ℕ, ∃ x ∈ O, ∀ z, l.glob 5 z = zeta ^ k * (z + 1) - 1 + 2 * E * x := by
  have ha : Letter.factor 5 .a = zeta ^ 4 := by
    rw [← zeta_inv, Letter.factor, Complex.exp_neg]
    rfl
  have he : E = zeta - zeta ^ 2 := by simp [pointE, embed, sub_eq_add_neg]
  cases l with
  | a =>
    refine ⟨4, 0, zero_mem _, fun z ↦ ?_⟩
    rw [Letter.glob, ha, Letter.center, leftCenter]
    ring
  | aInv =>
    refine ⟨1, 0, zero_mem _, fun z ↦ ?_⟩
    rw [Letter.glob, show Letter.factor 5 .aInv = zeta from rfl, Letter.center, leftCenter]
    ring
  | b =>
    refine ⟨4, -(zeta ^ 3), neg_mem (pow_mem zeta_mem _), fun z ↦ ?_⟩
    rw [Letter.glob, show Letter.factor 5 .b = zeta ^ 4 from ha, Letter.center, rightCenter, he]
    linear_combination -2 * zeta_pow_five
  | bInv =>
    refine ⟨1, zeta ^ 4, pow_mem zeta_mem _, fun z ↦ ?_⟩
    rw [Letter.glob, show Letter.factor 5 .bInv = zeta from rfl, Letter.center, rightCenter, he]
    linear_combination 2 * (zeta - 1) * zeta_pow_five

/-- All affine words, with no radius constraint, have a cyclotomic normal form. -/
theorem globalWord_form (w : List Letter) :
    ∃ k : ℕ, ∃ x ∈ O, ∀ z, globalWord 5 w z = zeta ^ k * (z + 1) - 1 + 2 * E * x := by
  induction w with
  | nil => exact ⟨0, 0, zero_mem _, by simp [globalWord]⟩
  | cons l w ih =>
    obtain ⟨k, x, hx, hw⟩ := ih
    obtain ⟨j, y, hy, hl⟩ := letter_form l
    refine ⟨k + j, zeta ^ k * y + x, add_mem (mul_mem (pow_mem zeta_mem _) hy) hx, fun z ↦ ?_⟩
    rw [globalWord, hw, hl, pow_add]
    ring

/-- Near zero the global translation module is exactly the set of translations
with a strictly valid word on the prescribed ball about −E. -/
theorem cyclotomic_translation_iff {r ρ : ℝ} (hr : 2 * ρ < r - R)
    {v : ℂ} (hv : ‖v‖ ≤ ρ) :
    (∃ s < r, ∃ w, (∀ z, globalWord 5 w z = z + v) ∧
      ∀ y : ℂ, ‖y‖ ≤ ρ → WordValid 5 s w (-E + y) (-E + y)) ↔ ∃ x ∈ O, v = 2 * E * x := by
  constructor
  · rintro ⟨_, _, w, hw, -⟩
    obtain ⟨k, x, hx, he⟩ := globalWord_form w
    refine ⟨x, hx, ?_⟩
    simpa only [hw, neg_add_cancel, mul_zero, zero_sub, add_right_inj] using he (-1)
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hw⟩ := cyclotomic_words hr
    exact ⟨s, hs, hw x hx hv⟩

/-- Every near return of the abstract affine group at −E has a strict representative. -/
theorem strict_word_of_near {r : ℝ} (k : ℕ) {x : ℂ} (hx : x ∈ O)
    (h : ‖(zeta ^ k * (-E + 1) - 1 + 2 * E * x) - -E‖ < r - R) :
    ∃ s < r, ∃ w, WordValid 5 s w (-E) (-E) ∧
      ∀ z, globalWord 5 w z = zeta ^ k * (z + 1) - 1 + 2 * E * x := by
  let q := zeta ^ k * (-E + 1) - 1 + 2 * E * x
  obtain ⟨ρ, hq, hr⟩ := exists_between (show ‖q - -E‖ < r - R from h)
  have hρ := (norm_nonneg _).trans_lt hq
  obtain ⟨s, hs, hw⟩ := cyclotomic_lens hr
  obtain ⟨t, ht, htr⟩ := exists_between (show R < r by linarith)
  have hp := mem_closure_frameEndpoints_pow_of_lt (by decide : 5 ≠ 0)
    five_neg_pointE_mem_closure_frameEndpoints_zeta ht k
  obtain ⟨y, ⟨u, hu, he⟩, hy⟩ := Metric.mem_closure_iff.mp hp _ (sub_pos.mpr hq)
  rw [dist_comm, dist_eq_norm] at hy
  obtain ⟨_, b, hb, hg⟩ := globalWord_form u
  have hyb : q - y = 2 * E * (x - b) := by
    have heq := (hg (-1)).symm.trans (he (-1))
    rw [neg_add_cancel, mul_zero] at heq
    unfold q
    linear_combination heq
  obtain ⟨v, hv, hv'⟩ := hw _ (sub_mem hx hb)
  refine ⟨max s t, max_lt hs htr, u ++ v, ?_, fun z ↦ ?_⟩
  · refine (wordValid_append_iff _ _ _).mpr ⟨hu.mono (le_max_right ..), ?_⟩
    rw [he, sub_self, mul_zero, zero_add]
    have hh := hv' (y - -E) (by linarith [norm_nonneg (q - -E)]) (by
      rw [← hyb, show y - -E + (q - y) = q - -E by abel]
      exact hq.le)
    rw [add_sub_cancel] at hh
    exact hh.mono (le_max_left ..)
  · rw [globalWord_append, hv, he, ← hyb]
    unfold q
    ring

/-- In a neighbourhood of −E the five phase classes describe the actual orbit exactly. -/
theorem mem_orbit_iff_cyclotomic {r : ℝ} {q : ℂ} (h : ‖q - -E‖ < r - R) :
    q ∈ orbit 5 5 r r (-E) ↔
      ∃ i : Fin 5, ∃ x ∈ O, q = zeta ^ (i : ℕ) * (-E + 1) - 1 + 2 * E * x := by
  constructor
  · rw [← image_reachableFrames_eq_orbit (by decide : 5 ≠ 0)]
    rintro ⟨f, hf, rfl⟩
    obtain ⟨w, _, hw, -⟩ := exists_word_of_reachableFrame hf
    obtain ⟨k, x, hx, he⟩ := globalWord_form w
    refine ⟨⟨k % 5, Nat.mod_lt _ (by decide)⟩, x, hx, ?_⟩
    simpa only [hw, zeta_pow_mod] using he (-E)
  · rintro ⟨i, x, hx, rfl⟩
    obtain ⟨s, hs, w, hv, hw⟩ := strict_word_of_near i.val hx h
    rw [← hw, ← IntervalWalk.applyWord_eq_globalWord_of_valid (hv.mono hs.le)]
    exact applyWord_mem_orbit _ (mem_orbit_self ..)

private theorem chordScale_mul (k : ℕ) (x : ℂ) :
    chordScale k * x = 2 * E * ((τ : ℂ) ^ k * x) := by
  unfold chordScale
  ring

/-- Uniform local translations by all sufficiently small elements of the module
occur exactly above the critical radius, even allowing closed tests in the hypothesis. -/
theorem cyclotomic_words_iff {r : ℝ} :
    (∃ ρ > 0, ∀ x ∈ O, ‖2 * E * x‖ ≤ ρ →
      ∃ w, (∀ z, globalWord 5 w z = z + 2 * E * x) ∧
        ∀ y : ℂ, ‖y‖ ≤ ρ → WordValid 5 r w (-E + y) (-E + y)) ↔ R < r := by
  constructor
  · rintro ⟨ρ, hρ, hw⟩
    by_contra! hr
    have hinf : (infiniteRadii 5).Nonempty := ⟨_, Five.infinite_GG le_rfl⟩
    obtain ⟨s, hs, δ, hδ, hd⟩ := exists_pos_le_norm_of_wide_translation_word hinf hρ
    obtain ⟨k, hk⟩ := (tendsto_chordScale.norm.eventually_lt_const
      (show ‖(0 : ℂ)‖ < min ρ δ by rw [norm_zero]; exact lt_min hρ hδ)).exists
    obtain ⟨hkρ, hkδ⟩ := lt_min_iff.mp hk
    have he : 2 * E * (τ : ℂ) ^ k = chordScale k := mul_comm _ _
    obtain ⟨w, hg, hv⟩ := hw _ (pow_mem tau_mem k) (he.symm ▸ hkρ.le)
    have hnorm : ‖(ρ : ℂ)‖ = ρ := Complex.norm_of_nonneg hρ.le
    have hdist : ρ ≤ dist (-E + 0) (-E + (ρ : ℂ)) := by
      rw [dist_add_left, dist_zero_left, hnorm]
    rw [he] at hg
    exact hkδ.not_ge (hd (hr.trans hs.le) hdist (hv 0 (by simpa using hρ.le))
      (hv _ hnorm.le) (chordScale_ne_zero k) hg)
  · intro hr
    obtain ⟨ρ, hρ, hρr⟩ := exists_between (show 0 < (r - R) / 4 by linarith)
    obtain ⟨s, hs, hw⟩ := cyclotomic_words (show 2 * ρ < r - R by linarith)
    refine ⟨ρ, hρ, fun x hx h ↦ ?_⟩
    obtain ⟨w, hg, hv⟩ := hw x hx h
    exact ⟨w, hg, fun y hy ↦ (hv y hy).mono hs.le⟩

/-- Every finite cyclotomic pattern occurs at every sufficiently deep golden deflation.
One word per directed difference works at all vertices, even for the complete graph. -/
theorem eventually_cyclotomic_patch {r : ℝ} (hr : R < r) {S : Set ℂ}
    (hS : S.Finite) (hO : S ⊆ O) :
    ∃ s < r, ∀ᶠ k : ℕ in atTop,
      (∀ x ∈ S, -E + chordScale k * x ∈ orbit 5 5 s s (-E)) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∃ w, (∀ z, globalWord 5 w z = z + chordScale k * (b - a)) ∧
        ∀ x ∈ S, WordValid 5 s w (-E + chordScale k * x) (-E + chordScale k * x) := by
  obtain ⟨ρ, hρ, hρr⟩ := exists_between (show 0 < (r - R) / 4 by linarith)
  obtain ⟨s, hs, hw⟩ := cyclotomic_words (show 2 * ρ < r - R by linarith)
  have hsmall : ∀ᶠ k : ℕ in atTop, ∀ x ∈ S, ‖chordScale k * x‖ < ρ / 2 := by
    apply hS.eventually_all.mpr
    intro x _
    exact (tendsto_chordScale.mul_const x).norm.eventually_lt_const
      (by rw [zero_mul, norm_zero]; exact half_pos hρ)
  refine ⟨s, hs, ?_⟩
  filter_upwards [hsmall] with k hk
  have hmove (x : ℂ) (hx : x ∈ O) (hb : ‖chordScale k * x‖ ≤ ρ) :
      ∃ w, (∀ z, globalWord 5 w z = z + chordScale k * x) ∧
        ∀ y : ℂ, ‖y‖ ≤ ρ → WordValid 5 s w (-E + y) (-E + y) := by
    rw [chordScale_mul] at hb ⊢
    exact hw _ (mul_mem (pow_mem tau_mem _) hx) hb
  constructor
  · intro x hx
    obtain ⟨w, hg, hv⟩ := hmove x (hO hx) (by linarith [hk x hx])
    have h₀ := hv 0 (by simpa using hρ.le)
    rw [add_zero] at h₀
    rw [← hg, ← IntervalWalk.applyWord_eq_globalWord_of_valid h₀]
    exact applyWord_mem_orbit _ (mem_orbit_self ..)
  · intro a ha b hb
    have hba : ‖chordScale k * (b - a)‖ ≤ ρ := by
      rw [mul_sub]
      exact (norm_sub_le _ _).trans (by linarith [hk a ha, hk b hb])
    obtain ⟨w, hg, hv⟩ := hmove _ (sub_mem (hO hb) (hO ha)) hba
    exact ⟨w, hg, fun x hx ↦ hv _ (by linarith [hk x hx])⟩

end TDCSG.Five

end
