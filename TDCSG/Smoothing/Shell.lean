/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Smoothing.Tails
public import TDCSG.Smoothing.Circle

/-!
# A lower bound on the population of a shell

On a shell where an injective twist has small oscillation, at most one radius
can support a small polygon. Switching centres twice produces many disjoint
large polygons.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate

namespace TDCSG.Smoothing.FiniteOnBalls

noncomputable section

variable {f g : ℝ → ℝ} {S : Set ℂ}

variable {c : ℂ} {K : ℕ} {j : ℝ}

/-- Two turns with periods at most `K` are identical if their difference
is strictly less than `1 / K²`. -/
theorem eq_of_short_periods {x y : ℝ} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hnK : n ≤ K) (hmK : m ≤ K)
    (hx : phase (n * x) = 1) (hy : phase (m * y) = 1)
    (hd : |x - y| < 1 / (K : ℝ) ^ 2) : x = y := by
  by_contra he
  have he' : (n : ℝ) * m * (x - y) ≠ 0 :=
    mul_ne_zero (by positivity) (sub_ne_zero.mpr he)
  have ha : 1 ≤ |(n : ℝ) * m * (x - y)| := by
    apply one_le_abs_of_phase_eq_one he'
    obtain ⟨a, ha⟩ := phase_eq_one_iff.mp hx
    obtain ⟨b, hb⟩ := phase_eq_one_iff.mp hy
    refine phase_eq_one_iff.mpr ⟨(m : ℤ) * a - n * b, ?_⟩
    push_cast
    rw [← ha, ← hb]
    ring
  have hp : 0 < K := hn.trans_le hnK
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n * m), mul_comm] at ha
  have hle : (n : ℝ) * m ≤ (K : ℝ) ^ 2 := by rw [sq]; gcongr
  exact ((lt_div_iff₀ (by positivity)).mp hd).not_ge
    (ha.trans (mul_le_mul_of_nonneg_left hle (abs_nonneg _)))

private theorem many_large (h : FiniteOnBalls S) (hs : Set.MapsTo (twist c f) S S)
    (hi : Set.InjOn f (Set.Ioi 0)) (hj : 10 ≤ j)
    (ho : ∀ x ∈ Set.Icc (j - 5) (j + 5), ∀ y ∈ Set.Icc (j - 5) (j + 5),
      |f x - f y| < 1 / (K : ℝ) ^ 2)
    (A : Finset ℂ) (ha : ∀ z ∈ A, z ∈ S ∧ ‖z - c‖ ∈ Set.Icc (j - 5) (j + 5))
    (hm : ∀ z ∈ A, ∀ w ∈ A, ‖z - c‖ = ‖w - c‖ → z = w ∨ z = conj w) :
    ∃ B : Finset ℝ, A.card ≤ 2 * (B.card + 1) ∧
      ∀ r ∈ B, K < (h.fiber c r).card ∧ ∃ z ∈ A, ‖z - c‖ = r := by
  let T := A.image (fun z ↦ ‖z - c‖)
  have hT : A.card ≤ 2 * T.card := by
    refine A.card_le_mul_card_image 2 fun r hr ↦ ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hr
    refine (card_le_card (t := {w, conj w}) ?_).trans card_le_two
    intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    rw [mem_insert, mem_singleton]
    exact hm z hz w hw he
  let P (r : ℝ) := K < (h.fiber c r).card
  have hsmall : (T.filter (fun r ↦ ¬ P r)).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy ↦ ?_
    obtain ⟨hx, hnx⟩ := mem_filter.mp hx
    obtain ⟨hy, hny⟩ := mem_filter.mp hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    obtain ⟨hsz, hrz⟩ := ha z hz
    obtain ⟨hsw, hrw⟩ := ha w hw
    have hzp : 0 < ‖z - c‖ := by linarith [hrz.1]
    have hwp : 0 < ‖w - c‖ := by linarith [hrw.1]
    obtain ⟨n, hn, hne, he⟩ := h.fiber_period hs hsz hzp
    obtain ⟨m, hm, hme, he'⟩ := h.fiber_period hs hsw hwp
    exact hi hzp hwp (eq_of_short_periods hn hm (hne.trans (le_of_not_gt hnx))
      (hme.trans (le_of_not_gt hny)) he he' (ho _ hrz _ hrw))
  refine ⟨T.filter P, ?_, ?_⟩
  · have he := card_filter_add_card_filter_not (s := T) P
    omega
  · intro r hr
    obtain ⟨ht, hp⟩ := mem_filter.mp hr
    exact ⟨hp, mem_image.mp ht⟩

private theorem fiber_card_three (h : FiniteOnBalls S) (hf : SmallTurns f)
    (hs : Set.MapsTo (twist c f) S S) {p : ℂ} (hp : p ∈ S) (hr : 0 < ‖p - c‖) :
    3 ≤ (h.fiber c ‖p - c‖).card := by
  by_contra! hlt
  have hle : ((h.fiber c ‖p - c‖).card : ℝ) ≤ 2 :=
    by exact_mod_cast (show (h.fiber c ‖p - c‖).card ≤ 2 by omega)
  linarith only [h.fiber_card_lower hf hs hp hr, (hf _ hr).2,
    mul_le_mul_of_nonneg_right hle (abs_nonneg (f ‖p - c‖))]

private theorem radius_gap (z : ℂ) : |‖z - 0‖ - ‖z - 1‖| ≤ 1 := by
  simpa using abs_norm_sub_norm_le (z - 0) (z - 1)

private theorem shell_card (h : FiniteOnBalls S) (j : ℝ) (B : Finset ℝ)
    (hb : ∀ r ∈ B, K < (h.fiber 0 r).card ∧ r ∈ Set.Ioc (j - 5) (j + 5)) :
    (B.card : ℝ) * K ≤ h.pairCount (j + 5) - h.pairCount (j - 5) := by
  have hsub : B.biUnion (h.fiber 0) ⊆ h.cut 0 (j + 5) \ h.cut 0 (j - 5) := by
    intro z hz
    obtain ⟨r, hr, hz⟩ := mem_biUnion.mp hz
    obtain ⟨hs, he⟩ := h.mem_fiber.mp hz
    obtain ⟨hl, hu⟩ := (hb _ hr).2
    simp only [Finset.mem_sdiff, mem_cut, he]
    exact ⟨⟨hs, hu⟩, fun h' ↦ hl.not_ge h'.2⟩
  have hd : (B : Set ℝ).PairwiseDisjoint (h.fiber 0) := by
    intro x _ y _ hne
    refine Finset.disjoint_left.mpr fun z hx hy ↦ hne ?_
    exact (h.mem_fiber.mp hx).2.symm.trans (h.mem_fiber.mp hy).2
  have hcard : B.card * K ≤ (h.cut 0 (j + 5) \ h.cut 0 (j - 5)).card := by
    refine le_trans ?_ (card_le_card hsub)
    rw [card_biUnion hd]
    simpa using (sum_le_sum (s := B) (f := fun _ ↦ K) (g := fun r ↦ (h.fiber 0 r).card)
      (fun r hr ↦ (hb _ hr).1.le))
  have hs (c : ℂ) := h.cut_mono c (show j - 5 ≤ j + 5 by linarith)
  rw [card_sdiff_of_subset (hs 0)] at hcard
  have hc := Nat.cast_le (α := ℝ) |>.mpr hcard
  rw [Nat.cast_sub (card_le_card (hs 0)), Nat.cast_mul] at hc
  unfold pairCount
  linarith only [hc, Nat.cast_le (α := ℝ) |>.mpr (card_le_card (hs 1))]

/-- A shell with sufficiently small variation on both sides contains
quadratically many pairs in the period threshold. -/
theorem shell_lower (h : FiniteOnBalls S) (hf : SmallTurns f) (_hg : SmallTurns g)
    (hs : Forward f g S) (hif : Set.InjOn f (Set.Ioi 0)) (hig : Set.InjOn g (Set.Ioi 0))
    {j : ℝ} {K : ℕ} (hj : 10 ≤ j) (hK : 6 ≤ K)
    (hof : ∀ x ∈ Set.Icc (j - 5) (j + 5), ∀ y ∈ Set.Icc (j - 5) (j + 5),
      |f x - f y| < 1 / (K : ℝ) ^ 2)
    (hog : ∀ x ∈ Set.Icc (j - 5) (j + 5), ∀ y ∈ Set.Icc (j - 5) (j + 5),
      |g x - g y| < 1 / (K : ℝ) ^ 2)
    {p : ℂ} (hp : p ∈ S) (hr : ‖p‖ ∈ Set.Icc j (j + 2)) :
    (K : ℝ) ^ 2 ≤ 4 * (h.pairCount (j + 5) - h.pairCount (j - 5)) := by
  rw [← sub_zero p] at hr
  let A := h.fiber 0 ‖p - 0‖
  have hA : 3 ≤ A.card := h.fiber_card_three hf hs.1 hp (by linarith [hr.1])
  have hrad (z : ℂ) (hz : z ∈ A) : ‖z - 1‖ ∈ Set.Icc (j - 1) (j + 3) := by
    have he := (h.mem_fiber.mp hz).2
    obtain ⟨hl, hu⟩ := abs_le.mp (radius_gap z)
    constructor <;> linarith [hr.1, hr.2]
  obtain ⟨B, hB, hb⟩ := h.many_large hs.2 hig hj hog A (by
    intro z hz
    obtain ⟨hl, hu⟩ := hrad z hz
    exact ⟨(h.mem_fiber.mp hz).1, by constructor <;> linarith⟩) (by
    intro z hz w hw he
    have he' := (h.mem_fiber.mp hz).2.trans (h.mem_fiber.mp hw).2.symm
    exact eq_or_eq_conj_of_norm_eq_of_norm_sub_one_eq (by simpa using he') he)
  obtain ⟨s, hsB⟩ := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨hsK, w, hw, he⟩ := hb s hsB
  have hs' : s ∈ Set.Icc (j - 1) (j + 3) := he ▸ hrad w hw
  have hrad' (z : ℂ) (hz : z ∈ h.fiber 1 s) : ‖z - 0‖ ∈ Set.Ioc (j - 5) (j + 5) := by
    have he' := (h.mem_fiber.mp hz).2
    obtain ⟨hl, hu⟩ := abs_le.mp (radius_gap z)
    constructor <;> linarith [hs'.1, hs'.2]
  obtain ⟨D, hD, hd⟩ := h.many_large hs.1 hif hj hof (h.fiber 1 s) (by
    intro z hz
    exact ⟨(h.mem_fiber.mp hz).1, Set.Ioc_subset_Icc_self (hrad' z hz)⟩) (by
    intro z hz w hw he
    exact eq_or_eq_conj_of_norm_eq_of_norm_sub_one_eq (by simpa using he)
      ((h.mem_fiber.mp hz).2.trans (h.mem_fiber.mp hw).2.symm))
  have hu : (D.card : ℝ) * K ≤ h.pairCount (j + 5) - h.pairCount (j - 5) := by
    refine h.shell_card j D fun r hr ↦ ?_
    obtain ⟨hk, z, hz, rfl⟩ := hd r hr
    exact ⟨hk, hrad' z hz⟩
  have hl : (K : ℝ) ≤ 4 * D.card := by exact_mod_cast (show K ≤ 4 * D.card by omega)
  linarith only [hu, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg K)]

end

end TDCSG.Smoothing.FiniteOnBalls
