/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.MaskEqualWalk
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Joint shifts and a sharp inverse bound

For two nested sets of consecutive sizes, at least one of the smaller
sets (original or translated) escapes the opposite larger set. This
strengthens the single-set second-difference estimate.
-/

namespace TDCSG.Walls.MaskEqual

open Finset

private noncomputable def loss (t : ℝ) := (2 * t ^ 3 + t ^ 2 - t - 4) / 16

private theorem select_size {r : ℝ} (hr : 1 ≤ r) :
    (1 ≤ (2 - r) * r ^ 2 ∧ r < 2) ∨
      ∃ n : ℕ, 3 ≤ n ∧ r < n ∧ loss n ≤ (n - r) * r ^ 2 := by
  by_cases h : r ≤ 29 / 18
  · left
    refine ⟨?_, by linarith⟩
    have hp : 0 ≤ 1 + r - r ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r + 11 / 18 by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) hp]
  right
  let n := ⌊3 * r / 2 + 1 / 2⌋₊
  let m := max 3 n
  have hn : (n : ℝ) ≤ 3 * r / 2 + 1 / 2 := Nat.floor_le (by linarith)
  have hn' : 3 * r / 2 + 1 / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : 3 ≤ m := le_max_left ..
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (n : ℝ) ≤ m := Nat.cast_le.mpr (le_max_right ..)
  refine ⟨m, hm, by linarith, ?_⟩
  let s := 3 * r - 2 * m
  have hs : s ≤ 1 := by unfold s; linarith
  have hs₃ : s ^ 3 ≤ 1 := by
    have hp : 0 ≤ s ^ 2 + s + 1 := by nlinarith [sq_nonneg (s + 1 / 2)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) hp]
  by_cases hm3 : m = 3
  · have he : (m : ℝ) = 3 := by exact_mod_cast hm3
    have hs' : -(7 / 6) ≤ s := by unfold s; linarith
    have hs₂ : s ^ 2 ≤ (7 / 6) ^ 2 := by nlinarith
    unfold s at hs₂ hs₃
    unfold loss
    rw [he] at hs₂ hs₃ ⊢
    linarith only [hs₂, hs₃]
  have he : m = n := by unfold m at *; omega
  have hs' : -1 ≤ s := by unfold s; rw [he]; linarith
  have hs₂ : s ^ 2 ≤ 1 := by nlinarith
  have hpoly : loss m ≤ (4 * (m : ℝ) ^ 3 - 3 * m - 1) / 27 := by
    unfold loss
    have ht : 0 ≤ (m : ℝ) - 3 := by linarith
    linarith only [ht, sq_nonneg ((m : ℝ) - 3), pow_nonneg ht 3]
  apply hpoly.trans
  have h₂ := mul_le_mul_of_nonneg_left hs₂ (show 0 ≤ (m : ℝ) by positivity)
  unfold s at h₂ hs₃
  linarith only [h₂, hs₃]

private theorem optimize {p M d : ℝ} {S : ℕ → ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hM : ∀ n, S n ≤ M) (hzero : S 0 = 0) (hone : p ≤ S 1)
    (hs : ∀ n : ℕ, 2 * S (n + 1) ≤ S n + S (n + 2) + (n + 1 : ℝ) * d)
    (hpairs : ∀ n : ℕ, S (n + 1) + S (n + 2) ≤ S n + S (n + 3) + (3 * n + 5 : ℝ) * d / 2) :
    p ^ 3 ≤ d * M ^ 2 := by
  have h₁ : 2 * p ≤ S 2 + d := by simpa [hzero] using
    (show 2 * p ≤ S 0 + S (0 + 2) + ((0 : ℕ) + 1 : ℝ) * d by linarith [hs 0])
  have h₂ : 3 * p ≤ S 3 + 7 / 2 * d := by
    have h := hpairs 0
    norm_num [hzero] at h
    linarith only [hone, h, h₁]
  have hdiff (k : ℕ) : p ≤ S (k + 1) - S k + (3 * (k : ℝ) ^ 2 + 4 * k + 1) * d / 8 := by
    induction k using Nat.twoStepInduction with
    | zero => norm_num [hzero]; linarith
    | one => norm_num; have h := hs 0; norm_num [hzero] at h; linarith
    | more k ih _ =>
      push_cast
      linarith only [ih, hpairs k]
  have hsum (k : ℕ) : (k + 3 : ℝ) * p ≤ S (k + 3) + loss (k + 3) * d := by
    induction k with
    | zero => norm_num [loss]; linarith only [h₂]
    | succ k ih =>
      have h := hdiff (k + 3)
      unfold loss at *
      push_cast at *
      linarith only [ih, h]
  have hrat : 1 ≤ M / p := (one_le_div hp).mpr (hone.trans (hM _))
  suffices h : ∃ n : ℕ, M / p < n ∧ (n : ℝ) * p ≤
      M + ((n : ℝ) - M / p) * (M / p) ^ 2 * d by
    obtain ⟨n, hn, h⟩ := h
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
    field_simp at h ⊢
    linarith only [h]
  rcases select_size hrat with ⟨h, h'⟩ | ⟨n, hn, h', h⟩
  · refine ⟨2, by simpa using h', ?_⟩
    push_cast
    linarith only [h₁, hM 2, mul_le_mul_of_nonneg_right h hd]
  refine ⟨n, h', ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  push_cast at h ⊢
  exact (hsum k).trans (add_le_add (hM _) (mul_le_mul_of_nonneg_right h hd))

private theorem enlarge {f : ℂ → ℝ} (hf : Summable f) (h₀ : ∀ z, 0 ≤ f z)
    {s : Finset ℂ} {n : ℕ} (hs : s.card = n)
    (h : ∀ t : Finset ℂ, t.card = n → t.sum f ≤ s.sum f) :
    ∃ t : Finset ℂ, s ⊆ t ∧ t.card = n + 1 ∧
      ∀ u : Finset ℂ, u.card = n + 1 → u.sum f ≤ t.sum f := by
  have hex : ∃ x ∉ s, ∀ y ∉ s, f y ≤ f x := by
    by_cases h : ∃ x ∉ s, 0 < f x
    · obtain ⟨x, hx, hx'⟩ := h
      have ht := Filter.eventually_cofinite.mp
        (hf.tendsto_cofinite_zero.eventually (gt_mem_nhds hx'))
      let T := ht.toFinset \ s
      have hmem : x ∈ T := by simp [T, hx]
      obtain ⟨y, hy, hy'⟩ := exists_max_image T f ⟨x, hmem⟩
      refine ⟨y, (mem_sdiff.mp hy).2, fun z hz ↦ ?_⟩
      by_cases hz' : f z < f x
      · exact hz'.le.trans (hy' x hmem)
      exact hy' z (by simp [T, hz, le_of_not_gt hz'])
    obtain ⟨x, hx⟩ := exists_notMem s
    push Not at h
    exact ⟨x, hx, fun y hy ↦ (h y hy).trans (h₀ x)⟩
  obtain ⟨x, hx, hmax⟩ := hex
  refine ⟨insert x s, subset_insert .., by rw [card_insert_of_notMem hx, hs], ?_⟩
  intro u hu
  obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card (by omega : s.card < u.card)
  rw [sum_insert hx, ← sum_erase_add _ f hy, add_comm (f x)]
  exact add_le_add (h _ (by rw [card_erase_of_mem hy, hu]; omega)) (hmax _ hy')

private theorem exchange {f : ℂ → ℝ} {S : ℕ → ℝ}
    (h : ∀ n, ∀ s : Finset ℂ, s.card = n → s.sum f ≤ S n)
    {s t : Finset ℂ} {n m : ℕ} (hs : s.card = n + 1) (ht : t.card = m)
    (hne : ¬s ⊆ t) : s.sum f + t.sum f ≤ S n + S (m + 1) := by
  obtain ⟨x, hx, hx'⟩ := not_subset.mp hne
  have h₁ := h n (s.erase x) (by rw [card_erase_of_mem hx, hs]; omega)
  have h₂ := h (m + 1) (insert x t) (by rw [card_insert_of_notMem hx', ht])
  rw [sum_insert hx'] at h₂
  rw [← sum_erase_add _ f hx, add_assoc]
  exact add_le_add h₁ h₂

private theorem escape {s t : Finset ℂ} {a : ℂ} (ha : a ≠ 0) (hs : s.Nonempty)
    (hst : s ⊆ t) (ht : t.card = s.card + 1) :
    ¬s.image (· + a) ⊆ t ∨ ¬s ⊆ t.image (· + a) := by
  by_contra! h
  obtain ⟨y, hy, hy'⟩ := moves hs ha
  have he : insert y s = t := eq_of_subset_of_card_le (insert_subset (h.1 hy) hst)
    (by rw [ht, card_insert_of_notMem hy'])
  have hinj : Function.Injective (· + a) := fun _ _ e ↦ add_right_cancel e
  have he' : insert y s = t.image (· + a) :=
    eq_of_subset_of_card_le (insert_subset (image_mono _ hst hy) h.2)
      (by rw [card_image_of_injective _ hinj, ht, card_insert_of_notMem hy'])
  obtain ⟨x, hx, hx'⟩ := moves (hs.mono hst) ha
  exact hx' (by rwa [← he', he] at hx)

/-- A common shift for each pair of test sets improves the constant to one. -/
public theorem pair_transfer {f : ℂ → ℝ} {d M : ℝ} (hf : Summable f) (h₀ : ∀ z, 0 ≤ f z)
    (hm : (∑' z, f z) ≤ M) (hd : 0 ≤ d)
    (h : ∀ s t : Finset ℂ, ∃ a : ℂ, a ≠ 0 ∧
      s.sum f + t.sum f ≤ (s.card + (t.card : ℝ)) * d +
        (∑ z ∈ s, f (z + a)) + ∑ z ∈ t, f (z + a)) (x : ℂ) :
    f x ^ 3 ≤ d * M ^ 2 := by
  by_cases hx : f x = 0
  · rw [hx, zero_pow (by decide : (3 : ℕ) ≠ 0)]
    positivity
  have hbest (n : ℕ) : ∃ s : Finset ℂ, s.card = n ∧
      ∀ t : Finset ℂ, t.card = n → t.sum f ≤ s.sum f := by
    induction n with
    | zero =>
      refine ⟨∅, rfl, fun t ht ↦ ?_⟩
      rw [card_eq_zero.mp ht]
    | succ n ih =>
      obtain ⟨s, hs, hs'⟩ := ih
      obtain ⟨t, _, ht⟩ := enlarge hf h₀ hs hs'
      exact ⟨t, ht⟩
  choose T hc hmax using hbest
  let S (n : ℕ) := (T n).sum f
  have he (n : ℕ) (s : Finset ℂ) (hs : s.card = n) : s.sum f ≤ S n := hmax n s hs
  have hstep (n : ℕ) : 2 * S (n + 1) ≤ S n + S (n + 2) + (n + 1 : ℝ) * d := by
    let s := T (n + 1)
    have hs : s.card = n + 1 := hc _
    obtain ⟨a, ha, h'⟩ := h s ∅
    have hi : Function.Injective (· + a) := fun _ _ e ↦ add_right_cancel e
    have hm := moves (card_pos.mp (by omega : 0 < s.card)) ha
    have hb := exchange he (s := s.image (· + a)) (by rw [card_image_of_injective _ hi, hs])
      hs (not_subset.mpr hm)
    rw [sum_image hi.injOn] at hb
    simp only [sum_empty, add_zero, card_empty, Nat.cast_zero, hs, Nat.cast_succ] at h'
    change 2 * s.sum f ≤ _
    linarith only [hb, h']
  refine optimize (S := S) (lt_of_le_of_ne (h₀ x) (Ne.symm hx)) hd
    (fun n ↦ (hf.sum_le_tsum (T n) (fun i _ ↦ h₀ i)).trans hm)
    (by simp [S, card_eq_zero.mp (hc 0)]) (by simpa using he 1 {x} rfl) hstep ?_
  intro n
  let s := T (n + 1)
  have hs : s.card = n + 1 := hc _
  obtain ⟨t, hst, ht, ht'⟩ := enlarge hf h₀ hs (hmax _)
  have hs' : s.sum f = S (n + 1) := rfl
  have ht'' : t.sum f = S (n + 2) := le_antisymm (he _ t ht) (ht' _ (hc _))
  obtain ⟨a, ha, h'⟩ := h s t
  have hi : Function.Injective (· + a) := fun _ _ e ↦ add_right_cancel e
  have hcs : (s.image (· + a)).card = n + 1 := by rw [card_image_of_injective _ hi, hs]
  have hct : (t.image (· + a)).card = n + 2 := by rw [card_image_of_injective _ hi, ht]
  rw [← sum_image hi.injOn, ← sum_image hi.injOn, hs, ht, hs', ht''] at h'
  push_cast at h'
  have h₁ := hstep n
  have h₂ := hstep (n + 1)
  push_cast at h₂
  rcases escape ha (card_pos.mp (by omega : 0 < s.card)) hst (by omega) with hA | hB
  · have hu := exchange he hcs ht hA
    have hv := exchange he hct ht (not_subset.mpr (moves (card_pos.mp (by omega)) ha))
    rw [ht''] at hu hv
    linarith only [h', hu, hv, h₁, hd]
  · have hu := exchange he hs hct hB
    have hv := exchange he hcs hs (not_subset.mpr (moves (card_pos.mp (by omega)) ha))
    rw [hs'] at hu hv
    linarith only [h', hu, hv, h₂, hd]

/-- A single dominant tap gives a placement-independent cubic estimate,
with no restriction on the number of other taps. -/
public theorem dominant {s : Finset ℂ} {t : ℂ} (ht : t ∈ s)
    {w c : ℂ → ℂ} {M ε : ℝ} (hc : Summable c) (hm : (∑' z, ‖c z‖) ≤ M)
    (hdom : (∑ a ∈ s.erase t, ‖w a‖) ≤ ‖w t‖)
    (he : ∀ z, ‖MaskPower.mask s w c z‖ ≤ ε) (x : ℂ) :
    ‖w t‖ * ‖c x‖ ^ 3 ≤ ε * M ^ 2 := by
  have hε := (norm_nonneg _).trans (he x)
  by_cases hw : w t = 0
  · rw [hw, norm_zero, zero_mul]
    positivity
  have hp := norm_pos_iff.mpr hw
  have hpoint (z : ℂ) : ‖w t‖ * ‖c z‖ ≤
      ε + ∑ a ∈ s.erase t, ‖w a‖ * ‖c (z + (t - a))‖ := by
    let g (a : ℂ) := w a * c (z + t - a)
    have h : w t * c z = MaskPower.mask s w c (z + t) - ∑ a ∈ s.erase t, g a := by
      change _ = ∑ a ∈ s, g a - _
      rw [← add_sum_erase _ g ht, add_sub_cancel_right]
      simp [g]
    rw [← norm_mul, h]
    refine (norm_sub_le ..).trans (add_le_add (he _) ((norm_sum_le _ g).trans_eq ?_))
    simp only [g, norm_mul, add_sub_assoc]
  suffices h : ∀ S T : Finset ℂ, ∃ a : ℂ, a ≠ 0 ∧
      (∑ z ∈ S, ‖c z‖) + (∑ z ∈ T, ‖c z‖) ≤ (S.card + (T.card : ℝ)) * (ε / ‖w t‖) +
        (∑ z ∈ S, ‖c (z + a)‖) + ∑ z ∈ T, ‖c (z + a)‖ by
    have h' := pair_transfer hc.norm (fun _ ↦ norm_nonneg _) hm (by positivity) h x
    refine (mul_le_mul_of_nonneg_left h' hp.le).trans_eq ?_
    field_simp
  intro S T
  let G (U : Finset ℂ) (a : ℂ) := ∑ z ∈ U, ‖c (z + (t - a))‖
  let F (a : ℂ) := G S a + G T a
  obtain ⟨b, hb, hbmax⟩ := exists_max_image (insert (t + 1) (s.erase t)) F
    (insert_nonempty ..)
  have hbt : b ≠ t := by
    rcases mem_insert.mp hb with rfl | hb
    · simp
    · exact ne_of_mem_erase hb
  refine ⟨t - b, sub_ne_zero.mpr hbt.symm, ?_⟩
  have hsum (U : Finset ℂ) : ‖w t‖ * (∑ z ∈ U, ‖c z‖) ≤
      U.card * ε + ∑ a ∈ s.erase t, ‖w a‖ * G U a := by
    have h := sum_le_sum (s := U) (fun z _ ↦ hpoint z)
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm] at h
    simp_rw [← mul_sum] at h
    exact h
  have h' : (∑ a ∈ s.erase t, ‖w a‖ * F a) ≤ ‖w t‖ * F b := by
    calc
      _ ≤ ∑ a ∈ s.erase t, ‖w a‖ * F b := sum_le_sum fun a ha ↦
        mul_le_mul_of_nonneg_left (hbmax a (mem_insert_of_mem ha)) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hdom (add_nonneg
          (sum_nonneg fun _ _ ↦ norm_nonneg _) (sum_nonneg fun _ _ ↦ norm_nonneg _))
  apply le_of_mul_le_mul_left _ hp
  unfold F at h'
  simp_rw [mul_add, sum_add_distrib] at h'
  rw [mul_add, mul_add, mul_add, show ‖w t‖ * ((S.card + (T.card : ℝ)) * (ε / ‖w t‖)) =
    (S.card + (T.card : ℝ)) * ε by field_simp]
  change _ ≤ _ + ‖w t‖ * G S b + ‖w t‖ * G T b
  linarith only [hsum S, hsum T, h']

/-- The constant one is attained at equality in the dominance condition,
with three nonzero taps and unit absolute signal mass. -/
public theorem dominant_attained :
    ∃ (s : Finset ℂ) (t : ℂ) (w c : ℂ → ℂ), t ∈ s ∧ s.card = 3 ∧
      (∀ z ∈ s, w z ≠ 0) ∧ (∑ a ∈ s.erase t, ‖w a‖) = ‖w t‖ ∧
      Summable c ∧ (∑' z, ‖c z‖) = 1 ∧ (∀ z, ‖MaskPower.mask s w c z‖ ≤ 1) ∧
      ‖MaskPower.mask s w c t‖ = 1 ∧ ‖w t‖ * ‖c 0‖ ^ 3 = 1 := by
  let s : Finset ℂ := {0, 1, 3}
  let w (z : ℂ) := if z = 0 then (1 : ℂ) else 1 / 2
  let c (z : ℂ) := if z = 0 then (1 : ℂ) else 0
  have hmask (z : ℂ) (hz : z ∈ s) : MaskPower.mask s w c z = w z := by
    rw [MaskPower.mask, sum_eq_single_of_mem z hz]
    · simp [c]
    intro b _ hb
    simp [c, sub_ne_zero.mpr hb.symm]
  have h0 : (0 : ℂ) ∉ ({1, 3} : Finset ℂ) := by norm_num
  refine ⟨s, 0, w, c, by simp [s], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [s, card_insert_of_notMem h0]
  · intro z _
    unfold w
    split <;> norm_num
  · rw [show s.erase 0 = ({1, 3} : Finset ℂ) from erase_insert h0]
    norm_num [w]
  · exact summable_of_ne_finset_zero (s := {0}) (by simp [c])
  · simp [c, apply_ite norm]
  · intro z
    by_cases hz : z ∈ s
    · rw [hmask z hz]
      unfold w
      split <;> norm_num
    have h : MaskPower.mask s w c z = 0 := by
      refine sum_eq_zero fun b hb ↦ ?_
      have hne : z ≠ b := fun he ↦ hz (he ▸ hb)
      simp [c, sub_ne_zero.mpr hne]
    simp [h]
  · rw [hmask 0 (by simp [s])]
    simp [w]
  · simp [w, c]

end TDCSG.Walls.MaskEqual
