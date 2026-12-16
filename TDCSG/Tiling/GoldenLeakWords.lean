/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Tiling.GoldenLeakCuts
public import TDCSG.Tiling.FactorQuantitative
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! # Neighboring factors from a single fivefold return record -/

@[expose] public noncomputable section

open Set TDCSG.Physics TDCSG.Physics.Code TDCSG.Suspension
open TDCSG.Tiling.Distance TDCSG.Tiling.FactorLeak
open scoped ComplexConjugate

namespace TDCSG.Tiling.GoldenLeak

variable {m n : ℕ}

variable {r s t l : ℕ}

/-- Prefix count at cut `t`, with `false` on the right and `true` on the left. -/
def count (b : Bool) (t j : ℕ) : ℤ :=
  -⌊-(j * alpha)⌋ - if cut t < cut j ∨ (b = true ∧ t = j) then 1 else 0

/-- Take consecutive differences of prefix counts. -/
def word (n : ℕ) (b : Bool) (t : ℕ) (k : Fin n) : Bool :=
  decide (count b t (k.val + 1) - count b t k.val = 1)

private theorem hit {u v : ℝ} (huv : u < v) (N : ℕ) :
    ∃ s ≥ N, ∃ z : ℤ, ∃ x ∈ Ioo u v, s * alpha = x + z := by
  have hd : DenseRange (fun n : ℕ ↦ n • (alpha : Suspension.Circle)) := by
    rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
    simpa using alpha_irrational
  have ho : IsOpenMap ((↑) : ℝ → Suspension.Circle) := QuotientAddGroup.isOpenMap_coe
  obtain ⟨n, y, ⟨hy, hy'⟩, e⟩ := hd.exists_mem_open (ho _ isOpen_Ioo)
    ((nonempty_Ioo.mpr (show u - N * alpha < v - N * alpha by linarith)).image _)
  change (y : Suspension.Circle) = n • (alpha : Suspension.Circle) at e
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at e
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := n * alpha - y)).mp
    (by rw [AddCircle.coe_sub, e, sub_self])
  rw [zsmul_eq_mul, mul_one] at hz
  exact ⟨N + n, by omega, z, y + N * alpha, ⟨by linarith, by linarith⟩,
    by push_cast; linarith⟩

private theorem count_floor (n : ℕ) (b : Bool) (ht : 0 < t) (N : ℕ) :
    ∃ s ≥ N, ∃ z : ℤ, ∀ j ≤ n, ⌊↑(s + j : ℕ) * alpha⌋ = count b t j + z := by
  let a := min (cut t) (1 - cut t)
  let f (j : ℕ) := if t = j then a else |cut t - cut j|
  have ha : 0 < a := lt_min (cut_pos ht) (sub_pos.mpr (cut_lt_one _))
  obtain ⟨i, _, hi⟩ := (Finset.range (n + 1)).exists_min_image f
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  let d := min a (f i)
  have hd : 0 < d := by
    refine lt_min ha ?_
    unfold f
    split
    · exact ha
    · exact abs_pos.mpr (sub_ne_zero.mpr (cut_injective.ne (by assumption)))
  have hl : d ≤ cut t := (min_le_left _ _).trans (min_le_left _ _)
  have hu : d ≤ 1 - cut t := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨s, hs, z, x, hx, he⟩ := hit (u := if b then cut t - d else cut t)
    (v := if b then cut t else cut t + d) (by cases b <;> simp [hd]) N
  have h : x ∈ Ioo (cut t - d) (cut t + d) ∧ (x < cut t ↔ b = true) := by
    cases b
    · change x ∈ Ioo (cut t) (cut t + d) at hx
      exact ⟨⟨by linarith [hx.1], hx.2⟩, iff_of_false hx.1.not_gt (by decide)⟩
    · change x ∈ Ioo (cut t - d) (cut t) at hx
      exact ⟨⟨hx.1, by linarith [hx.2]⟩, iff_of_true hx.2 rfl⟩
  have hlx : 0 < x := by linarith [h.1.1]
  have hux : x < 1 := by linarith [h.1.2]
  refine ⟨s, hs, z, fun j hj ↦ ?_⟩
  have hc : x < cut j ↔ cut t < cut j ∨ (b = true ∧ t = j) := by
    by_cases htj : t = j
    · subst j
      simp [h.2]
    have h' : d ≤ f j := (min_le_right _ _).trans (hi j (Finset.mem_range.mpr (by omega)))
    rw [show f j = |cut t - cut j| by simp [f, htj]] at h'
    simp only [htj, and_false, or_false]
    rcases lt_or_gt_of_ne (cut_injective.ne htj) with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at h'
      exact iff_of_true (by linarith [h.1.2]) hlt
    · rw [abs_of_pos (sub_pos.mpr hgt)] at h'
      exact iff_of_false (by linarith [h.1.1]) hgt.not_gt
  rw [Nat.cast_add, add_mul, he, add_right_comm, Int.floor_add_intCast, count]
  simp only [← hc]
  have ha' : cut j = -(j * alpha) - ⌊-(j * alpha)⌋ := rfl
  have h₁ : 0 ≤ cut j := Int.fract_nonneg _
  have h₂ := cut_lt_one j
  congr 1
  split <;> rw [Int.floor_eq_iff] <;> push_cast <;> constructor <;> linarith

/-- Each of the neighboring factors occurs arbitrarily late on the phase-zero path. -/
theorem word_record (n : ℕ) (b : Bool) (ht : 0 < t) (N : ℕ) :
    ∃ s ≥ N, ∀ k : Fin n, word n b t k = Fibonacci.record 0 (s + k.val) := by
  obtain ⟨s, hs, z, h⟩ := count_floor n b ht N
  refine ⟨s, hs, fun k ↦ ?_⟩
  rw [Bool.eq_iff_iff, word, decide_eq_true_eq, Fibonacci.record_eq ⟨le_rfl, zero_lt_one⟩,
    Fibonacci.lower, Int.cast_natCast, zero_add, zero_add, ← Nat.cast_add_one,
    Nat.add_assoc, h _ k.isLt, h _ k.isLt.le, add_sub_add_right_eq_sub]

private theorem step (b : Bool) (ht : 0 < t) (k : Fin n) :
    count b t (k.val + 1) - count b t k.val = if word n b t k then 1 else 0 := by
  obtain ⟨s, _, z, h⟩ := count_floor n b ht 0
  have hl := Int.floor_mono
    (show (↑(s + k.val : ℕ) : ℝ) * alpha ≤ ↑(s + (k.val + 1) : ℕ) * alpha by
      push_cast; linarith [alpha_mem_Ioo.1])
  have hu := Int.floor_mono
    (show (↑(s + (k.val + 1) : ℕ) : ℝ) * alpha ≤ ↑(s + k.val : ℕ) * alpha + 1 by
      push_cast; linarith [alpha_mem_Ioo.2])
  rw [Int.floor_add_one] at hu
  rw [h _ k.isLt.le, h _ k.isLt] at hl hu
  rw [← Nat.succ_eq_add_one]
  simp only [word, decide_eq_true_eq, ← Nat.succ_eq_add_one]
  split <;> omega

/-- The one-probability difference at each site is an adjacent difference of point masses. -/
theorem bit_difference (ht : 0 < t) (k : Fin n) :
    ((if word n false t k then 1 else 0) : ℝ) - (if word n true t k then 1 else 0) =
      (if t = k.val + 1 then 1 else 0) - (if t = k.val then 1 else 0) := by
  have h (j : ℕ) : count false t j - count true t j = if t = j then 1 else 0 := by
    by_cases e : t = j <;> simp [count, e]
  have he : ((if word n false t k then 1 else 0) : ℤ) - (if word n true t k then 1 else 0) =
      (if t = k.val + 1 then 1 else 0) - (if t = k.val then 1 else 0) := by
    rw [← step false ht, ← step true ht, ← h, ← h]
    ring
  exact_mod_cast he

private theorem identify (h : Separates r l) (b c : Bool)
    (hs : 0 < s) (hs' : s ≤ r) (ht : 0 < t) (ht' : t ≤ r)
    (he : ∀ j ≤ l, count b s j = count c t j) : b = c ∧ s = t := by
  have hne (u v : ℕ) (hu : 0 < u) (hu' : u ≤ r) (hv : 0 < v) (hv' : v ≤ r)
      (huv : cut u < cut v) (a d : Bool) :
      ¬ (∀ j ≤ l, count a u j = count d v j) := by
    intro he'
    obtain ⟨j, hj, huj, hjv⟩ := h.2.1 u v hu hu' hv hv' huv
    have hvj : v ≠ j := by rintro rfl; exact lt_irrefl _ hjv
    simpa [count, huj, hjv.not_gt, hvj] using he' j hj
  rcases lt_trichotomy (cut s) (cut t) with hlt | heq | hgt
  · exact (hne s t hs hs' ht ht' hlt b c he).elim
  · have := cut_injective heq
    subst t
    specialize he s (hs'.trans h.1)
    cases b <;> cases c <;> simp [count] at he ⊢
    omega
  · exact (hne t s ht ht' hs hs' hgt c b (fun j hj ↦ (he j hj).symm)).elim

private theorem constant_except (f : ℕ → ℤ) (k : Fin n)
    (h : ∀ j < n, j ≠ k.val → f (j + 1) = f j)
    (hl : l ≤ n) (h₀ : f 0 = 0) (hl' : f l = 0) : ∀ j ≤ l, f j = 0 := by
  have he (u v : ℕ) (huv : u ≤ v) (hv : v ≤ n) (hk : v ≤ k.val ∨ k.val < u) : f v = f u := by
    induction v, huv using Nat.le_induction with
    | base => rfl
    | succ v huv ih => exact (h v hv (by omega)).trans (ih (by omega) (by omega))
  intro j hj
  rcases le_or_gt j k.val with h' | h'
  · exact (he 0 j (Nat.zero_le _) (hj.trans hl) (.inl h')).trans h₀
  · exact (he j l hj hl (.inr h')).symm.trans hl'

/-- Distinct chosen words remain distinguishable after deleting any one site.
The equal-weight check only uses the first `l` sites, even for longer registers. -/
theorem word_identify (hr : 0 < r) (hn : 12 * r ≤ n) {b c : Bool}
    (hs : 0 < s) (hs' : s ≤ r) (ht : 0 < t) (ht' : t ≤ r) (k : Fin n)
    (he : ∀ i, i ≠ k → word n b s i = word n c t i) : b = c ∧ s = t := by
  obtain ⟨l, hl, h⟩ := exists_separates hr
  apply identify h b c hs hs' ht ht'
  have hend : count b s l = count c t l := by
    have hne (j : ℕ) (hj : 0 < j) (hj' : j ≤ r) : j ≠ l := by
      rintro rfl
      rcases h.2.2 with h' | h' <;> exact lt_irrefl _ (h' _ hj hj')
    rcases h.2.2 with h' | h'
    · simp [count, (h' s hs hs').not_gt, (h' t ht ht').not_gt, hne s hs hs', hne t ht ht']
    · simp [count, h' s hs hs', h' t ht ht']
  suffices ∀ j ≤ l, count b s j - count c t j = 0 from
    fun j hj ↦ sub_eq_zero.mp (this j hj)
  refine constant_except (fun j ↦ count b s j - count c t j) k ?_ (hl.trans hn) ?_
    (sub_eq_zero.mpr hend)
  · intro j hj hne
    have h₁ := step b hs (⟨j, hj⟩ : Fin n)
    have h₂ := step c ht (⟨j, hj⟩ : Fin n)
    rw [he _ (fun h ↦ hne (congrArg Fin.val h))] at h₁
    dsimp only at h₁ h₂
    omega
  · simp [count, hs.ne', ht.ne', (cut_pos hs).not_gt, (cut_pos ht).not_gt]

end TDCSG.Tiling.GoldenLeak
