/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Smoothing.RimCenteredBasic

/-!
# The cut preserved by one deletion
-/

@[expose] public section

namespace TDCSG.Smoothing.Horseshoe.Rim.RimShift.Centered

variable {α : Type}

/-- Two constant guards and one bridge on each side of a payload. -/
def padded (a b u v : α) (w : List α) : List α :=
  List.replicate 32 a ++ [u] ++ w ++ [v] ++ List.replicate 32 b

@[simp] theorem length_padded (a b u v : α) (w : List α) :
    (padded a b u v w).length = w.length + 66 := by simp [padded]

private theorem centered_const (s : α → ℚ) (ν c : ℚ) (w : List α)
    (hw : ∀ x ∈ w, s x = c) :
    centered s ν w = w.length * (c - ν) := by
  rw [centered, total, List.sum_eq_length_nsmul _ c (by simpa [List.mem_map] using hw),
    List.length_map, nsmul_eq_mul]
  ring

private theorem centered_split (s : α → ℚ) (w : List α) (i : ℕ) :
    centered s (mean s w) (w.take i) = -centered s (mean s w) (w.drop i) := by
  have h : centered s (mean s w) (w.take i) + centered s (mean s w) (w.drop i) = 0 := by
    rw [← centered_append, List.take_append_drop, centered_self]
  linarith

private theorem padded_mean {s : α → ℚ} {a b u v : α} {w : List α}
    (hu : |s u| ≤ 1) (hv : |s v| ≤ 1) (ha : s a = 1) (hb : s b = -1)
    (hw : |mean s w| ≤ 3 / 4) :
    |mean s (padded a b u v w)| ≤ 3 / 4 := by
  have he : total s (padded a b u v w) = s u + total s w + s v := by
    simp [padded, total, ha, hb]
    ring
  have h₀ := mean_mul s w
  have h₁ := mean_mul s (padded a b u v w)
  rw [he, length_padded, Nat.cast_add, Nat.cast_ofNat] at h₁
  obtain ⟨hu₀, hu₁⟩ := abs_le.mp hu
  obtain ⟨hv₀, hv₁⟩ := abs_le.mp hv
  obtain ⟨hw₀, hw₁⟩ := abs_le.mp hw
  have hp : 0 < (w.length : ℚ) + 66 := by positivity
  have hn : 0 ≤ (w.length : ℚ) := by positivity
  refine abs_le.mpr ⟨le_of_mul_le_mul_left ?_ hp, le_of_mul_le_mul_left ?_ hp⟩
  · nlinarith [mul_le_mul_of_nonneg_left hw₀ hn]
  · nlinarith [mul_le_mul_of_nonneg_left hw₁ hn]

private theorem padded_middle {s : α → ℚ} {a b u v : α} {w : List α}
    (hu : |s u| ≤ 1) (hv : |s v| ≤ 1) (ha : s a = 1) (hb : s b = -1)
    (hw : |mean s w| ≤ 3 / 4)
    (hmin : ∀ i, 0 ≤ centered s (mean s w) (w.take i)) {j : ℕ}
    (hj : 33 ≤ j) (hj' : j ≤ 33 + w.length) :
    2 < centered s (mean s (padded a b u v w)) ((padded a b u v w).take j) := by
  let ν := mean s (padded a b u v w)
  let μ := mean s w
  have hn := padded_mean hu hv ha hb hw
  have hsplit : (padded a b u v w).take j =
      List.replicate 32 a ++ [u] ++ w.take (j - 33) := by
    let p := List.replicate 32 a ++ [u]
    have hp : p.length = 33 := by simp [p]
    rw [show padded a b u v w = p ++ (w ++ ([v] ++ List.replicate 32 b)) by
      simp only [padded, p, List.append_assoc]]
    change (p ++ (w ++ ([v] ++ List.replicate 32 b))).take j = p ++ w.take (j - 33)
    rw [List.take_append, List.take_of_length_le (by omega : p.length ≤ j), hp,
      List.take_append_of_le_length (by omega : j - 33 ≤ w.length)]
  have he : total s (padded a b u v w) = s u + total s w + s v := by
    simp [padded, total, ha, hb]
    ring
  have h₀ := mean_mul s w
  have h₁ := mean_mul s (padded a b u v w)
  rw [he, length_padded, Nat.cast_add, Nat.cast_ofNat] at h₁
  have hdiff : (w.length : ℚ) * (μ - ν) = 66 * ν - s u - s v := by
    dsimp [μ, ν]
    linarith
  have hfirst : centered s ν (List.replicate 32 a ++ [u]) = 32 + s u - 33 * ν := by
    simp [centered, total, ha]
    ring
  have hlen : (w.take (j - 33)).length ≤ w.length := by simp
  rw [hsplit]
  change 2 < centered s ν ((List.replicate 32 a ++ [u]) ++ w.take (j - 33))
  rw [centered_append, hfirst, centered_at s μ]
  obtain ⟨hu₀, _⟩ := abs_le.mp hu
  obtain ⟨_, hv₁⟩ := abs_le.mp hv
  obtain ⟨hn₀, hn₁⟩ := abs_le.mp hn
  change -(3 / 4 : ℚ) ≤ ν at hn₀
  change ν ≤ 3 / 4 at hn₁
  by_cases hd : 0 ≤ μ - ν
  · linarith [hmin (j - 33), mul_nonneg (by positivity : 0 ≤ ((w.take (j - 33)).length : ℚ)) hd]
  · have hle := mul_le_mul_of_nonpos_right
      (show ((w.take (j - 33)).length : ℚ) ≤ w.length by exact_mod_cast hlen) (le_of_not_ge hd)
    linarith [hmin (j - 33)]

private theorem align {x : List α} {d k : ℕ} (hd : d < x.length) :
    let z := x.eraseIdx d
    ∃ j, (z.take k).Sublist (x.take j) ∧ (z.drop k).Sublist (x.drop j) ∧
      (z.take k = x.take j ∨ z.drop k = x.drop j) := by
  let p := x.take d
  let q := x.drop (d + 1)
  have hp : p.length = d := by simp [p, Nat.min_eq_left hd.le]
  have hx : x = p ++ x[d] :: q := by
    dsimp only [p, q]
    rw [← List.drop_eq_getElem_cons hd, List.take_append_drop]
  have hz : x.eraseIdx d = p ++ q := List.eraseIdx_eq_take_drop_succ x d
  dsimp only
  by_cases hk : k ≤ d
  · have hk' : k ≤ p.length := hp ▸ hk
    refine ⟨k, ?_, ?_, Or.inl (List.take_eraseIdx_eq_take_of_le _ _ _ hk)⟩
    · rw [List.take_eraseIdx_eq_take_of_le _ _ _ hk]
    · conv_rhs => rw [hx]
      rw [hz, List.drop_append_of_le_length hk', List.drop_append_of_le_length hk']
      exact (List.Sublist.cons _ (List.Sublist.refl _)).append_left _
  · have he : (x.eraseIdx d).drop k = x.drop (k + 1) := by
      conv_rhs => rw [hx]
      rw [hz, List.drop_append, List.drop_append, List.drop_of_length_le (by omega : p.length ≤ k),
        List.drop_of_length_le (by omega : p.length ≤ k + 1), List.nil_append, List.nil_append,
        show k + 1 - p.length = (k - p.length) + 1 by omega, List.drop_succ_cons]
    refine ⟨k + 1, ?_, by rw [he], Or.inr he⟩
    conv_rhs => rw [hx]
    rw [hz, List.take_append, List.take_append, List.take_of_length_le (by omega : p.length ≤ k),
      List.take_of_length_le (by omega : p.length ≤ k + 1),
      show k + 1 - p.length = (k - p.length) + 1 by omega, List.take_succ_cons]
    exact (List.Sublist.cons _ (List.Sublist.refl _)).append_left _

/-- The guarded word has a unique centered cut after any single deletion. -/
theorem positive_erase_padded {s : α → ℚ} {a b u v : α} {w : List α}
    (hs : ∀ c, |s c| ≤ 1) (ha : s a = 1) (hb : s b = -1)
    (hw : |mean s w| ≤ 3 / 4)
    (hmin : ∀ j, 0 ≤ centered s (mean s w) (w.take j))
    {d : ℕ} (hd : d < (padded a b u v w).length) :
    Positive s ((padded a b u v w).eraseIdx d) := by
  let x := padded a b u v w
  let z := x.eraseIdx d
  let ν := mean s x
  change d < x.length at hd
  have hn := padded_mean (hs u) (hs v) ha hb hw
  change |ν| ≤ 3 / 4 at hn
  have hl : z.length + 1 = x.length := by
    have hx : 0 < x.length := by omega
    change (x.eraseIdx d).length + 1 = x.length
    rw [List.length_eraseIdx_of_lt hd]
    omega
  have he : total s x = s x[d] + total s z := by
    simpa [total, z] using ((List.getElem_cons_eraseIdx_perm hd).map s).sum_eq.symm
  have hmean : (z.length : ℚ) * (mean s z - ν) = ν - s x[d] := by
    have hx := mean_mul s x
    have hz := mean_mul s z
    rw [← hl, Nat.cast_add, Nat.cast_one] at hx
    change (↑z.length + 1) * ν = total s x at hx
    linarith
  have hzlen : 65 ≤ z.length := by
    have hx : x.length = w.length + 66 := length_padded a b u v w
    omega
  have hhν : |ν - s x[d]| ≤ 2 := by
    calc
      _ ≤ |ν| + |s x[d]| := by simpa [sub_eq_add_neg] using abs_add_le ν (-s x[d])
      _ ≤ 2 := by linarith [hs x[d]]
  have hsurv : -1 < mean s z ∧ mean s z < 1 := by
    have hzpos : 0 ≤ (z.length : ℚ) := by positivity
    have hzlen' : (65 : ℚ) ≤ z.length := by exact_mod_cast hzlen
    obtain ⟨hlo, hhi⟩ := abs_le.mp hn
    obtain ⟨hlo', hhi'⟩ := abs_le.mp hhν
    constructor
    · by_contra! h
      have hmul := mul_le_mul_of_nonneg_left (show mean s z - ν ≤ -(1 / 4 : ℚ) by linarith) hzpos
      linarith
    · by_contra! h
      have hmul := mul_le_mul_of_nonneg_left (show (1 / 4 : ℚ) ≤ mean s z - ν by linarith) hzpos
      linarith
  have herr (l : List α) (h : l.length ≤ z.length) :
      |(l.length : ℚ) * (mean s z - ν)| ≤ 2 := by
    calc
      _ = (l.length : ℚ) * |mean s z - ν| := by rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (z.length : ℚ) * |mean s z - ν| :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) (abs_nonneg _)
      _ = |ν - s x[d]| := by rw [← abs_of_nonneg (by positivity : 0 ≤ (z.length : ℚ)),
          ← abs_mul, hmean]
      _ ≤ 2 := hhν
  intro k hk hk'
  change k < z.length at hk'
  change 0 < centered s (mean s z) (z.take k)
  obtain ⟨j, hp, hq, hcut⟩ := align (k := k) hd
  change (z.take k).Sublist (x.take j) at hp
  change (z.drop k).Sublist (x.drop j) at hq
  change z.take k = x.take j ∨ z.drop k = x.drop j at hcut
  by_cases hj : j ≤ 32
  · have hc : x.take j = List.replicate j a := by
      change (padded a b u v w).take j = _
      rw [show padded a b u v w = List.replicate 32 a ++
        ([u] ++ w ++ [v] ++ List.replicate 32 b) by simp only [padded, List.append_assoc],
        List.take_append_of_le_length (show j ≤ (List.replicate 32 a).length by simpa using hj),
        List.take_replicate, Nat.min_eq_left hj]
    rw [centered_const s _ 1 _ (fun c hc' ↦ by
      have heq := hp.subset hc'
      rw [hc] at heq
      simpa [List.eq_of_mem_replicate heq] using ha)]
    exact mul_pos (by simp [List.length_take, Nat.min_eq_left hk'.le, hk]) (by linarith [hsurv.2])
  by_cases hj' : 34 + w.length ≤ j
  · have hc : x.drop j = List.replicate (x.length - j) b := by
      let p := List.replicate 32 a ++ [u] ++ w ++ [v]
      have hplen : p.length = 34 + w.length := by simp [p]; omega
      have hprefix : p.length ≤ j := hplen ▸ hj'
      change (p ++ List.replicate 32 b).drop j = List.replicate (x.length - j) b
      rw [List.drop_append, List.drop_of_length_le hprefix, List.nil_append, List.drop_replicate]
      have hx : x.length = w.length + 66 := length_padded a b u v w
      rw [hx, hplen]
      congr 1
      omega
    rw [centered_split, centered_const s _ (-1) _ (fun c hc' ↦ by
      have heq := hq.subset hc'
      rw [hc] at heq
      simpa [List.eq_of_mem_replicate heq] using hb)]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg
      (by simp [List.length_drop, hk']) (by linarith [hsurv.1]))
  have hmid : 2 < centered s ν (x.take j) :=
    padded_middle (hs u) (hs v) ha hb hw hmin (by omega) (by omega)
  rcases hcut with heq | heq
  · have ht := centered_at s ν (mean s z) (z.take k)
    have h := (abs_le.mp (herr (z.take k) (by simp))).2
    rw [heq] at ht h ⊢
    linarith
  · rw [centered_split]
    have ht := centered_at s ν (mean s z) (z.drop k)
    have h := (abs_le.mp (herr (z.drop k) (by simp))).1
    rw [heq] at ht h
    rw [heq]
    linarith [centered_split s x j]

end TDCSG.Smoothing.Horseshoe.Rim.RimShift.Centered
