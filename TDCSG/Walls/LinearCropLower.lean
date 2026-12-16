/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.LinearCrop

/-! # Lower bounds for the registered common table -/

@[expose] public noncomputable section

open Set Metric TDCSG.CriticalRadius TDCSG.Supercritical TDCSG.Five TDCSG.Five.Label
open TDCSG.Tiling TDCSG.Tiling.PatternSynthesis
open TDCSG.Walls.AdaptiveRow TDCSG.Walls.OrbitMeter TDCSG.Walls.OrbitRow TDCSG.Walls.StarModel

namespace TDCSG.Walls.LinearCrop

variable {m : ℕ} {r δ : ℝ}

/-- The two first packets already meet at their midpoint at this radius. -/
theorem packet_radius_lt (hm : 0 < m) {read : ℂ → ℕ}
    (h : ∀ i : Fin (2 * m), ∀ z ∈ closedBall (seed i) δ, read z = i.val) :
    δ < step (2 * m) := by
  by_contra! hδ
  let i : Fin (2 * m) := ⟨0, by omega⟩
  let j : Fin (2 * m) := ⟨1, by omega⟩
  let z : ℂ := -(step (2 * m) : ℂ)
  have hi : dist z (seed i) = step (2 * m) := by
    simp [i, z, seed, dist_eq_norm, Complex.norm_real, abs_of_pos (step_pos (2 * m)),
      ← Complex.ofReal_neg]
  have hj : dist z (seed j) = step (2 * m) := by
    dsimp only [z, seed]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, dist_eq_norm,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp only [j, Nat.cast_one, mul_one]
    rw [show -step (2 * m) - -(2 * step (2 * m)) = step (2 * m) by ring,
      abs_of_pos (step_pos (2 * m))]
  have eq := (h i z (mem_closedBall.mpr (hi.trans_le hδ))).symm.trans
    (h j z (mem_closedBall.mpr (hj.trans_le hδ)))
  exact Nat.zero_ne_one eq

private def center (b : Bool) : ℝ := if b then 1 else -1

private theorem mem_union_iff {p : ℂ} :
    p ∈ closedUnion r ↔ ∃ b : Bool, p ∈ closedBall (center b : ℂ) r := by
  change p ∈ closedBall leftCenter r ∪ closedBall rightCenter r ↔ _
  constructor
  · rintro (h | h)
    · exact ⟨false, by simpa [center, leftCenter] using h⟩
    · exact ⟨true, by simpa [center, rightCenter] using h⟩
  · rintro ⟨(_ | _), h⟩
    · exact Or.inl (by simpa [center, leftCenter] using h)
    · exact Or.inr (by simpa [center, rightCenter] using h)

private theorem slice_distance_sq (p : ℂ) (x b : ℝ) :
    dist (p - (x : ℂ)) (b : ℂ) ^ 2 = (p.re - b - x) ^ 2 + p.im ^ 2 := by
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  ring

private theorem slice_iff {p : ℂ} {h x b : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h)
    (he : h ^ 2 = r ^ 2 - p.im ^ 2) :
    p - (x : ℂ) ∈ closedBall (b : ℂ) r ↔ p.re - b - h ≤ x ∧ x ≤ p.re - b + h := by
  rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, slice_distance_sq]
  have hsq : |p.re - b - x| ^ 2 = (p.re - b - x) ^ 2 := sq_abs _
  constructor
  · intro hx
    have habs := (sq_le_sq₀ (abs_nonneg _) hh).mp
      (show |p.re - b - x| ^ 2 ≤ h ^ 2 by linarith)
    obtain ⟨h₁, h₂⟩ := abs_le.mp habs
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    have habs : |p.re - b - x| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [(sq_le_sq₀ (abs_nonneg _) hh).mpr habs]

/-- Two misses that enclose both hits determine the same disk for both hits. -/
private theorem bracket {p : ℂ} {a b c d : ℝ} (hr : 0 ≤ r)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hspan : d - a < 2)
    (ha : p - (a : ℂ) ∉ closedUnion r) (hb : p - (b : ℂ) ∈ closedUnion r)
    (hc : p - (c : ℂ) ∈ closedUnion r) (hd : p - (d : ℂ) ∉ closedUnion r) :
    ∃ (k : Bool) (h : ℝ), 0 ≤ h ∧ h ^ 2 = r ^ 2 - p.im ^ 2 ∧
      a < p.re - center k - h ∧ p.re - center k - h ≤ b ∧
      c ≤ p.re - center k + h ∧ p.re - center k + h < d := by
  obtain ⟨k, hk⟩ := mem_union_iff.mp hb
  obtain ⟨l, hl⟩ := mem_union_iff.mp hc
  let h := Real.sqrt (r ^ 2 - p.im ^ 2)
  have hn := Real.sqrt_nonneg (r ^ 2 - p.im ^ 2)
  have hq := (sq_le_sq₀ dist_nonneg hr).mpr (mem_closedBall.mp hk)
  rw [slice_distance_sq] at hq
  have he : h ^ 2 = r ^ 2 - p.im ^ 2 :=
    Real.sq_sqrt (by nlinarith only [hq, sq_nonneg (p.re - center k - b)])
  have hleft (t : Bool) (x : ℝ) (hx : a < x)
      (hm : p - (x : ℂ) ∈ closedBall (center t : ℂ) r) : a < p.re - center t - h := by
    have hm' := (slice_iff hr hn he).mp hm
    exact lt_of_not_ge (fun hle ↦ ha (mem_union_iff.mpr
      ⟨t, (slice_iff hr hn he).mpr ⟨hle, hx.le.trans hm'.2⟩⟩))
  have hright (t : Bool) (x : ℝ) (hx : x < d)
      (hm : p - (x : ℂ) ∈ closedBall (center t : ℂ) r) : p.re - center t + h < d := by
    have hm' := (slice_iff hr hn he).mp hm
    exact lt_of_not_ge (fun hle ↦ hd (mem_union_iff.mpr
      ⟨t, (slice_iff hr hn he).mpr ⟨hm'.1.trans hx.le, hle⟩⟩))
  have hk₁ := hleft k b hab hk
  have hl₂ := hright l c hcd hl
  have hl₁ := hleft l c (hab.trans_le hbc) hl
  have hk₂ := hright k b (hbc.trans_lt hcd) hk
  have eq : k = l := by
    cases k <;> cases l <;> simp_all only [center, Bool.false_eq_true, ite_true, ite_false] <;>
      linarith
  subst l
  exact ⟨k, h, hn, he, hk₁, ((slice_iff hr hn he).mp hk).1,
    ((slice_iff hr hn he).mp hl).2, hl₂⟩

private theorem vertical_distance_le {r x y h k : ℝ} (hr : 2 ≤ r)
    (hh : h ∈ Icc 0 1) (hk : k ∈ Icc 0 1)
    (hx : h ^ 2 = r ^ 2 - x ^ 2) (hy : k ^ 2 = r ^ 2 - y ^ 2)
    (hs : 0 ≤ x ↔ 0 ≤ y) : |x - y| ≤ |h - k| := by
  have hxy : |x - y| = abs (|x| - |y|) := by
    by_cases he : 0 ≤ x
    · rw [abs_of_nonneg he, abs_of_nonneg (hs.mp he)]
    · rw [abs_of_nonpos (le_of_not_ge he), abs_of_nonpos (le_of_not_ge (mt hs.mpr he))]
      rw [neg_sub_neg, abs_sub_comm]
  have hx' : 1 ≤ |x| := by
    by_contra! hn
    nlinarith only [hx, sq_abs x, mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ r + 2),
      mul_nonneg (sub_nonneg.mpr hh.2) (by linarith [hh.1] : 0 ≤ 1 + h),
      mul_nonneg (sub_nonneg.mpr hn.le) (by positivity : 0 ≤ 1 + |x|)]
  have hy' : 1 ≤ |y| := by
    by_contra! hn
    nlinarith only [hy, sq_abs y, mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ r + 2),
      mul_nonneg (sub_nonneg.mpr hk.2) (by linarith [hk.1] : 0 ≤ 1 + k),
      mul_nonneg (sub_nonneg.mpr hn.le) (by positivity : 0 ≤ 1 + |y|)]
  have he : abs (|x| - |y|) * (|x| + |y|) = |h - k| * (h + k) := by
    rw [abs_sub_comm h k, ← abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y)), ← abs_mul,
      ← abs_of_nonneg (add_nonneg hh.1 hk.1), ← abs_mul]
    congr 1
    nlinarith only [hx, hy, sq_abs x, sq_abs y]
  rw [hxy]
  linarith only [he,
    mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ |x| + |y| by linarith)
      (abs_nonneg (|x| - |y|)),
    mul_le_mul_of_nonneg_left (show h + k ≤ 2 by linarith [hh.2, hk.2]) (abs_nonneg (h - k))]

private theorem step_identity (m : ℕ) : 2 * (2 * (m : ℝ) + 1) * step (2 * m) = 1 := by
  change (2 * (2 * (m : ℝ) + 1)) * (1 / (2 * (↑(2 * m) + 1))) = 1
  push_cast
  exact mul_one_div_cancel (by positivity)

private def offset (m j : ℕ) : ℝ := 2 * j * step (2 * m)

private theorem column_bracket (hr : necklaceRadius 5 ≤ r) {a : Label} (ha : weight a = 0)
    {j : Fin m} (hj : j.val < 5) (hj' : j.val + 1 < m)
    (h : ∀ i : Fin (2 * m), internal a ∈ sample (seed i) 0 r ↔ PatternSynthesis.row i j = true) :
    let s := step (2 * m)
    let p := 2 * proj a
    ∃ (b : Bool) (w : ℝ), w ∈ Icc 0 1 ∧ w ^ 2 = r ^ 2 - p.im ^ 2 ∧
      p.re - center b ∈ Icc (m * s) ((m + 10) * s) ∧
      w ∈ Icc ((m - 1 : ℝ) * s) ((m + 1) * s) := by
  let s := step (2 * m)
  let p := 2 * proj a
  have hs : 0 < s := step_pos _
  have hscale : 2 * (2 * (m : ℝ) + 1) * s = 1 := step_identity m
  have hr' := two_lt_necklaceRadius_five.trans_le hr
  have hwin (k : ℕ) (hk : k < 2 * m) :
      p - (offset m k : ℂ) ∈ closedUnion r ↔ j.val < k ∧ k ≤ j.val + m := by
    let i : Fin (2 * m) := ⟨k, hk⟩
    have he := h i
    have hv := AdaptiveRow.valid_seed hr i (mem_closedBall_self (width_pos hr _).le)
    rw [sample_eq_row (criticalRadius_five_lt_necklaceRadius.trans_le hr) hv, endpoint_zero_index,
      map_zero, mul_zero, add_zero, internal_mem_row_iff ha, sub_neg_eq_add, row_true] at he
    rw [(closedSublevel_eq_closedUnion_iff
      (criticalRadius_five_lt_necklaceRadius.le.trans hr)).mpr hr] at he
    simpa [i, p, offset, seed, sub_eq_add_neg] using he
  have ha₀ := mt ((hwin j.val (by omega)).mp) (by omega)
  have hb₀ := (hwin (j.val + 1) (by omega)).mpr (by omega)
  have hc₀ := (hwin (j.val + m) (by omega)).mpr (by omega)
  have hd₀ := mt ((hwin (j.val + m + 1) (by omega)).mp) (by omega)
  have hj₀ : (0 : ℝ) ≤ j.val := by positivity
  have hj₄ : (j.val : ℝ) ≤ 4 := by exact_mod_cast (show j.val ≤ 4 by omega)
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have ha₁ : offset m j.val < offset m (j.val + 1) := by
    unfold offset
    push_cast
    nlinarith only [hs]
  have hb₁ : offset m (j.val + 1) ≤ offset m (j.val + m) := by
    unfold offset
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hs.le
  have hc₁ : offset m (j.val + m) < offset m (j.val + m + 1) := by
    unfold offset
    push_cast
    nlinarith only [hs]
  have hd₁ : offset m (j.val + m + 1) - offset m j.val < 2 := by
    unfold offset
    push_cast
    nlinarith only [hscale, mul_nonneg (Nat.cast_nonneg m) hs.le]
  obtain ⟨b, w, hw, he, hl₁, hl₂, hu₁, hu₂⟩ :=
    bracket (by linarith) ha₁ hb₁ hc₁ hd₁ ha₀ hb₀ hc₀ hd₀
  unfold offset at hl₁ hl₂ hu₁ hu₂
  push_cast at hl₁ hl₂ hu₁ hu₂
  have hw' : w ≤ (m + 1 : ℝ) * s := by linarith only [hl₁, hu₂]
  refine ⟨b, w, ⟨hw, ?_⟩, he, ⟨?_, ?_⟩, ⟨?_, hw'⟩⟩
  · nlinarith only [hw', hscale, mul_nonneg (Nat.cast_nonneg m) hs.le, hs]
  · nlinarith only [hl₁, hu₁, mul_nonneg hj₀ hs.le]
  · nlinarith only [hl₂, hu₂, mul_nonneg (sub_nonneg.mpr hj₄) hs.le]
  · linarith only [hl₂, hu₁]

/-- Five columns with both transitions visible contain two sites of the same
disk and vertical sign. Their projection separation forces a linear crop. -/
theorem crop_radius_ge_of_centers (hr : necklaceRadius 5 ≤ r) (hm : 6 ≤ m)
    {N : ℝ} {c : ℂ} {u : Fin m → ℂ}
    (h : ∀ (i : Fin (2 * m)) (j : Fin m), u j ∈ sample (seed i) 0 r ↔
      PatternSynthesis.row i j = true)
    (hc : ∀ j, u j ∈ closedBall c N) :
    2 * (2 * (m : ℝ) + 1) ≤ 12 * N := by
  classical
  let j (k : Fin 5) : Fin m := ⟨k.val, by omega⟩
  have hsite (k l : Fin 5) (he : u (j k) = u (j l)) : k = l := by
    have le (v w : Fin 5) (hvw : u (j v) = u (j w)) : w.val ≤ v.val := by
      let i : Fin (2 * m) := ⟨v.val + 1, by omega⟩
      have hb := h i (j w)
      rw [← hvw, h i (j v), row_true, row_true] at hb
      dsimp [i, j] at hb
      omega
    exact Fin.ext (Nat.le_antisymm (le l k he.symm) (le k l he))
  have hlabel (k : Fin 5) : ∃ a : Label, weight a = 0 ∧ u (j k) = internal a := by
    let i : Fin (2 * m) := ⟨k.val + 1, by omega⟩
    have hi : PatternSynthesis.row i (j k) = true := (row_true _ _).mpr (by dsimp [i, j]; omega)
    obtain ⟨a, ha, he, -⟩ := (h i (j k)).mpr hi
    exact ⟨a, ha, he⟩
  choose a ha hau using hlabel
  have bits (k : Fin 5) (i : Fin (2 * m)) :
      internal (a k) ∈ sample (seed i) 0 r ↔ PatternSynthesis.row i (j k) = true := by
    rw [← hau k]
    exact h i (j k)
  let s := step (2 * m)
  let p (k : Fin 5) := 2 * proj (a k)
  choose b w hw hcircle hre hwidth using fun k ↦
    column_bracket hr (ha k) (j := j k) k.isLt (by dsimp [j]; omega) (bits k)
  let classify (k : Fin 5) : Bool × Bool := (b k, decide (0 ≤ (p k).im))
  have hclass : ¬ Function.Injective classify := by
    intro hi
    have hcard := Fintype.card_le_of_injective classify hi
    norm_num at hcard
  obtain ⟨k, l, he, hne⟩ := Function.not_injective_iff.mp hclass
  have hb : b k = b l := congrArg Prod.fst he
  have hsign : 0 ≤ (p k).im ↔ 0 ≤ (p l).im := by
    have hb' := congrArg Prod.snd he
    simpa [classify, decide_eq_decide] using hb'
  have hx : |(p k - p l).re| ≤ 10 * s := by
    rw [Complex.sub_re, abs_le]
    have hk := hre k
    have hl := hre l
    rw [hb] at hk
    exact ⟨by linarith [hk.1, hl.2], by linarith [hk.2, hl.1]⟩
  have hy : |(p k - p l).im| ≤ 2 * s := by
    rw [Complex.sub_im]
    have hv := vertical_distance_le (two_lt_necklaceRadius_five.le.trans hr)
      (hw k) (hw l) (hcircle k) (hcircle l) hsign
    refine hv.trans (abs_le.mpr ?_)
    have hk := hwidth k
    have hl := hwidth l
    exact ⟨by linarith [hk.1, hl.2], by linarith [hk.2, hl.1]⟩
  have hp : ‖proj (a k - a l)‖ ≤ 6 * s := by
    have hp' := (Complex.norm_le_abs_re_add_abs_im (p k - p l)).trans (add_le_add hx hy)
    dsimp [p] at hp'
    rw [← mul_sub, ← map_sub, norm_mul, Complex.norm_two] at hp'
    linarith
  have hi : ‖internal (a k - a l)‖ ≤ 2 * N := by
    have hk := mem_closedBall.mp (hc (j k))
    have hl := mem_closedBall.mp (hc (j l))
    rw [hau k] at hk
    rw [hau l] at hl
    rw [internal_sub, ← dist_eq_norm]
    exact (dist_triangle_right (internal (a k)) (internal (a l)) c).trans (by linarith)
  have hproj : proj (a k - a l) ≠ 0 := by
    intro hzero
    have hzero' := (internal_eq_zero_iff_proj_eq_zero _).mpr hzero
    rw [internal_sub, sub_eq_zero, ← hau k, ← hau l] at hzero'
    exact hne (hsite _ _ hzero')
  have hg := TDCSG.Five.GoldenPair.norm_product hproj
  have hs : 0 < s := step_pos _
  have hm' := hg.trans (mul_le_mul hp hi (norm_nonneg _) (by positivity))
  have hscale : 2 * (2 * (m : ℝ) + 1) * s = 1 := step_identity m
  apply le_of_mul_le_mul_right _ hs
  rw [hscale]
  nlinarith only [hm']

/-- The same crop lower bound applies to installations on the original packets. -/
theorem crop_radius_ge (hr : necklaceRadius 5 ≤ r) (hm : 6 ≤ m)
    {N : ℝ} {c : ℂ} {E : Set ℂ} {u : Fin m → ℂ} (h : Installed r E u)
    (hc : ∀ j, u j ∈ closedBall c N) :
    2 * (2 * (m : ℝ) + 1) ≤ 12 * N :=
  crop_radius_ge_of_centers hr hm
    (fun i j ↦ h.2 i _ (mem_closedBall_self (width_pos hr _).le) j) hc

end TDCSG.Walls.LinearCrop
