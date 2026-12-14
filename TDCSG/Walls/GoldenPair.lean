/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.GoldenPairBasic

/-!
# A noisy nine-site obstruction to Penrose matching

The two progressions of required sites force two differences to preserve the
same layer. Every incident edge would then preserve it too. The proof uses a
reverse match at the edge, and six covering tests to exclude very small scales.
-/

@[expose] public section

open Set
open scoped goldenRatio

namespace TDCSG.Five.GoldenPair

open Label

variable {X S : Set ℂ} {B η : ℝ} {p t d : ℂ}

private theorem near_difference {x y z : ℂ} (h : ‖t + d * y - z‖ ≤ η)
    (h₀ : ‖t + d * x‖ ≤ η) : ‖d * (y - x) - z‖ ≤ 2 * η := by
  rw [show d * (y - x) - z = t + d * y - z - (t + d * x) by ring, two_mul]
  exact norm_sub_le_of_le h h₀

private theorem small_scale (hB : 1 ≤ B) (hw : Witnesses X p B) (ht : RhombTiling S)
    (hd : d ≠ 0) (hm : Matches X ((fun x ↦ t + d * x) '' S) 10 η)
    (hη : B * η ≤ 1 / 1000000) : 1 / 1000 ≤ B * ‖d‖ := by
  by_contra! h
  have hpos : 0 < B := by linarith
  have hd' : ‖d‖ < 1 / 1000 := by nlinarith [norm_nonneg d]
  let c : ℂ := 20 * (B : ℂ)
  have hc : ‖c‖ = 20 * B := by
    simp [c, Real.norm_eq_abs, abs_of_pos hpos]
  have hc' : c ≠ 0 := norm_ne_zero_iff.mp (hc.symm ▸ (by positivity : 20 * B ≠ 0))
  have hit (j : Fin 6) : ∃ (i : Fin 5) (a : Label),
      ‖internal a‖ ≤ B ∧ ‖c * (proj (step true i) * p + proj a) - j.val‖ ≤ 1 / 10 := by
    let z : ℂ := (j.val : ℂ) / c
    obtain ⟨y, hy, he⟩ := ht.cover ((z - t) / d)
    have hy' : ‖t + d * y - z‖ ≤ ‖d‖ := by
      rw [norm_sub_rev, show z - (t + d * y) = d * ((z - t) / d - y) by
        rw [mul_sub, mul_div_cancel₀ _ hd]; ring, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [Real.goldenRatio_lt_two])
    have hz : ‖z‖ ≤ 1 := by
      rw [show z = _ from rfl, norm_div, hc, Complex.norm_natCast, div_le_iff₀ (by positivity)]
      have : (j.val : ℝ) ≤ 5 := by exact_mod_cast (show j.val ≤ 5 by omega)
      linarith
    obtain ⟨x, hx, he'⟩ := hm.2 _ ⟨y, hy, rfl⟩ (by
      linarith [norm_le_norm_sub_add (t + d * y) z])
    obtain ⟨i, a, rfl, ha⟩ := hw.outer x hx
    refine ⟨i, a, ha, ?_⟩
    have he'' := norm_sub_le_of_le hy' he'
    rw [sub_sub_sub_cancel_left] at he''
    rw [show (j.val : ℂ) = c * z from (mul_div_cancel₀ _ hc').symm, ← mul_sub, norm_mul, hc]
    exact (mul_le_mul_of_nonneg_left he'' (by positivity)).trans (by linarith)
  choose i a ha he using hit
  obtain ⟨j, k, hjk, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
  have hs := norm_sub_le_of_le (he j) (he k)
  rw [hi, sub_sub_sub_comm, ← mul_sub, add_sub_add_left_eq_sub, ← map_sub] at hs
  have hne : proj (a j - a k) ≠ 0 := by
    intro hz
    rw [hz, mul_zero, zero_sub, norm_neg] at hs
    have hh : (1 : ℤ) ≤ |(j.val : ℤ) - k.val| := by
      rcases le_total (j.val : ℤ) k.val with h | h
      · rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    have hh' : (1 : ℝ) ≤ |(j.val : ℝ) - k.val| := by exact_mod_cast hh
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hs
    linarith
  have hj : (j.val : ℝ) ≤ 5 := by exact_mod_cast (show j.val ≤ 5 by omega)
  have hk : (k.val : ℝ) ≤ 5 := by exact_mod_cast (show k.val ≤ 5 by omega)
  have hv := norm_product hne
  rw [internal_sub] at hv
  have hh := hv.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_le (ha j) (ha k))
    (norm_nonneg _))
  -- The two integer targets differ by at most five.
  have hu' : ‖(j.val : ℂ) - k.val‖ ≤ 5 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) j.val],
      by linarith [Nat.cast_nonneg (α := ℝ) k.val]⟩
  have := (norm_le_norm_sub_add (c * proj (a j - a k))
    ((j.val : ℂ) - k.val)).trans (add_le_add hs hu')
  rw [norm_mul, hc] at this
  linarith

private theorem rigid (hs : 1 / 1000 ≤ B * ‖d‖) (he : B ^ 2 * η ≤ 1 / 1000000)
    {a : Label} (hp : ‖d * proj a‖ ≤ 38 * η) (hi : ‖internal a‖ ≤ 21 * B) :
    weight a % 5 = 0 := by
  by_cases h : proj a = 0
  · simpa using weight_congr (b := 0) (by simpa using h : proj a = proj 0)
  have hh := mul_le_mul hp hi (norm_nonneg _) ((norm_nonneg _).trans hp)
  rw [norm_mul] at hh
  have h₁ := mul_le_mul_of_nonneg_left (norm_product h) (norm_nonneg d)
  have h₂ := h₁.trans (by simpa [mul_assoc] using hh :
    ‖d‖ * (‖proj a‖ * ‖internal a‖) ≤ 38 * η * (21 * B))
  have hB : 0 ≤ B := by linarith [norm_nonneg (internal a)]
  linarith [mul_le_mul_of_nonneg_left h₂ hB]

private theorem progression (hB : 1 ≤ B) (hs : 1 / 1000 ≤ B * ‖d‖)
    (he : B ^ 2 * η ≤ 1 / 1000000) {c : ℤ} {x : ℂ} (g : Bool)
    (h : ∀ i : Fin 5, ∃ a : Label, ‖d * proj a - proj (step g i) * x‖ ≤ 2 * η ∧
      ‖internal a‖ ≤ 4 ∧ (c + weight a) % 5 ≠ 0) :
    ∃ a : Label, ‖d * proj a - x‖ ≤ 2 * η ∧ ‖internal a‖ ≤ 4 ∧ weight a % 5 = 0 := by
  obtain ⟨a, ha, hi, -⟩ := h 1
  have ho : proj (step g 1) = 1 := by
    cases g <;> simp [step, Fin.ofNat]
  rw [ho, one_mul] at ha
  have hη : 0 ≤ η := by linarith [norm_nonneg (d * proj a - x)]
  refine ⟨a, ha, hi, ?_⟩
  have hn (i : Fin 5) : (c + i.val * weight a) % 5 ≠ 0 := by
    obtain ⟨b, hb, hj, hc⟩ := h i
    obtain ⟨hp, hk⟩ := step_bounds g i
    have hr : weight (b - convolution (step g i) a) % 5 = 0 := by
      apply rigid hs he
      · rw [map_sub, proj_convolution, show d * (proj b - proj (step g i) * proj a) =
          (d * proj b - proj (step g i) * x) - proj (step g i) * (d * proj a - x) by ring]
        refine (norm_sub_le ..).trans ?_
        rw [norm_mul]
        linarith [mul_le_mul hp ha (norm_nonneg _) (by norm_num)]
      · rw [internal_sub, internal_convolution]
        refine (norm_sub_le ..).trans ?_
        rw [norm_mul]
        linarith [mul_le_mul hk hi (norm_nonneg _) (by norm_num)]
    rw [map_sub, weight_convolution, weight_step] at hr
    omega
  have h₀ := hn 0
  have h₁ := hn 1
  have h₂ := hn 2
  have h₃ := hn 3
  have h₄ := hn 4
  norm_num at h₀ h₁ h₂ h₃ h₄
  have h₅ : 0 ≤ weight a % 5 := by omega
  have h₆ : weight a % 5 < 5 := by omega
  interval_cases h₇ : weight a % 5 <;> omega

private theorem incident (ht : RhombTiling S) {x : ℂ} (hx : x ∈ S) :
    ∃ e : Label, x + proj e ∈ S ∧ ‖proj e‖ = 1 ∧ ‖internal e‖ = 1 ∧ weight e % 5 ≠ 0 := by
  obtain ⟨z, i, j, -, h, hz⟩ := ht.vertices hx
  simp only [rhombVertices, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨basis i, h (by simp [rhombVertices]), by simp [norm_dir],
      by simp [internal_basis, norm_dir], by simp⟩
  · exact ⟨-basis i, h (by simp [rhombVertices]), by simp [norm_dir],
      by simp [internal_neg, internal_basis, norm_dir], by simp⟩
  · exact ⟨-basis j, h (by simp [rhombVertices]), by simp [norm_dir],
      by simp [internal_neg, internal_basis, norm_dir], by simp⟩
  · exact ⟨-basis j, h (by simp [rhombVertices]), by simp [norm_dir],
      by simp [internal_neg, internal_basis, norm_dir], by simp⟩

/-- A full Penrose crop cannot approximate the nine witnesses and satisfy the
reverse test, at any translation and any nonzero complex scale. -/
theorem nine_site_test (hB : 1 ≤ B) (hw : Witnesses X p B) (ht : RhombTiling S)
    (hc : CommonWindow S) (hd : d ≠ 0) :
    ¬ Matches X ((fun x ↦ t + d * x) '' S) 10 (1 / (1000000 * B ^ 2)) := by
  let η := 1 / (1000000 * B ^ 2)
  have hp : 0 < B := by linarith
  have hη : 0 < η := by unfold η; positivity
  have he : B ^ 2 * η ≤ 1 / 1000000 := by unfold η; field_simp; exact le_rfl
  have he' : B * η ≤ 1 / 1000000 := le_trans
    (mul_le_mul_of_nonneg_right (by nlinarith : B ≤ B ^ 2) hη.le) he
  have he'' : η ≤ 1 / 1000000 := by nlinarith
  intro hm
  have hs := small_scale hB hw ht hd hm he'
  obtain ⟨_, ⟨x, hx, rfl⟩, h₀⟩ := hm.1 0 (by simpa using hw.integers 0) (by simp)
  rw [sub_zero] at h₀
  change ‖t + d * x‖ ≤ η at h₀
  obtain ⟨c, hdiff⟩ := hc.differences hx
  have hit (z : ℂ) (hz : z ∈ X) (hn : ‖z‖ ≤ 10) :
      ∃ a : Label, ‖d * proj a - z‖ ≤ 2 * η ∧ ‖internal a‖ ≤ 4 ∧
        (c + weight a) % 5 ≠ 0 := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hh⟩ := hm.1 z hz hn
    obtain ⟨a, ha, hi, hj⟩ := hdiff y hy
    exact ⟨a, ha.symm ▸ near_difference hh h₀, hi, hj⟩
  obtain ⟨a, ha, hi, hc⟩ := progression hB hs he (c := c) (x := 1) false (by
    intro i
    rw [mul_one]
    exact hit _ (by rw [proj_step]; exact hw.integers i)
      ((step_bounds false i).1.trans (by norm_num)))
  obtain ⟨b, hb, hj, hf⟩ := progression hB hs he (c := c) (x := p) true (by
    intro i
    apply hit _ (hw.slopes i)
    rw [norm_mul]
    exact (mul_le_mul (step_bounds true i).1 hw.bounded (norm_nonneg _)
      (by norm_num)).trans (by norm_num))
  have hd' : ‖d‖ ≤ 5 := by
    have hn : proj a ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_sub, norm_neg, norm_one] at ha
      linarith
    have hu := (norm_le_norm_sub_add (d * proj a) 1).trans (add_le_add_left ha _)
    rw [norm_mul, norm_one] at hu
    have hv := mul_le_mul_of_nonneg_left (norm_product hn) (norm_nonneg d)
    rw [mul_one, ← mul_assoc] at hv
    exact (hv.trans (mul_le_mul hu hi (norm_nonneg _) (by positivity))).trans (by linarith)
  obtain ⟨e, hx', h₁, h₂, h₃⟩ := incident ht hx
  have hnear : ‖t + d * (x + proj e)‖ ≤ 10 := by
    rw [mul_add, ← add_assoc]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, h₁]
    linarith
  obtain ⟨y, hy, hu⟩ := hm.2 _ ⟨_, hx', rfl⟩ hnear
  have hv := near_difference hu h₀
  rw [add_sub_cancel_left] at hv
  change ‖d * proj e - y‖ ≤ 2 * η at hv
  obtain ⟨i, n, rfl, hn⟩ := hw.outer y hy
  let k := step true i
  obtain ⟨hk, hl⟩ := step_bounds true i
  have hn' : ‖proj n‖ ≤ 14 := by
    have h₄ := norm_sub_le_of_le (show ‖d * proj e‖ ≤ 5 by simpa [norm_mul, h₁] using hd')
      hv
    rw [sub_sub_cancel] at h₄
    have h₅ := norm_sub_le_of_le h₄ (show ‖proj (step true i) * p‖ ≤ 4 * 2 by
      rw [norm_mul]; exact mul_le_mul hk hw.bounded (norm_nonneg _) (by norm_num))
    rw [add_sub_cancel_left] at h₅
    linarith
  have hlast : weight (e - convolution k b - convolution n a) % 5 = 0 := by
    apply rigid hs he
    · rw [map_sub, map_sub, proj_convolution, proj_convolution]
      rw [show d * (proj e - proj k * proj b - proj n * proj a) =
          d * proj e - (proj k * p + proj n) - proj k * (d * proj b - p) -
            proj n * (d * proj a - 1) by ring]
      have hk' : ‖proj k * (d * proj b - p)‖ ≤ 4 * (2 * η) := by
        rw [norm_mul]
        exact mul_le_mul hk hb (norm_nonneg _) (by norm_num)
      have hn'' : ‖proj n * (d * proj a - 1)‖ ≤ 14 * (2 * η) := by
        rw [norm_mul]
        exact mul_le_mul hn' ha (norm_nonneg _) (by norm_num)
      exact (norm_sub_le_of_le (norm_sub_le_of_le hv hk') hn'').trans (by linarith)
    · rw [internal_sub, internal_sub, internal_convolution, internal_convolution]
      have hk' : ‖internal k * internal b‖ ≤ 4 * 4 := by
        rw [norm_mul]
        exact mul_le_mul hl hj (norm_nonneg _) (by norm_num)
      have hn'' : ‖internal n * internal a‖ ≤ B * 4 := by
        rw [norm_mul]
        exact mul_le_mul hn hi (norm_nonneg _) hp.le
      exact (norm_sub_le_of_le (norm_sub_le_of_le h₂.le hk') hn'').trans (by linarith)
  rw [map_sub, map_sub, weight_convolution, weight_convolution] at hlast
  have ha' := Int.dvd_of_emod_eq_zero hc
  have hb' := Int.dvd_of_emod_eq_zero hf
  have hu' := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right ha' (weight n))
  have hv' := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right hb' (weight k))
  omega

end TDCSG.Five.GoldenPair

end
