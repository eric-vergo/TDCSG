/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.CriticalRadius.ChordCopy
public import TDCSG.CriticalRadius.LocalCopy

/-!
# Scaled disk copies from folded walks

Two folded walks with distinct rotational parts and close endpoints realize a rotation of a
scaled disk. The resulting scaled copy transports an algebraic chord.
-/

@[expose] public section

open Complex Equiv Metric

namespace TDCSG.CriticalRadius.LocalCopy

open FoldedWalk (physical zeta)

private theorem exists_perm_realizing_step {n k : ℕ} {r : ℝ} :
    ∃ g ∈ GG n n r r, ∀ z : ℂ, ‖z‖ ≤ r / 2 → ‖FoldedWalk.step n k z‖ ≤ r / 2 →
      physical (FoldedWalk.step n k z) = -g (physical z) := by
  let a := permA n r ^ k
  have ha : a ∈ GG n n r r := pow_mem (permA_mem_GG n n r r) k
  obtain ⟨b, hb, hba⟩ := exists_neg_conjugate_mem_GG (inv_mem ha)
  refine ⟨b * a, mul_mem hb ha, fun z hz hw ↦ ?_⟩
  have he : a (physical (FoldedWalk.step n k z)) = -a (physical z) :=
    FoldedWalk.permA_pow_physical_step hz hw
  have h : (b * a) (physical z) = -physical (FoldedWalk.step n k z) := calc
    _ = b (-a (physical (FoldedWalk.step n k z))) := by rw [Perm.mul_apply, he, neg_neg]
    _ = _ := by rw [hba, Perm.coe_inv, a.symm_apply_apply]
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

private theorem exists_perm_realizing_word {n : ℕ} {r : ℝ} (w : List ℕ) :
    ∃ g ∈ GG n n r r, ∀ z : ℂ, FoldedWalk.WordValid n (r / 2) w z →
      physical (FoldedWalk.word n w z) = (-1 : ℂ) ^ w.length * g (physical z) := by
  induction w with
  | nil =>
    exact ⟨1, one_mem _, fun z _ ↦ by
      simp only [FoldedWalk.word_nil, List.length_nil, pow_zero, one_mul, Perm.one_apply]⟩
  | cons k w ih =>
    obtain ⟨a, ha, hstep⟩ := exists_perm_realizing_step (n := n) (k := k) (r := r)
    obtain ⟨b, hb, hword⟩ := ih
    obtain ⟨g, hg, hgb⟩ := exists_neg_conjugate_mem_GG hb
    have hneg (z : ℂ) : b (-z) = -g z := by
      simpa only [neg_neg] using (congrArg Neg.neg (hgb (-z))).symm
    refine ⟨g * a, mul_mem hg ha, fun z hz ↦ ?_⟩
    rw [FoldedWalk.word_cons, hword _ hz.2, hstep z hz.1 hz.2.norm_le, hneg,
      List.length_cons, pow_succ, Perm.mul_apply]
    ring

private theorem exists_perm_realizing_rotated_word {n j : ℕ} {b : ℂ} {r s : ℝ} {w : List ℕ}
    (hw : Even w.length) (hvalid : FoldedWalk.WordValid n s w (zeta n ^ j / 2 + zeta n ^ j * b)) :
    ∃ g ∈ GG n n r r, ∀ x : ℂ, ‖x - b‖ ≤ r / 2 - s →
      g (2 * x) = physical (FoldedWalk.word n w (zeta n ^ j / 2) + zeta n ^ j * x) := by
  obtain ⟨g, hg, hreal⟩ := exists_perm_realizing_word (n := n) (r := r) w
  let a := permA n r ^ j
  have ha : a ∈ GG n n r r := pow_mem (permA_mem_GG n n r r) j
  refine ⟨g * a⁻¹, mul_mem hg (inv_mem ha), fun x hx ↦ ?_⟩
  have hvalid' := wordValid_add hvalid (show ‖zeta n ^ j * (x - b)‖ ≤ r / 2 - s by
    rwa [norm_mul, norm_zeta_pow, one_mul])
  rw [add_sub_cancel, show zeta n ^ j / 2 + zeta n ^ j * b + zeta n ^ j * (x - b) =
    zeta n ^ j * (1 / 2 + x) by ring] at hvalid'
  have hword : FoldedWalk.word n w (zeta n ^ j * (1 / 2 + x)) =
      FoldedWalk.word n w (zeta n ^ j / 2) + zeta n ^ j * x := by
    rw [show zeta n ^ j * (1 / 2 + x) = zeta n ^ j / 2 + zeta n ^ j * x by ring,
      word_add, hw.neg_one_pow, one_mul]
  have hrotate : a (physical (zeta n ^ j * (1 / 2 + x))) = 2 * x := by
    dsimp only [a]
    rw [FoldedWalk.permA_pow_physical hvalid'.norm_le, ← mul_assoc,
      FoldedWalk.factor_pow_mul_zeta_pow, one_mul]
    unfold physical
    ring
  rw [Perm.mul_apply, ← hrotate, Perm.coe_inv, a.symm_apply_apply, ← hword, hreal _ hvalid',
    hw.neg_one_pow, one_mul]

private theorem word_isAlgebraic {n : ℕ} (hζ : IsAlgebraic ℚ (zeta n)) (w : List ℕ)
    {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ (FoldedWalk.word n w z) := by
  induction w generalizing z with
  | nil => exact hz
  | cons k w ih => exact ih ((hζ.pow k).sub hz)

/-- Two even folded words realize a scaled right disk generator with a nonzero algebraic
scale if their relative rotation gives the clockwise turn and the scaled disk fits
within the available radius margin around the chosen shift `b`. -/
theorem exists_algebraic_scaled_right_of_shifted_words
    {n j k m : ℕ} {R r s : ℝ} {u b : ℂ}
    {w v : List ℕ} (hn : n ≠ 0) (hw : Even w.length) (hv : Even v.length)
    (hvalidw : FoldedWalk.WordValid n s w (zeta n ^ j / 2 + zeta n ^ j * b))
    (hvalidv : FoldedWalk.WordValid n s v (zeta n ^ k / 2 + zeta n ^ k * b))
    (hrot : zeta n ^ j = zeta n ^ k * u) (hpow : u ^ m = Letter.factor n .a)
    (hparts : zeta n ^ k ≠ zeta n ^ j) :
    let d := FoldedWalk.word n w (zeta n ^ j / 2) - FoldedWalk.word n v (zeta n ^ k / 2)
    let c := d / (zeta n ^ k - zeta n ^ j)
    d ≠ 0 → (∀ x : ℂ, ‖x - c‖ ≤ R * ‖c‖ → ‖x - b‖ ≤ r / 2 - s) →
    ∃ (C : ℂ) (g : Perm ℂ), C ≠ 0 ∧ IsAlgebraic ℚ C ∧ g ∈ GG n n r r ∧
      ∀ z ∈ rightDisk R, g (C * z) = C * permB n R z := by
  intro d c hd hfit
  have hc : c ≠ 0 := div_ne_zero hd (sub_ne_zero.mpr hparts)
  have hζ : IsAlgebraic ℚ (zeta n) :=
    isAlgebraic_of_pow_eq_one hn (FoldedWalk.zeta_pow_order hn)
  have hstart (l : ℕ) : IsAlgebraic ℚ (zeta n ^ l / 2) := by
    rw [div_eq_mul_inv]
    exact (hζ.pow l).mul (isAlgebraic_natCast 2).inv
  have hda : IsAlgebraic ℚ d :=
    (word_isAlgebraic hζ w (hstart j)).sub (word_isAlgebraic hζ v (hstart k))
  have hca : IsAlgebraic ℚ c := by
    dsimp only [c]
    rw [div_eq_mul_inv]
    exact hda.mul ((hζ.pow k).sub (hζ.pow j)).inv
  have hu : ‖u‖ = 1 := by
    have h := congrArg (fun z : ℂ ↦ ‖z‖) hrot
    simpa only [norm_mul, norm_zeta_pow, one_mul] using h.symm
  have hcenter : (zeta n ^ k - zeta n ^ j) * c = d := by
    dsimp only [c]
    field_simp [sub_ne_zero.mpr hparts]
  obtain ⟨gW, hgW, hgw⟩ := exists_perm_realizing_rotated_word (r := r) hw hvalidw
  obtain ⟨gV, hgV, hgv⟩ := exists_perm_realizing_rotated_word (r := r) hv hvalidv
  let g := gV⁻¹ * gW
  have hg : g ∈ GG n n r r := mul_mem (inv_mem hgV) hgW
  have hstep {x : ℂ} (hx : ‖x - c‖ ≤ R * ‖c‖) :
      g (2 * x) = 2 * (c + u * (x - c)) := by
    let y := c + u * (x - c)
    have hy : ‖y - c‖ ≤ R * ‖c‖ := by
      simpa only [y, add_sub_cancel_left, norm_mul, hu, one_mul] using hx
    have hjoined : FoldedWalk.word n w (zeta n ^ j / 2) + zeta n ^ j * x =
        FoldedWalk.word n v (zeta n ^ k / 2) + zeta n ^ k * y := calc
      _ = FoldedWalk.word n v (zeta n ^ k / 2) + d + (zeta n ^ k * u) * x := by
        rw [← hrot]
        dsimp only [d]
        ring
      _ = _ := by rw [← hcenter, hrot]; dsimp only [y]; ring
    change (gV⁻¹ * gW) (2 * x) = 2 * y
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq, hgw x (hfit x hx), hgv y (hfit y hy), hjoined]
  have hturn {x : ℂ} (hx : ‖x - c‖ ≤ R * ‖c‖) (l : ℕ) :
      (g ^ l) (2 * x) = 2 * (c + u ^ l * (x - c)) := by
    induction l with
    | zero => simp only [pow_zero, Perm.one_apply, one_mul, add_sub_cancel]
    | succ l ih =>
      have hb : ‖c + u ^ l * (x - c) - c‖ ≤ R * ‖c‖ := by
        simpa only [add_sub_cancel_left, norm_mul, norm_pow, hu, one_pow, one_mul] using hx
      rw [pow_succ' g l, Perm.mul_apply, ih, hstep hb, pow_succ' u l]
      ring
  refine ⟨2 * c, g ^ m, mul_ne_zero (by norm_num) hc, (isAlgebraic_natCast 2).mul hca,
    pow_mem hg m, fun z hz ↦ ?_⟩
  have hnorm : ‖z - 1‖ ≤ R := by
    simpa only [rightDisk, mem_closedBall, rightCenter, dist_eq_norm] using hz
  have hzfit : ‖c * z - c‖ ≤ R * ‖c‖ := calc
    _ = ‖z - 1‖ * ‖c‖ := by rw [← norm_mul, show c * z - c = (z - 1) * c by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  rw [show (2 * c) * z = 2 * (c * z) by ring, hturn hzfit m, hpow, permB_apply, genB,
    diskRotation_of_mem hz]
  change 2 * (c + Letter.factor n .a * (c * z - c)) =
    2 * c * (1 + Letter.factor n .a * (z - 1))
  ring

/-- Two even folded words realize a scaled right disk generator with a nonzero algebraic
scale if their relative rotation gives the clockwise turn and the scaled disk fits within
the available radius margin. -/
theorem exists_algebraic_scaled_right_of_close_folded_words
    {n j k m : ℕ} {R r s : ℝ} {u : ℂ}
    {w v : List ℕ} (hn : n ≠ 0) (hw : Even w.length) (hv : Even v.length)
    (hvalidw : FoldedWalk.WordValid n s w (zeta n ^ j / 2))
    (hvalidv : FoldedWalk.WordValid n s v (zeta n ^ k / 2))
    (hrot : zeta n ^ j = zeta n ^ k * u) (hpow : u ^ m = Letter.factor n .a)
    (hparts : zeta n ^ k ≠ zeta n ^ j) :
    let d := FoldedWalk.word n w (zeta n ^ j / 2) - FoldedWalk.word n v (zeta n ^ k / 2)
    d ≠ 0 → (1 + R) * (‖d‖ / ‖zeta n ^ k - zeta n ^ j‖) ≤ r / 2 - s →
    ∃ (C : ℂ) (g : Perm ℂ), C ≠ 0 ∧ IsAlgebraic ℚ C ∧ g ∈ GG n n r r ∧
      ∀ z ∈ rightDisk R, g (C * z) = C * permB n R z := by
  intro d hd hmargin
  refine exists_algebraic_scaled_right_of_shifted_words (b := 0) (s := s) hn hw hv
    (by simpa using hvalidw) (by simpa using hvalidv) hrot hpow hparts hd ?_
  intro x hx
  rw [sub_zero]
  let c := d / (zeta n ^ k - zeta n ^ j)
  calc
    ‖x‖ = ‖x - c + c‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ R * ‖c‖ + ‖c‖ := add_le_add_left hx _
    _ = (1 + R) * ‖c‖ := by ring
    _ ≤ r / 2 - s := by simpa only [c, norm_div] using hmargin

/-- Two even folded words with a nonzero endpoint gap transport an algebraic chord if
their relative rotation generates the clockwise turn and the scaled disks fit within the
available radius margin. -/
theorem hasAlgebraicChord_of_close_folded_words {n j k m : ℕ} {R r s : ℝ} {u : ℂ}
    {w v : List ℕ} (hn : n ≠ 0) (hw : Even w.length) (hv : Even v.length)
    (hvalidw : FoldedWalk.WordValid n s w (zeta n ^ j / 2))
    (hvalidv : FoldedWalk.WordValid n s v (zeta n ^ k / 2))
    (hrot : zeta n ^ j = zeta n ^ k * u) (hpow : u ^ m = Letter.factor n .a)
    (hparts : zeta n ^ k ≠ zeta n ^ j) (hmodel : HasAlgebraicChord n R) :
    let d := FoldedWalk.word n w (zeta n ^ j / 2) - FoldedWalk.word n v (zeta n ^ k / 2)
    d ≠ 0 → (1 + R) * (‖d‖ / ‖zeta n ^ k - zeta n ^ j‖) ≤ r / 2 - s →
    HasAlgebraicChord n r := by
  intro d hd hmargin
  obtain ⟨C, g, hC, hCa, hg, himpl⟩ :=
    exists_algebraic_scaled_right_of_close_folded_words hn hw hv hvalidw hvalidv hrot hpow
      hparts hd hmargin
  exact hmodel.of_scaled_right hC hCa hg himpl

end TDCSG.CriticalRadius.LocalCopy

end
