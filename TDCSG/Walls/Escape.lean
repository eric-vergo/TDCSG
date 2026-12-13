/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Physics.ExteriorCuts

/-!
# Escape by a repeated exterior word

Every point outside at least one closed disk admits an active translation word
which stays active throughout its forward orbit.
-/

@[expose] public section

open TDCSG.Family
open scoped RealInnerProductSpace

namespace TDCSG.Exterior

private theorem outward_edge {n : ℕ} (hn : 1 < n) (u v : ℂ) (hv : v ≠ 0) :
    ∃ j : ℕ, let p := zeta n ^ j * v
             let d := p - zeta n * p
             d ≠ 0 ∧ 0 ≤ ⟪u, p⟫ ∧ 0 ≤ ⟪u, d⟫ ∧ 0 ≤ ⟪p, d⟫ := by
  let f (i : ℕ) := zeta n ^ i * v
  have hne : zeta n ≠ 1 := factor_ne_one hn .aInv
  have hpos : 0 < n := by omega
  have hs : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hpos.ne'
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ (fun i ↦ ⟪u, f i⟫) hs
  have hnorm (i : ℕ) : ‖f i‖ = ‖v‖ := by
    simp [f, zeta, norm_pow, Letter.norm_factor]
  have hnext : zeta n * f j = f (j + 1) := by simp [f, pow_succ', mul_assoc]
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · have hp : f j ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact norm_pos_iff.mpr hv)
    exact sub_ne_zero.mpr fun he ↦ hne (mul_right_cancel₀ hp (he.symm.trans (one_mul _).symm))
  · by_contra! h
    have hsum : (∑ i ∈ Finset.range n, ⟪u, f i⟫) < 0 :=
      Finset.sum_neg (fun i hi ↦ (hmax i hi).trans_lt h) hs
    rw [← inner_sum] at hsum
    simp only [f, ← Finset.sum_mul, geom_sum_eq hne, zeta_pow hpos, sub_self, zero_div,
      zero_mul, inner_zero_right, lt_self_iff_false] at hsum
  · change 0 ≤ ⟪u, f j - zeta n * f j⟫
    rw [inner_sub_right, hnext, sub_nonneg]
    have hj' := Finset.mem_range.mp hj
    rcases (Nat.succ_le_of_lt hj').eq_or_lt with he | hl
    · rw [show j + 1 = n from he, show f n = f 0 by simp [f, zeta_pow hpos]]
      exact hmax 0 (Finset.mem_range.mpr hpos)
    · exact hmax _ (Finset.mem_range.mpr hl)
  · change 0 ≤ ⟪f j, f j - zeta n * f j⟫
    rw [hnext, inner_sub_right, real_inner_self_eq_norm_sq]
    have h := norm_sub_sq_real (f j) (f (j + 1))
    rw [hnorm, hnorm] at h
    rw [hnorm]
    linarith [sq_nonneg ‖f j - f (j + 1)‖]

private theorem norm_le_outward (u d : ℂ) (h : 0 ≤ ⟪u, d⟫) (k : ℕ) :
    ‖u‖ ≤ ‖u + k * d‖ := by
  have ht : 0 ≤ ⟪u, (k : ℂ) * d⟫ := by
    rw [← Complex.ofReal_natCast, ← Complex.real_smul, real_inner_smul_right]
    exact mul_nonneg (by positivity) h
  nlinarith [norm_nonneg (u + k * d), norm_add_sq_real u ((k : ℂ) * d),
    sq_nonneg ‖(k : ℂ) * d‖]

private theorem block_formula (n k : ℕ) (l : Letter) (x : ℂ) :
    globalWord n (List.replicate k l) x = l.center + l.factor n ^ k * (x - l.center) := by
  induction k generalizing x with
  | zero => simp [globalWord]
  | succ k ih => rw [List.replicate_succ, globalWord, ih, Letter.glob, pow_succ]; ring

private theorem block_active {r : ℝ} {x : ℂ} (n k : ℕ) (l : Letter)
    (h : r < dist x l.center) : Active n r (List.replicate k l) x := by
  induction k generalizing x with
  | zero => simp [Active]
  | succ k ih =>
    rw [List.replicate_succ, Active, step, ite_eq_left h]
    exact ⟨h, ih (by rwa [Letter.dist_glob])⟩

private theorem outward_turn {n : ℕ} (hn : 1 < n) (l m : Letter)
    (hlm : l = .a ∧ m = .b ∨ l = .b ∧ m = .a) (x : ℂ) :
    ∃ j : ℕ, let p := zeta n ^ j * (l.center - m.center)
             let d := p - zeta n * p
             d ≠ 0 ∧ 0 ≤ ⟪x - l.center, d⟫ ∧ 0 ≤ ⟪p, d⟫ ∧
               pull n (List.replicate j l) m = l.center - p ∧
               ‖x - l.center‖ < ‖x - l.center + p‖ := by
  have hab : l.center ≠ m.center := by
    rcases hlm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [Letter.center, leftCenter, rightCenter]
  obtain ⟨j, hd, hp, hu, hv⟩ :=
    outward_edge hn (x - l.center) (l.center - m.center) (sub_ne_zero.mpr hab)
  let p := zeta n ^ j * (l.center - m.center)
  refine ⟨j, hd, hu, hv, ?_, ?_⟩
  · have ha : (inverseLetter l).factor n = zeta n := by
      rcases hlm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    have hq := pull_block n [] l m j
    simp only [List.nil_append, List.reverse_nil, List.map_nil, globalWord, ha] at hq
    rw [hq]
    ring
  · have hne : p ≠ 0 := by
      intro h
      change p - zeta n * p ≠ 0 at hd
      simp [h] at hd
    change 0 ≤ ⟪x - l.center, p⟫ at hp
    change ‖x - l.center‖ < ‖x - l.center + p‖
    nlinarith [norm_nonneg (x - l.center + p), norm_add_sq_real (x - l.center) p,
      norm_pos_iff.mpr hne]

/-- A turn about one centre makes the distance to the other centre strictly larger
than the original radius, even for a point on the test circle. -/
theorem exists_far_turn {n : ℕ} (hn : 1 < n) (l m : Letter)
    (hlm : l = .a ∧ m = .b ∨ l = .b ∧ m = .a) (x : ℂ) :
    ∃ j : ℕ, dist x l.center < dist (globalWord n (List.replicate j l) x) m.center := by
  obtain ⟨j, -, -, -, hq, hlt⟩ := outward_turn hn l m hlm x
  refine ⟨j, ?_⟩
  rw [← dist_pull, hq, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm]
  exact hlt

private theorem escape_from {n : ℕ} {r : ℝ} {x : ℂ} (hn : 1 < n)
    (l m : Letter) (hlm : l = .a ∧ m = .b ∨ l = .b ∧ m = .a)
    (hx : r < dist x l.center) :
    ∃ d : ℂ, d ≠ 0 ∧ ∃ w : List Letter, (∀ z, globalWord n w z = z + d) ∧
      ∀ k : ℕ, Active n r w (x + k * d) := by
  let c := inverseLetter l
  have hc : c.center = l.center := by cases l <;> rfl
  have ha : (inverseLetter l).factor n = zeta n := by
    rcases hlm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have h : zeta n * Letter.factor n .a = 1 := by
    simp [zeta, Letter.factor, ← Complex.exp_add]
  have hb : zeta n * m.factor n = 1 := by
    rcases hlm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h
  have hac : zeta n * l.factor n = 1 := by
    rcases hlm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h
  obtain ⟨j, hd, hu, hv, hq, hlt⟩ := outward_turn hn l m hlm x
  let p := zeta n ^ j * (l.center - m.center)
  let d := p - zeta n * p
  let w := List.replicate j l ++ [m]
  let t := List.replicate (j + 1) c
  have hword (z : ℂ) : globalWord n (w ++ t) z = z + d := by
    have he : zeta n ^ j * l.factor n ^ j = 1 := by rw [← mul_pow, hac, one_pow]
    unfold w t
    rw [globalWord_append, globalWord_append, block_formula, block_formula, globalWord,
      globalWord, Letter.glob, hc, show c.factor n = zeta n from ha, pow_succ]
    unfold d p
    linear_combination zeta n ^ j * (l.center - m.center + l.factor n ^ j * (z - l.center)) * hb +
      (z - l.center) * he
  have hfar (k : ℕ) : r < dist (x + k * d) l.center := by
    rw [dist_eq_norm, add_sub_right_comm]
    exact hx.trans_le (by rw [dist_eq_norm]; exact norm_le_outward _ _ hu k)
  refine ⟨d, hd, w ++ t, hword, fun k ↦ ?_⟩
  have hw : Active n r w (x + k * d) := by
    refine (active_snoc ..).mpr ⟨block_active n j l (hfar k), ?_⟩
    change pull n (List.replicate j l) m = l.center - p at hq
    rw [hq, dist_eq_norm, show x + k * d - (l.center - p) =
      x - l.center + p + k * d by ring]
    rw [dist_eq_norm] at hx
    exact (hx.trans hlt).trans_le (norm_le_outward _ _ (by
      rw [inner_add_left]; exact add_nonneg hu hv) k)
  refine (active_append ..).mpr ⟨hw, block_active n (j + 1) c ?_⟩
  rw [hw.run_eq, ← (isometry_global n t).dist_eq, ← globalWord_append, hword,
    show globalWord n t c.center = c.center by simp [t, block_formula], hc]
  simpa [add_mul, add_assoc] using hfar (k + 1)

/-- A single nonzero translation word gives an infinite active ray from any point
outside at least one of the two closed disks. -/
theorem exists_escape {n : ℕ} {r : ℝ} {x : ℂ} (hn : 1 < n)
    (hx : r < dist x (-1 : ℂ) ∨ r < dist x (1 : ℂ)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∃ w : List Letter, (∀ z, globalWord n w z = z + d) ∧
      ∀ k : ℕ, Active n r w (x + k * d) := by
  rcases hx with hx | hx
  · exact escape_from hn .a .b (.inl ⟨rfl, rfl⟩) hx
  · exact escape_from hn .b .a (.inr ⟨rfl, rfl⟩) hx

end TDCSG.Exterior

end
