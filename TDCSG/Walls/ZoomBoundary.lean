/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.3 Astra
-/
module

public import TDCSG.Walls.DepthWindow
public import TDCSG.Walls.SwitchLength
public import Mathlib.Data.Fin.Tuple.Sort
import TDCSG.Walls.StarLowerAffine
import TDCSG.CriticalRadius.IntervalOrbit

/-!
# A sharp obstruction to the signed depth of fivefold endpoints

Read the word backwards, recording signed edge counts of the affine suffix. An endpoint is
`(1 - zeta) * proj a`. Subtracting the median gives the unique shortest
coordinate representative. At that budget a nonzero endpoint needs an
occupied edge incident to the initial slope. These bounds apply to actual
words at every radius, even with idle turns.
-/

@[expose] public section

open Metric TDCSG.CriticalRadius

namespace TDCSG.Five.Label

/-- Signed edge counts with the middle coordinate in sorted order subtracted. -/
def medianCounts (a : Label) : Label := fun i ↦ a i - a (Tuple.sort a 2)

@[simp] theorem proj_medianCounts (a : Label) : proj (medianCounts a) = proj a := by
  let c : Label := fun _ ↦ a (Tuple.sort a 2)
  have hc : proj c = 0 := by
    unfold c
    rw [proj_apply, ← Finset.mul_sum, Fin.sum_univ_five, dir_zero,
      show dir 1 = zeta from pow_one zeta,
      show 1 + zeta + dir 2 + dir 3 + dir 4 = 0 from one_add_zeta_add, mul_zero]
  change proj (a - c) = proj a
  rw [map_sub, hc, sub_zero]

private theorem counts_shift {a b : Label} (h : proj b = proj a) (i j : Fin 5) :
    b i - a i = b j - a j := by
  have hz : proj (b - a) = 0 := by rw [map_sub, h, sub_self]
  have hs : (fun k ↦ (b - a) (k + (j - i)) : Label) = b - a := by
    apply eq_of_weight_proj (weight_shift _ _)
    rw [← proj_mul_conj_dir, hz, zero_mul]
  simpa only [add_sub_cancel, Pi.sub_apply] using (congrFun hs i).symm

private theorem sum_ordered (b : Label) (p : Equiv.Perm (Fin 5)) :
    switchLength b = (b (p 0)).natAbs + (b (p 1)).natAbs + (b (p 2)).natAbs +
      (b (p 3)).natAbs + (b (p 4)).natAbs := by
  rw [switchLength, ← Fintype.sum_equiv p (fun i ↦ (b (p i)).natAbs) _ (fun _ ↦ rfl),
    Fin.sum_univ_five]

/-- Shifting away from the median costs at least the absolute value of the shift. -/
theorem medianCounts_add_le {a b : Label} (h : proj b = proj a) :
    switchLength (medianCounts a) + (b (Tuple.sort a 2)).natAbs ≤ switchLength b := by
  let p := Tuple.sort a
  have pair (i j : Fin 5) (hi : i ≤ 2) (hj : 2 ≤ j) :
      (medianCounts a (p i)).natAbs + (medianCounts a (p j)).natAbs ≤
        (b (p i)).natAbs + (b (p j)).natAbs := by
    have h₁ : a (p i) ≤ a (p 2) := Tuple.monotone_sort a hi
    have h₂ : a (p 2) ≤ a (p j) := Tuple.monotone_sort a hj
    have := counts_shift h (p i) (p j)
    change (a (p i) - a (p 2)).natAbs + (a (p j) - a (p 2)).natAbs ≤ _
    omega
  have h₀ : medianCounts a (p 2) = 0 := sub_self _
  rw [sum_ordered _ p, sum_ordered b p, h₀, Int.natAbs_zero]
  have := pair 0 4 (by decide) (by decide)
  have := pair 1 3 (by decide) (by decide)
  change _ + (b (p 2)).natAbs ≤ _
  omega

/-- The coordinate minimum is unique, including when several entries are equal. -/
theorem switchLength_eq_medianCounts_iff {a b : Label} (h : proj b = proj a) :
    switchLength b = switchLength (medianCounts a) ↔ b = medianCounts a := by
  refine ⟨fun he ↦ ?_, fun he ↦ congrArg switchLength he⟩
  have hb := medianCounts_add_le h
  have hz : b (Tuple.sort a 2) = 0 := by omega
  funext i
  have := counts_shift h i (Tuple.sort a 2)
  unfold medianCounts
  omega

private theorem turn_edge (d : Fin 5) (l : Letter) :
    ∃ (j i : Fin 5) (v : Label), dir j = dir d * l.factor 5 ∧
      (d = 0 → i = 0 ∨ i = 4) ∧ (v = basis i ∨ v = -basis i) ∧
      (1 - zeta) * proj v = (dir d - dir j) * l.center := by
  have step : ∃ j i : Fin 5, dir j = dir d * l.factor 5 ∧
      (d = 0 → i = 0 ∨ i = 4) ∧
      (dir d - dir j = (1 - zeta) * dir i ∨ dir d - dir j = -((1 - zeta) * dir i)) := by
    have hf : l.factor 5 = zeta ^ 4 ∨ l.factor 5 = zeta := by
      cases l <;> simp [Letter.factor, exp_rotationAngle_five, exp_two_pi_I_div_five]
    rcases hf with hf | hf
    · refine ⟨d - 1, d - 1, ?_, by rintro rfl; decide, Or.inr ?_⟩
      · simpa only [hf, sub_add_cancel] using (dir_add_one_mul_zeta_pow_four (d - 1)).symm
      have he := dir_add_one (d - 1)
      rw [sub_add_cancel] at he
      linear_combination he
    · refine ⟨d + 1, d, by rw [hf, dir_add_one, mul_comm], fun h ↦ Or.inl h, Or.inl ?_⟩
      rw [dir_add_one]
      ring
  obtain ⟨j, i, hj, hi, hs⟩ := step
  have hc : l.center = -1 ∨ l.center = 1 := by cases l <;> first | left; rfl | right; rfl
  rcases hs with hs | hs <;> rcases hc with hc | hc
  · exact ⟨j, i, -basis i, hj, hi, Or.inr rfl, by simp [hs, hc]⟩
  · exact ⟨j, i, basis i, hj, hi, Or.inl rfl, by simp [hs, hc]⟩
  · exact ⟨j, i, basis i, hj, hi, Or.inl rfl, by simp [hs, hc]⟩
  · exact ⟨j, i, -basis i, hj, hi, Or.inr rfl, by simp [hs, hc]⟩

private theorem no_cancellation {a v : Label}
    (h : switchLength (a + v) = switchLength a + switchLength v)
    (k : Fin 5) (hk : (a + v) k = 0) : a k = 0 ∧ v k = 0 := by
  have he : (a k).natAbs + (v k).natAbs = 0 := by
    by_contra hn
    apply not_lt_of_ge h.ge
    unfold switchLength
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum (fun i _ ↦ Int.natAbs_add_le _ _)
    exact ⟨k, Finset.mem_univ k, by simp only [Pi.add_apply] at hk; omega⟩
  omega

private theorem globalWord_edge_counts (w : List Letter) :
    ∃ (d : Fin 5) (a : Label),
      (∀ z, globalWord 5 w z = dir d * z + (1 - zeta) * proj a) ∧
      switchLength a ≤ w.length ∧
      (switchLength a = w.length → a 0 = 0 → a 4 = 0 → w = [] ∧ d = 0) := by
  induction w with
  | nil => exact ⟨0, 0, by simp [globalWord]⟩
  | cons l w ih =>
    obtain ⟨d, a, hg, ha, ht⟩ := ih
    obtain ⟨j, i, v, hj, hi, hv, hp⟩ := turn_edge d l
    have hv₁ : switchLength v = 1 := by rcases hv with rfl | rfl <;> simp
    refine ⟨j, a + v, ?_, ?_, ?_⟩
    · intro z
      rw [globalWord, hg, Letter.glob, map_add, mul_add (1 - zeta), hp, hj]
      ring
    · exact (switchLength_add_le a v).trans (by rw [hv₁, List.length_cons]; omega)
    · intro he h₀ h₄
      have := switchLength_add_le a v
      rw [List.length_cons] at he
      have hc : switchLength (a + v) = switchLength a + switchLength v := by omega
      obtain ⟨ha₀, hv₀⟩ := no_cancellation hc 0 h₀
      obtain ⟨ha₄, hv₄⟩ := no_cancellation hc 4 h₄
      obtain ⟨_, hd⟩ := ht (by omega) ha₀ ha₄
      rcases hi hd with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp [basis_apply] at hv₀ hv₄

private theorem chord_ne_zero : (1 : ℂ) - zeta ≠ 0 := by
  intro h
  have := one_add_zeta_add
  rw [← sub_eq_zero.mp h] at this
  norm_num at this

private theorem depth_counts {a : Label} {r : ℝ} {n : ℕ}
    (hx : (1 - zeta) * proj a ∈ depthImage r n) :
    ∃ b : Label, proj b = proj a ∧ switchLength b ≤ n ∧
      (switchLength b = n → b 0 = 0 → b 4 = 0 → proj a = 0) := by
  obtain ⟨w, hw, he⟩ := hx
  obtain ⟨v, hv, -, hg⟩ := exists_short_globalWord r w 0
  obtain ⟨d, b, hb, hl, ht⟩ := globalWord_edge_counts v
  rw [hb, mul_zero, zero_add, he] at hg
  refine ⟨b, mul_left_cancel₀ chord_ne_zero hg, hl.trans (hv.trans hw), ?_⟩
  intro h h₀ h₄
  have hv₀ := (ht (by omega) h₀ h₄).1
  have hz : (1 - zeta) * proj a = 0 := by
    rw [← hg, ← zero_add ((1 - zeta) * proj b), ← mul_zero (dir d), ← hb, hv₀]
    simp [globalWord]
  exact (mul_eq_zero.mp hz).resolve_left chord_ne_zero

/-- Every actual word reaching this endpoint pays at least the median cost. -/
theorem medianCounts_le_depth {a : Label} {r : ℝ} {n : ℕ}
    (hx : (1 - zeta) * proj a ∈ depthImage r n) :
    switchLength (medianCounts a) ≤ n := by
  obtain ⟨b, hp, hb, -⟩ := depth_counts hx
  exact (Nat.le_add_right _ _).trans ((medianCounts_add_le hp).trans hb)

/-- The median cost is unattainable if both edges incident to slope zero are missing
and the endpoint is nonzero. -/
theorem medianCounts_lt_depth {a : Label} {r : ℝ} {n : ℕ}
    (hx : (1 - zeta) * proj a ∈ depthImage r n) (ha : proj a ≠ 0)
    (h₀ : medianCounts a 0 = 0) (h₄ : medianCounts a 4 = 0) :
    switchLength (medianCounts a) < n := by
  obtain ⟨b, hp, hb, ht⟩ := depth_counts hx
  have := medianCounts_add_le hp
  by_contra! hn
  have he := (switchLength_eq_medianCounts_iff hp).mp (by omega)
  exact ha (ht (by omega) (he ▸ h₀) (he ▸ h₄))

/-- On a three-edge path missing slope zero, the extra turn is compulsory.
The two equal outer counts can have either sign. -/
theorem missing_triple_depth {u v : ℤ} {r : ℝ} {n : ℕ}
    (hs : 0 < u ∧ 0 < v ∨ u < 0 ∧ v < 0)
    (hx : (1 - zeta) * proj ![0, u, -v, u, 0] ∈ depthImage r n) :
    2 * u.natAbs + v.natAbs + 1 ≤ n := by
  obtain ⟨b, hp, hb, ht⟩ := depth_counts hx
  have he (i : Fin 5) := counts_shift hp i 0
  have h₁ := he 1
  have h₂ := he 2
  have h₃ := he 3
  have h₄ := he 4
  norm_num at h₁ h₂ h₃ h₄
  rw [switchLength, Fin.sum_univ_five] at hb
  by_contra! hn
  have h₀ : b 0 = 0 := by omega
  have hlen : switchLength b = n := by rw [switchLength, Fin.sum_univ_five]; omega
  have hz := ht hlen h₀ (by omega)
  have hp₀ := counts_shift (hz.trans (map_zero proj).symm) 1 0
  norm_num at hp₀
  omega

private theorem valid_of_length (w : List Letter) {z : ℂ} {r : ℝ}
    (h : ‖z‖ + 2 * w.length + 1 ≤ r) : WordValid 5 r w z z := by
  induction w generalizing z with
  | nil => trivial
  | cons l w ih =>
    have hc : ‖l.center‖ = 1 := by
      cases l <;> simp [Letter.center, leftCenter, rightCenter]
    rw [List.length_cons, Nat.cast_succ] at h
    have hm : z ∈ closedBall l.center r := by
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le ..).trans (by rw [hc]; linarith)
    refine ⟨hm, hm, ih ?_⟩
    have he := norm_add_le l.center (l.factor 5 * (z - l.center))
    rw [norm_mul, Letter.norm_factor, one_mul, hc] at he
    have hs := norm_sub_le z l.center
    rw [hc] at hs
    unfold Letter.glob
    linarith

/-- A shortest word for counts of median cost six needs exactly one extra letter. -/
theorem missing_triple_seven {r : ℝ} (hr : 15 ≤ r) (n : ℕ) :
    (1 - zeta) * proj ![0, 2, -2, 2, 0] ∈ depthImage r n ↔ 7 ≤ n := by
  constructor
  · intro hx
    have h := missing_triple_depth (u := 2) (v := 2) (by decide) hx
    exact h
  · intro hn
    let w : List Letter := [.aInv, .bInv, .aInv, .b, .aInv, .bInv, .aInv]
    have hw : WordValid 5 r w 0 0 := valid_of_length w (by norm_num [w]; exact hr)
    refine ⟨w, hn, ?_⟩
    rw [IntervalWalk.applyWord_eq_globalWord_of_valid hw]
    simp [w, globalWord, Letter.glob, Letter.center, Letter.factor, leftCenter, rightCenter,
      exp_two_pi_I_div_five, exp_rotationAngle_five, proj_apply, Fin.sum_univ_five, dir]
    ring_nf
    rw [← zeta_pow_mod 7, ← zeta_pow_mod 8, ← zeta_pow_mod 9, ← zeta_pow_mod 10]
    norm_num
    ring

end TDCSG.Five.Label

end
