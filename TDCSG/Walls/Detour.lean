/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Physics.ExteriorInfinity

/-!
# Active translation detours

Suppose a translation word of displacement `d` stays active along its entire
forward ray from `x`. For any translation word of displacement `c` transverse to
`d`, all sufficiently large natural multiples of `c` are realized by active words
at `x`. A fixed initial detour along `d` clears every test of the repeated second
word. The inverse detour is active at the far endpoint.
-/

@[expose] public section

open Filter TDCSG.Family

namespace TDCSG.Exterior

variable {n : ℕ} {r : ℝ} {w : List Letter} {x : ℂ}

/-- An exterior-active trajectory is exterior-active in reverse from its endpoint. -/
theorem Active.reverse_inverse (h : Active n r w x) :
    Active n r (w.reverse.map inverseLetter) (globalWord n w x) := by
  induction w generalizing x with
  | nil => trivial
  | cons l w ih =>
    obtain ⟨hx, hw⟩ := h
    have hs : step n r l x = l.glob n x := ite_eq_left hx
    rw [hs] at hw
    rw [List.reverse_cons, List.map_append, active_append]
    change Active n r (w.reverse.map inverseLetter) (globalWord n w (l.glob n x)) ∧ _
    have hi := ih hw
    refine ⟨hi, ?_⟩
    rw [globalWord, hi.run_eq]
    change Active n r [inverseLetter l]
      (globalWord n (w.reverse.map inverseLetter) (globalWord n w (l.glob n x)))
    rw [globalWord_reverse_inverse]
    have he : (inverseLetter l).center = l.center := by cases l <;> rfl
    exact ⟨by rwa [he, l.dist_glob], trivial⟩

/-- A nonzero translation ray eventually leaves every bounded set. -/
theorem far_along {x c : ℂ} (hc : c ≠ 0) (R : ℝ) :
    ∀ᶠ K : ℕ in atTop, R < ‖x + K * c‖ := by
  have hp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + ‖x‖) / ‖c‖)
  filter_upwards [eventually_ge_atTop N] with K hK
  have hlt := (div_lt_iff₀ hp).mp (hN.trans_le (Nat.cast_le.mpr hK))
  have hnorm := norm_sub_norm_le ((K : ℂ) * c) (-x)
  rw [norm_mul, Complex.norm_natCast, norm_neg, sub_neg_eq_add, add_comm] at hnorm
  linarith

private def repeated (w : List Letter) (m : ℕ) : List Letter :=
  (List.replicate m w).flatten

private theorem repeat_succ (w : List Letter) (m : ℕ) :
    repeated w (m + 1) = repeated w m ++ w := by
  simp [repeated, List.replicate_succ', List.flatten_append]

private theorem global_repeat {d : ℂ} (hw : ∀ z, globalWord n w z = z + d) (m : ℕ) (z : ℂ) :
    globalWord n (repeated w m) z = z + (m : ℂ) * d := by
  induction m with
  | zero => simp [repeated, globalWord]
  | succ m ih => rw [repeat_succ, globalWord_append, hw, ih, Nat.cast_succ]; ring

private theorem active_repeat {d : ℂ} (hw : ∀ z, globalWord n w z = z + d)
    (ha : ∀ k : ℕ, Active n r w (x + k * d)) (m : ℕ) :
    Active n r (repeated w m) x := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [repeat_succ, active_append, ih.run_eq, global_repeat hw]
    exact ⟨ih, ha m⟩

private theorem transverse_clearance {x d c : ℂ} (hd : (d * star c).im ≠ 0) (R : ℝ) :
    ∃ M : ℕ, ∀ j : ℕ, R < ‖x + M * d + j * c‖ := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hd
  have hp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨M, hM⟩ := exists_nat_gt ((R * ‖c‖ + |(x * star c).im|) / |(d * star c).im|)
  have hlt := (div_lt_iff₀ (abs_pos.mpr hd)).mp hM
  refine ⟨M, fun j ↦ (mul_lt_mul_iff_of_pos_right hp).mp ?_⟩
  have he : ((x + (M : ℂ) * d + (j : ℂ) * c) * star c).im =
      (x * star c).im + (M : ℝ) * (d * star c).im := by
    simp [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re]
    ring
  have hnorm := Complex.abs_im_le_norm ((x + (M : ℂ) * d + (j : ℂ) * c) * star c)
  rw [he, norm_mul, norm_star] at hnorm
  have htriangle := norm_sub_norm_le ((M : ℝ) * (d * star c).im) (-(x * star c).im)
  simp only [Real.norm_eq_abs] at htriangle
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_neg, sub_neg_eq_add, add_comm] at htriangle
  linarith

/-- All sufficiently large steps along a transverse translation can be taken from a
source supporting an active translation ray. -/
theorem detour {d c : ℂ} {u : List Letter}
    (hw : ∀ z, globalWord n w z = z + d)
    (ha : ∀ k : ℕ, Active n r w (x + k * d))
    (hu : ∀ z, globalWord n u z = z + c) (hd : (d * star c).im ≠ 0) :
    ∀ᶠ K : ℕ in atTop, ∃ v : List Letter, Active n r v x ∧
      ∀ z, globalWord n v z = z + K * c := by
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hd
  obtain ⟨R, hR⟩ := active_at_infinity n r u
  obtain ⟨M, hM⟩ := transverse_clearance (x := x) hd R
  obtain ⟨S, hS⟩ := active_at_infinity n r (repeated w M)
  filter_upwards [far_along (x := x) hc S] with K hK
  have hfirst := active_repeat hw ha M
  have hm : Active n r (repeated u K) (x + (M : ℂ) * d) :=
    active_repeat hu (fun j ↦ hR _ (hM j)) K
  have hreturn := (hS _ hK).reverse_inverse
  have hglobal (z : ℂ) :
      globalWord n (repeated w M ++ repeated u K) z = globalWord n (repeated w M) (z + K * c) := by
    rw [globalWord_append, global_repeat hu, global_repeat hw, global_repeat hw]
    ring
  refine ⟨repeated w M ++ repeated u K ++ (repeated w M).reverse.map inverseLetter, ?_, fun z ↦ ?_⟩
  · have hp : Active n r (repeated w M ++ repeated u K) x := by
      rw [active_append, hfirst.run_eq, global_repeat hw]
      exact ⟨hfirst, hm⟩
    rw [active_append, hp.run_eq, hglobal]
    exact ⟨hp, hreturn⟩
  · rw [globalWord_append, hglobal, globalWord_reverse_inverse]

end TDCSG.Exterior

end
