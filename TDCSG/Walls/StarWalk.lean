/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI GPT-6.2 Sol
-/
module

public import TDCSG.Walls.StarCode
import TDCSG.CriticalRadius.StrictOrbit
import Mathlib.Order.Interval.Set.Infinite

/-!
# An infinite walk on a compact set of internal coordinates

For any finite exceptional set, a compact subset of the internal disk of radius `6 / 5`
avoids the exceptions and supports an infinite walk using signed basis steps. The real
phase advances by `1` or retreats by `φ - 1`, while the physical projection strictly
increases. Thus a common disk radius realizing all positive basis steps within this
compact set has an infinite orbit under any injective complex affine encoding.
-/

@[expose] public section

open Complex Set Metric TDCSG.CriticalRadius
open scoped goldenRatio

namespace TDCSG.Five.Label

private theorem internal_basis_zero : internal (basis 0) = 1 := by
  rw [internal_basis, dir_zero, one_pow]

private theorem internal_basis_two : internal (basis 2) = zeta ^ 4 := by
  rw [internal_basis, show dir 2 = zeta ^ 2 by rfl, ← pow_mul]

private theorem internal_basis_three : internal (basis 3) = zeta := by
  rw [internal_basis, show dir 3 = zeta ^ 3 by rfl, ← pow_mul, ← zeta_pow_mod]
  norm_num

private theorem internal_basis_two_add_three :
    internal (basis 2) + internal (basis 3) = ((φ - 1 : ℝ) : ℂ) := by
  rw [internal_basis_two, internal_basis_three, add_comm, zeta_add_zeta_pow_four, ofReal_sub,
    ofReal_one]

private noncomputable def walkPoint (b t : ℝ) : ℂ := (t : ℂ) + (b : ℂ) * I

private noncomputable def walkPatch (b : ℝ) : Set ℂ :=
  walkPoint b '' Icc (-1) 1 ∪ (fun t ↦ walkPoint b t - internal (basis 2)) '' Icc 0 1

private theorem walkPoint_mem {b t : ℝ} (ht : t ∈ Icc (-1) 1) :
    walkPoint b t ∈ walkPatch b := Or.inl ⟨t, ht, rfl⟩

private theorem walkPatch_isCompact (b : ℝ) : IsCompact (walkPatch b) := by
  have h : Continuous (walkPoint b) := continuous_ofReal.add continuous_const
  exact (isCompact_Icc.image h).union (isCompact_Icc.image (h.sub continuous_const))

private theorem norm_sub_basis_two_le {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖(t : ℂ) - internal (basis 2)‖ ≤ 119 / 100 := by
  have h : ‖(t : ℂ) - internal (basis 2)‖ ^ 2 = t ^ 2 + 1 - t * (φ - 1) := by
    rw [internal_basis_two, Complex.sq_norm, normSq_sub, normSq_ofReal, normSq_eq_norm_sq,
      norm_pow, norm_zeta, one_pow, one_pow]
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, conj_re, re_zeta_pow_four]
    ring
  have hφ : (8 : ℝ) / 5 < φ := by
    by_contra! hφ
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio,
      mul_nonneg (sub_nonneg.mpr hφ) (show 0 ≤ φ + 3 / 5 by positivity)]
  have ht₁ := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have ht₂ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr Real.goldenRatio_lt_two.le)
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  nlinarith

private theorem walkPatch_subset_closedBall {b : ℝ} (hb : b ∈ Ioo 0 (1 / 100)) :
    walkPatch b ⊆ closedBall (0 : ℂ) (6 / 5) := by
  have hi : ‖(b : ℂ) * I‖ = b := by
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb.1]
  rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · rw [mem_closedBall, dist_zero_right]
    have hn : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ht
    exact (norm_add_le _ _).trans (by linarith [hb.2])
  · change walkPoint b t - internal (basis 2) ∈ closedBall (0 : ℂ) (6 / 5)
    rw [mem_closedBall, dist_zero_right, walkPoint, add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith [norm_sub_basis_two_le ht, hb.2])

private theorem walkPatch_avoids {E : Set ℂ} (hE : E.Finite) :
    ∃ b ∈ Ioo (0 : ℝ) (1 / 100), Disjoint (walkPatch b) E := by
  let S := im '' E ∪ (fun z ↦ z.im + (internal (basis 2)).im) '' E
  have hS : S.Finite := (hE.image _).union (hE.image _)
  have h : ¬ Ioo (0 : ℝ) (1 / 100) ⊆ S :=
    fun h ↦ Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 100) (hS.subset h)
  obtain ⟨b, hb, hbS⟩ := not_subset.mp h
  refine ⟨b, hb, disjoint_left.mpr ?_⟩
  rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hz
  · exact hbS (Or.inl ⟨_, hz, by simp [walkPoint, mul_im]⟩)
  · exact hbS (Or.inr ⟨_, hz, by simp [walkPoint, mul_im]⟩)

private noncomputable def walkStep (a : Label) : Label :=
  if (internal a).re ≤ 0 then a + basis 0 else a - basis 2 - basis 3

private theorem walkStep_proj_re_lt (a : Label) : (proj a).re < (proj (walkStep a)).re := by
  unfold walkStep
  split
  · rw [map_add, proj_basis, dir_zero, add_re, one_re]
    linarith
  · rw [map_sub, map_sub, proj_basis, proj_basis, sub_re, sub_re,
      show dir 2 = zeta ^ 2 by rfl, show dir 3 = zeta ^ 3 by rfl, re_zeta_sq, re_zeta_pow_three]
    linarith [Real.one_lt_goldenRatio]

private theorem walkStep_phase {a : Label} {t : ℝ} (ht : t ∈ Icc (-1) 1)
    (ha : internal a = (t : ℂ)) :
    ∃ u : ℝ, u ∈ Icc (-1) 1 ∧ internal (walkStep a) = (u : ℂ) := by
  unfold walkStep
  rw [ha, ofReal_re]
  split
  · rename_i h
    refine ⟨t + 1, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
    simp only [internal_add, ha, internal_basis_zero, ofReal_add, ofReal_one]
  · rename_i h
    refine ⟨t - (φ - 1), ⟨by linarith [Real.goldenRatio_lt_two], by
      linarith [ht.2, Real.one_lt_goldenRatio]⟩, ?_⟩
    rw [internal_sub, internal_sub, ha, sub_sub, internal_basis_two_add_three]
    simp only [ofReal_sub]

private theorem mem_orbit_reverse {s : ℝ} {x y : ℂ} (h : y ∈ orbit 5 5 s s x) :
    x ∈ orbit 5 5 s s y := by
  rw [orbit_eq_of_mem h]
  exact mem_orbit_self ..

private theorem walkStep_mem_orbit {b s : ℝ} {c d : ℂ}
    (h : ∀ x ∈ walkPatch b, ∀ i, x + internal (basis i) ∈ walkPatch b →
      c + d * (x + internal (basis i)) ∈ orbit 5 5 s s (c + d * x))
    {a : Label} {t : ℝ} (ht : t ∈ Icc (-1) 1) (ha : internal a = (t : ℂ)) :
    c + d * (internal (walkStep a) + (b : ℂ) * I) ∈
      orbit 5 5 s s (c + d * walkPoint b t) := by
  by_cases h₀ : t ≤ 0
  · have he : walkPoint b t + internal (basis 0) = walkPoint b (t + 1) := by
      simp only [walkPoint, internal_basis_zero, ofReal_add, ofReal_one]
      ring
    have h₁ := h _ (walkPoint_mem ht) 0 (he ▸ (show walkPoint b (t + 1) ∈ walkPatch b from
      walkPoint_mem ⟨by linarith [ht.1], by linarith⟩))
    rw [walkStep, ha, ofReal_re, ite_eq_left h₀, internal_add, ha, ← add_right_comm]
    exact h₁
  · have h₁ : walkPoint b t - internal (basis 2) ∈ walkPatch b :=
      Or.inr ⟨t, ⟨le_of_not_ge h₀, ht.2⟩, rfl⟩
    have he : walkPoint b t - internal (basis 2) - internal (basis 3) =
        walkPoint b (t - (φ - 1)) := by
      rw [sub_sub, internal_basis_two_add_three]
      simp only [walkPoint, ofReal_sub, ofReal_one]
      ring
    have h₂ : walkPoint b t - internal (basis 2) - internal (basis 3) ∈ walkPatch b :=
      he ▸ walkPoint_mem ⟨by linarith [Real.goldenRatio_lt_two], by
        linarith [ht.2, Real.one_lt_goldenRatio]⟩
    have h₃ := mem_orbit_reverse (h _ h₁ 2
      (by simpa only [sub_add_cancel] using walkPoint_mem ht))
    have h₄ := mem_orbit_reverse (h _ h₂ 3 (by simpa only [sub_add_cancel] using h₁))
    rw [sub_add_cancel] at h₃ h₄
    rw [walkStep, ha, ofReal_re, ite_eq_right h₀, internal_sub, internal_sub, ha]
    rw [show (t : ℂ) - internal (basis 2) - internal (basis 3) + (b : ℂ) * I =
      walkPoint b t - internal (basis 2) - internal (basis 3) by unfold walkPoint; ring]
    exact mem_orbit_trans h₃ h₄

private theorem walkPatch_infinite_orbit {b s : ℝ} {c d : ℂ} (hd : d ≠ 0)
    (h : ∀ x ∈ walkPatch b, ∀ i, x + internal (basis i) ∈ walkPatch b →
      c + d * (x + internal (basis i)) ∈ orbit 5 5 s s (c + d * x)) :
    (orbit 5 5 s s (c + d * walkPoint b 0)).Infinite := by
  let a : ℕ → Label := fun n ↦ walkStep^[n] 0
  have hs (n : ℕ) : a (n + 1) = walkStep (a n) := Function.iterate_succ_apply' ..
  have ht (n : ℕ) : ∃ t : ℝ, t ∈ Icc (-1) 1 ∧ internal (a n) = (t : ℂ) := by
    induction n with
    | zero => exact ⟨0, by norm_num, by simp [a, internal, Lattice.mode]⟩
    | succ n ih =>
      obtain ⟨t, ht, he⟩ := ih
      rw [hs]
      exact walkStep_phase ht he
  have hp : StrictMono (fun n ↦ (proj (a n)).re) :=
    strictMono_nat_of_lt_succ fun n ↦ by simp only [hs]; exact walkStep_proj_re_lt _
  have hi : Function.Injective (fun n ↦ c + d * (internal (a n) + (b : ℂ) * I)) := by
    intro n m hnm
    have he : internal (a n) = internal (a m) := by
      simpa only [add_right_inj, mul_right_inj' hd, add_left_inj] using hnm
    have hproj := (internal_eq_zero_iff_proj_eq_zero (a n - a m)).mp (by
      rw [internal_sub, he, sub_self])
    rw [map_sub, sub_eq_zero] at hproj
    exact hp.injective (congrArg re hproj)
  refine infinite_of_injective_forall_mem hi fun n ↦ ?_
  induction n with
  | zero => simpa [a, walkPoint, internal, Lattice.mode] using
      mem_orbit_self 5 5 s s (c + d * walkPoint b 0)
  | succ n ih =>
    obtain ⟨t, ht, he⟩ := ht n
    rw [hs]
    rw [he] at ih
    exact mem_orbit_trans ih (walkStep_mem_orbit h ht he)

/-- A compact patch avoiding an arbitrary finite set forces an infinite orbit whenever
all its positive basis steps are realized under a fixed affine encoding and radius. -/
theorem exists_starWalk_compact (E : Set ℂ) (hE : E.Finite) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ closedBall (0 : ℂ) (6 / 5) ∧ Disjoint K E ∧
      ∀ (s : ℝ) (c d : ℂ), d ≠ 0 →
        (∀ x ∈ K, ∀ i, x + internal (basis i) ∈ K →
          c + d * (x + internal (basis i)) ∈ orbit 5 5 s s (c + d * x)) →
        ∃ p : ℂ, (orbit 5 5 s s p).Infinite := by
  obtain ⟨b, hb, hdisj⟩ := walkPatch_avoids hE
  exact ⟨walkPatch b, walkPatch_isCompact b, walkPatch_subset_closedBall hb, hdisj,
    fun _ _ _ hd h ↦ ⟨_, walkPatch_infinite_orbit hd h⟩⟩

end TDCSG.Five.Label

end
